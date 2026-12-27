import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s35485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 127553684439066) (lf 57349)) (node (lf 15906349229) (lf 1135014320159031342) (lf 15906349229) (lf 15906349229)) (node (lf 15906480325) (lf 9150666011339979096094) (lf 15906480325) (lf 15906480325)) (node (lf 1925347) (lf 14898937907) (lf 1925347) (lf 1925347))) (node (node (lf 5570256915) (lf 3473719) (lf 9445615774628938547260) (lf 5570256915)) (node (lf 1564839) (lf 1144037463741677664) (lf 1564839) (lf 1564839)) (node (lf 1108007568553853078) (lf 9150666019036560490540) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419363565) (lf 990900775847247880) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 120409073901723) (lf 3342701) (lf 120409073901723) (lf 120409073901723)) (node (lf 139101174472891) (lf 7896107267041817853976) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 9372063005305799114848) (lf 1843297) (lf 1843297)) (node (lf 2039929) (lf 891820483057057804) (lf 2039929) (lf 2039929))) (node (node (lf 1368227) (lf 900827138327379996) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 8855301932278463594524) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266394310) (lf 98416223191060) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9445872513899808129212) (lf 1153049056546455566) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335431) (lf 3260685) (lf 1044938474622779428) (lf 1335431)) (node (lf 62126769446959) (lf 954870335869190202) (lf 62126769446959) (lf 62126769446959)) (node (lf 1974479) (lf 7379535391378320605224) (lf 1974479) (lf 1974479)) (node (lf 139104127639781) (lf 17180917879) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 83418980840616371656237060) (lf 3195205) (lf 120959433146436) (lf 83418980840616371656237060)) (node (lf 8120639529) (lf 5829873772398985314328) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 8486529190285791756334) (lf 16846119067) (lf 16846119067)) (node (lf 811091) (lf 120952453185548) (lf 811091) (lf 811091))) (node (node (lf 51131384569869) (lf 3449251) (lf 51131384569869) (lf 51131384569869)) (node (lf 7084401006900703232156) (lf 8264852999531353325596) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1859683) (lf 12012879880) (lf 1859683) (lf 1859683)) (node (lf 8389615723) (lf 1153042459476590604) (lf 8389615723) (lf 8389615723))) (node (node (lf 3154452519) (lf 954870333990141982) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172895966150788) (lf 8855446047466539712540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227529) (lf 103366105989156) (lf 62129454227529) (lf 62129454227529)) (node (lf 9445881521099733975230) (lf 999880487445233684) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221666949) (lf 3195163) (lf 1062971565098647588) (lf 13221666949)) (node (lf 1532083) (lf 1116999922857476160) (lf 1532083) (lf 1532083)) (node (lf 46734814781461) (lf 9150593959243499175976) (lf 46734814781461) (lf 46734814781461)) (node (lf 61030076833839) (lf 81365202731016) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1677910023) (lf 3391829) (lf 122059079008326) (lf 1677910023)) (node (lf 11585104750433446281242) (lf 7379409281792660979736) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 121510733455517) (lf 9150666023434607001652) (lf 121510733455517) (lf 121510733455517)) (node (lf 1728691) (lf 84665616777228) (lf 1728691) (lf 1728691))) (node (node (lf 34636696870927) (lf 3473791) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575611) (lf 8855193845887406506012) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280644) (lf 135805256138760) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926889558109) (lf 3221520398) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 26940786647049) (lf 1008913530189774888) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 8855193846986918133790) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 120952453488688) (lf 132506789404841) (lf 132506789404841)) (node (lf 70926889590849) (lf 120956211920916) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9740205152083657170950) (lf 3457321) (lf 14764703792) (lf 9740205152083657170950)) (node (lf 516153) (lf 1080980471888609364) (lf 516153) (lf 516153)) (node (lf 990909030104334484) (lf 9150368781461153497132) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1974385) (lf 846761396367736840) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 3514795) (lf 129757942218856) (lf 13745439023113)) (node (lf 68723570860085) (lf 6862999526919656341528) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 9371954901322555981888) (lf 69825498701855) (lf 69825498701855)) (node (lf 16712114357) (lf 127550328438796) (lf 16712114357) (lf 16712114357))) (node (node (lf 1581215) (lf 900827138058944536) (lf 1581215) (lf 1581215)) (node (lf 96718788228421268288241712) (lf 7084360458003596869660) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099008066820260036) (lf 130853897093132) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 139105067180253) (lf 1044938474622779406) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 102266259734690) (lf 1026927928967725100) (lf 102266259734690) (lf 102266259734690)) (node (lf 12175328519692063621130) (lf 8264979101420431556638) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8855486620552901755048) (lf 1112511166905303108) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 141304358969537) (lf 10335158298) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 8707854079378573721626) (lf 155655)) (node (lf 61026184060967) (lf 900827139937992756) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302181903) (lf 9297933724652820332584) (lf 5302181903) (lf 5302181903)) (node (lf 59930565189677) (lf 15570722920) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 14161240211) (lf 3391803) (lf 8560181066288524214332) (lf 14161240211)) (node (lf 2023591) (lf 1135032463510175844) (lf 2023591) (lf 2023591)) (node (lf 6241869907) (lf 9372062976718496792620) (lf 6241869907) (lf 6241869907)) (node (lf 17248952559) (lf 14898937864) (lf 17248952559) (lf 17248952559))) (node (node (lf 981886983818403986) (lf 3441009) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916399599773) (lf 8265105198911463276568) (lf 103916399599773) (lf 103916399599773)) (node (lf 193522637217886) (lf 9298276032309361573990) (lf 193522637217886) (lf 193522637217886)) (node (lf 13872496543863466164280) (lf 1062957271447273484) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29140078370853) (lf 1026927927893983260) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 8265042150715703230492) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 12013699092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 70927023726687) (lf 693635709696950292) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597603) (lf 3211535) (lf 990899676335603748) (lf 1597603)) (node (lf 62126769446953) (lf 1035935129162006586) (lf 62126769446953) (lf 62126769446953)) (node (lf 1843401) (lf 8855274917277769089064) (lf 1843401) (lf 1843401)) (node (lf 132507057627309) (lf 1044957171353976926) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235077) (lf 3342661) (lf 130855037943876) (lf 117108257235077)) (node (lf 12416622745) (lf 6862891440528599253016) (lf 12416622745) (lf 12416622745)) (node (lf 51133398294557) (lf 7379535397975390371892) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056437) (lf 81366276538380) (lf 2056437) (lf 2056437))) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (node (lf 9298010295745849426076) (lf 9150296715071022415900) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789603) (lf 108856349188104) (lf 15369789603) (lf 15369789603)) (node (lf 17114833147) (lf 846758097832804366) (lf 17114833147) (lf 17114833147))) (node (node (lf 11745435815) (lf 1035935127282958366) (lf 11745435815) (lf 11745435815)) (node (lf 56629748359175) (lf 9150611967044938924060) (lf 56629748359175) (lf 56629748359175)) (node (lf 57731139051561) (lf 417828) (lf 57731139051561) (lf 57731139051561)) (node (lf 70927023841401) (lf 990873288056373268) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 1062952873400696880) (lf 2617319431)) (node (lf 33538661720085) (lf 963880284506996808) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509879364) (lf 8855464068462118993960) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 110620845065368920025317422) (lf 108856348868616) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5838725143) (lf 3424599) (lf 140750776959046) (lf 5838725143)) (node (lf 16845873339) (lf 8486213926217247342616) (lf 16845873339) (lf 16845873339)) (node (lf 123709890928797) (lf 8486457139288823463994) (lf 123709890928797) (lf 123709890928797)) (node (lf 8121131109) (lf 10334978060) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551816850382935736334) (lf 3277185) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819325103) (lf 8412490002516081475612) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304034852) (lf 140749501890568) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 68727329366109) (lf 294926) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 57727649128457) (lf 1116985074618228776) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 8264916051025648255006) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 882808893070671932) (lf 136905372803301) (lf 136905372803301)) (node (lf 70926621089889) (lf 130851816718356) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 221195) (lf 3260721) (lf 15972810800) (lf 221195)) (node (lf 516135) (lf 1008923977362178134) (lf 516135) (lf 516135)) (node (lf 1098999269653250196) (lf 8412580083304722071596) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 70926084202601) (lf 294920) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1261038683667218440) (lf 3457381) (lf 140753327095916) (lf 1261038683667218440)) (node (lf 35738221977629) (lf 8486313005409049673752) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862871) (lf 9298276011418640646208) (lf 140202833862871) (lf 140202833862871)) (node (lf 16443547861) (lf 108856349163532) (lf 16443547861) (lf 16443547861))) (node (node (lf 15100780697) (lf 1035935126880305176) (lf 15100780697) (lf 15100780697)) (node (lf 11806492703664571351088) (lf 8855247889082935050268) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 61029942616103) (lf 107760126033934) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304224719069) (lf 1062957271447273486) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 128655344124066) (lf 1135014320024813612) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925325) (lf 9297996769550045495326) (lf 1925325) (lf 1925325)) (node (lf 1925227) (lf 1112518863486812228) (lf 1925227) (lf 1925227)) (node (lf 141304224751841) (lf 103364428267546) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 393252) (lf 548883)) (node (lf 61026049777679) (lf 1026927929504596020) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695943) (lf 9150368779262130241576) (lf 1695943) (lf 1695943)) (node (lf 68726792429613) (lf 15839158380) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 29139004497941) (lf 3350935) (lf 129754989428796) (lf 29139004497941)) (node (lf 4362543157) (lf 1135033563021803622) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 7822257252446690033710) (lf 14967087323) (lf 14967087323)) (node (lf 17248952553) (lf 17180917768) (lf 17248952553) (lf 17248952553))) (node (node (lf 33537051025429) (lf 3359091) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557138589) (lf 9298194924635115274264) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321437) (lf 9372081032898448162936) (lf 15101321437) (lf 15101321437)) (node (lf 141303956185273) (lf 14764703756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 55528894275589) (lf 1135014318951071772) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940565910645915652) (lf 9298059818845317169180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273498697) (lf 882803943590625306) (lf 57731273498697) (lf 57731273498697)) (node (lf 141304358985967) (lf 84672327663636) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483101701) (lf 3227925) (lf 13288128548) (lf 2483101701)) (node (lf 11216124835161333678120) (lf 1144021520219095098) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5839167571) (lf 9298023796645367906344) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 1062977067421630568) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6641530511650192507012) (lf 3342663) (lf 8560289157077627813956) (lf 6641530511650192507012)) (node (lf 16711688377) (lf 8486204919017992585240) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 8486340042399976734772) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 891794094777597964) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730843) (lf 3416479) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592287) (lf 6641584557038233780252) (lf 4362592287) (lf 4362592287)) (node (lf 59930162520133) (lf 974856) (lf 59930162520133) (lf 59930162520133)) (node (lf 17114816747) (lf 1153002877057400846) (lf 17114816747) (lf 17114816747))) (node (node (lf 11745419399) (lf 1144021518340046878) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821732469624815622) (lf 9150666010240467468316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500509225) (lf 129754385448996) (lf 66527500509225) (lf 66527500509225)) (node (lf 70927023808625) (lf 103364025614356) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 4764852231) (lf 3457315) (lf 999906875724562480) (lf 4764852231)) (node (lf 93091568025198314593337364) (lf 1080973874818842696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785989) (lf 9298194933431208296488) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192058031) (lf 114696) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429659287) (lf 3195229) (lf 127558113624156) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 6862945483724127797272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265136760400524181660) (lf 9150611983537613340730) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389566549) (lf 1153006175592333324) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579287) (lf 878287699444989976) (lf 10671579287) (lf 10671579287)) (node (lf 17114325167) (lf 6641611578635998052380) (lf 17114325167) (lf 17114325167)) (node (lf 134706081112293) (lf 12012781580) (lf 134706081112293) (lf 134706081112293)) (node (lf 114852675792889672658419772) (lf 140746078584846) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12349415590) (lf 878297596391964716) (lf 12349415590) (lf 12349415590)) (node (lf 15638012103) (lf 9150368773764572102686) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899561) (lf 16577429564) (lf 136904835899561) (lf 136904835899561)) (node (lf 116061638510497148659695680) (lf 9445723839029763080212) (lf 116061638510497148659695680) (lf 116061638510497148659695680)))) (node (node (node (lf 9887652997285959254020) (lf 3391797) (lf 1062971565098647600) (lf 9887652997285959254020)) (node (lf 1515699) (lf 1117010368419266646) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248672278) (lf 9371810775139363586092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 62129722695729) (lf 120952453464072) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 7822257240352062128152) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612319) (lf 8855464086054305038408) (lf 140202699612319) (lf 140202699612319)) (node (lf 991351) (lf 127550328537100) (lf 991351) (lf 991351))) (node (node (lf 1581209) (lf 1144021517937393688) (lf 1581209) (lf 1581209)) (node (lf 17248559293) (lf 7379535384781250838556) (lf 17248559293) (lf 17248559293)) (node (lf 108203214755541699262988326) (lf 2023438) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224522429) (lf 14764703758) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 59926672416805) (lf 878307492130979886) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794243) (lf 8486511167091189219358) (lf 1794243) (lf 1794243)) (node (lf 13355992209000642732130) (lf 13289021510) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 141303956250817) (lf 8117450182627737239578) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 130849266073636) (lf 1204357)) (node (lf 26941189365801) (lf 1135014320561684532) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 8486313014205142695976) (lf 16040714439) (lf 16040714439)) (node (lf 13429788191944845590572) (lf 15973376110) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83417800140907063963435012) (lf 3506497) (lf 108864805060676) (lf 83417800140907063963435012)) (node (lf 4362543145) (lf 1144046259834699888) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 9150422825756193669166) (lf 14967070931) (lf 14967070931)) (node (lf 958547) (lf 3221340172) (lf 958547) (lf 958547))) (node (node (lf 51131384569883) (lf 3252619) (lf 51131384569883) (lf 51131384569883)) (node (lf 103915996946589) (lf 6641539521041959993372) (lf 103915996946589) (lf 103915996946589)) (node (lf 17248821469) (lf 84665818103816) (lf 17248821469) (lf 17248821469)) (node (lf 1121531563521933496) (lf 15972810764) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274414894044026257412) (lf 878300893987373086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 8855401011470265925660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755017) (lf 16577151002) (lf 66527500755017) (lf 66527500755017)) (node (lf 140204578824415) (lf 846758097832935444) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 15838576676) (lf 4630618117)) (node (lf 483379) (lf 1008913531800387648) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 9150485872852442087464) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1071986465699643500) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 3195211) (lf 9445777908613570691140) (lf 7822230220957683957892)) (node (lf 34638710399003) (lf 6198817661073102192664) (lf 34638710399003) (lf 34638710399003)) (node (lf 12839492372788973043740) (lf 8412580087702768582708) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056403) (lf 1044916484389896204) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730837) (lf 3359103) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341883) (lf 7822176177757792567324) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971941) (lf 122052099334152) (lf 59930430971941) (lf 59930430971941)) (node (lf 9372081034554964132026) (lf 891797393312530446) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 26940786663461) (lf 878307491728326696) (lf 26940786663461) (lf 26940786663461)) (node (lf 7896134315035445444742) (lf 6862945487022662680606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659657) (lf 417840) (lf 128108608659657) (lf 128108608659657)) (node (lf 70927023743041) (lf 8560172037099036901396) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 1153029265336860720) (lf 40134926082057)) (node (lf 846777897163571348) (lf 963886881576763476) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 121510330671253) (lf 9298275998224501112872) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372026984762366017742) (lf 9932275720) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429708439) (lf 3342687) (lf 127558247841886) (lf 14429708439)) (node (lf 35738222026781) (lf 8412490000317058220056) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976408625308) (lf 9150666026733141884986) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 7852433461) (lf 108856349065228) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302685) (lf 878297595049787416) (lf 1302685) (lf 1302685)) (node (lf 70922862583857) (lf 7895990175650529263644) (lf 70922862583857) (lf 70922862583857)) (node (lf 9003074085041039229124) (lf 974860) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 114852675792886373586534460) (lf 129749620228110) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15570763945) (lf 900827139401121836) (lf 15570763945) (lf 15570763945)) (node (lf 876623) (lf 8486313008707584557086) (lf 876623) (lf 876623)) (node (lf 132506789159081) (lf 13153894451) (lf 132506789159081) (lf 132506789159081)) (node (lf 141304359002337) (lf 1062934181702828058) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9961593105863866925062) (lf 3522869) (lf 8191237177614407335996) (lf 9961593105863866925062)) (node (lf 2023609) (lf 1035951072684589152) (lf 2023609) (lf 2023609)) (node (lf 122609976533143) (lf 9371909854331165917228) (lf 122609976533143) (lf 122609976533143)) (node (lf 111225898279995991999184944) (lf 891820483057057800) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 85232590831888008332066826) (lf 3178861) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 95509714830349899516968988) (lf 8486340027006813945880) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194654) (lf 9298239993616737894484) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2040055) (lf 990895278289027084) (lf 2040055) (lf 2040055))) (node (node (lf 1008911880251736216) (lf 878297595318222876) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 565315) (lf 8855274910680699322396) (lf 565315) (lf 565315)) (node (lf 131407277777063) (lf 129754385448974) (lf 131407277777063) (lf 131407277777063)) (node (lf 139104127525053) (lf 15972810766) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33538124849165) (lf 1026927929101942830) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679557) (lf 9150611968144450551838) (lf 1679557) (lf 1679557)) (node (lf 1941739) (lf 14764703795) (lf 1941739) (lf 1941739)) (node (lf 9482770506747171569856) (lf 108861986488346) (lf 9482770506747171569856) (lf 9482770506747171569856)))))) (node (node (node (node (node (lf 155653) (lf 3195139) (lf 129752707727386) (lf 155653)) (node (lf 15839232173) (lf 1144021519413788718) (lf 15839232173) (lf 15839232173)) (node (lf 15906611405) (lf 9298275992726942973982) (lf 15906611405) (lf 15906611405)) (node (lf 2056427) (lf 14899634270) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 3506487) (lf 108864268189756) (lf 10403094675)) (node (lf 1564823) (lf 1035953271707844708) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 9298239971626505338924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175194349) (lf 999907975236206600) (lf 16175194349) (lf 16175194349))) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916399665325) (lf 8265042148516679974936) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329693) (lf 9150621013826612281444) (lf 70925010329693) (lf 70925010329693)) (node (lf 13872528070710259515496) (lf 13153894412) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1859747) (lf 954870333855924252) (lf 1859747) (lf 1859747)) (node (lf 1630403) (lf 9298023790048298139676) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394278) (lf 882803943187972116) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9335178535360133824700) (lf 1071986461069115406) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597575) (lf 3293453) (lf 1062952873400696868) (lf 1597575)) (node (lf 35737416605737) (lf 963877535123947578) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843405) (lf 8264979106917989695528) (lf 1843405) (lf 1843405)) (node (lf 139104396091621) (lf 1044956066809086003) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108257235091) (lf 3227973) (lf 122058944790596) (lf 117108257235091)) (node (lf 8120639513) (lf 6198808653873847435288) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 9150611976940543574062) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 811059) (lf 127550328258572) (lf 811059) (lf 811059))) (node (node (lf 10478164998020038606868) (lf 3473785) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9298023808194401697964) (lf 8412426952121298173980) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040483) (lf 107756703342600) (lf 6913040483) (lf 6913040483)) (node (lf 8389615707) (lf 1044957166320730124) (lf 8389615707) (lf 8389615707))) (node (node (lf 6912548903) (lf 963877533244899358) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 9371954881531346681884) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 107764152565796) (lf 62129454227497) (lf 62129454227497)) (node (lf 9445881518900173848766) (lf 1062930883167944724) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13154549893) (lf 3277083) (lf 882808885621522480) (lf 13154549893)) (node (lf 1466531) (lf 1135014321366990912) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 9298167911833444024360) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826438291503) (lf 84664140267528) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838675991) (lf 3490133) (lf 127556637229126) (lf 5838675991)) (node (lf 12819341499) (lf 7895918115857467949080) (lf 12819341499) (lf 12819341499)) (node (lf 139103053766813) (lf 9298239976024551850036) (lf 139103053766813) (lf 139103053766813)) (node (lf 9224480056518695862450) (lf 846761396367736844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882915343) (lf 3506559) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 9150341751067296202780) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280612) (lf 129754385448968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889492573) (lf 103358119837710) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 57727649128485) (lf 1026927928699289640) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259987013) (lf 9150341752166807830558) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 127550328561712) (lf 136904835915977) (lf 136904835915977)) (node (lf 70926889525345) (lf 122055723565076) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 9740205152083657170948) (lf 3522857) (lf 14898937904) (lf 9740205152083657170948)) (node (lf 466983) (lf 1117009268907638868) (lf 466983) (lf 466983)) (node (lf 1098999269653364884) (lf 8412526040109193527340) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946281) (lf 882790193923571720) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759285257) (lf 3539297) (lf 130857453863016) (lf 31337759285257)) (node (lf 68723570860077) (lf 7084360455804573614104) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451359) (lf 9150666030031676768320) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980549861) (lf 129749620129804) (lf 16980549861) (lf 16980549861))) (node (node (lf 1843359) (lf 954870333587488792) (lf 1843359) (lf 1843359)) (node (lf 11806492703664705601592) (lf 7379508363183486566428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008067021611204) (lf 81371846574094) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 139105067180221) (lf 1071960072789655566) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128654538801314) (lf 1035935128222482476) (lf 128654538801314) (lf 128654538801314)) (node (lf 1695949) (lf 8412553054010376405022) (lf 1695949) (lf 1695949)) (node (lf 9150634525732254580904) (lf 1044942877702815812) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 141304358904001) (lf 1044919782925008922) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 286727) (lf 3326211) (lf 8707908122574102265882) (lf 286727)) (node (lf 34637904994319) (lf 954870335466537012) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449862223) (lf 6641611585233067819048) (lf 7449862223) (lf 7449862223)) (node (lf 68727060930661) (lf 15570231400) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1220629) (lf 3440955) (lf 120958896275516) (lf 1220629)) (node (lf 2023575) (lf 1144039662764933220) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 9372080991117006307372) (lf 8255152219) (lf 8255152219)) (node (lf 141303419347177) (lf 15570108424) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 981886983952621714) (lf 3457393) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021037) (lf 8412679151501408124952) (lf 139100906021037) (lf 139100906021037)) (node (lf 193522637217884) (lf 9298276037806919712880) (lf 193522637217884) (lf 193522637217884)) (node (lf 13872528070710259417144) (lf 1071964470836232204) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 55528357437477) (lf 1035935127148740636) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 8486403079600620503068) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 16577101844) (lf 1908841) (lf 1908841)) (node (lf 115457138711704186634747998) (lf 6936669407425293664276) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 873787397950718084) (lf 3244303) (lf 999906875724562468) (lf 873787397950718084)) (node (lf 11215908654132681343016) (lf 1080971125435793466) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1974473) (lf 9150422822457658785832) (lf 1974473) (lf 1974473)) (node (lf 139104127590573) (lf 1062971565098647603) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136316053) (lf 3162439) (lf 140750642741316) (lf 117110136316053)) (node (lf 16711622837) (lf 7084252369413516525592) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 7822257255745224917044) (lf 68725987057749) (lf 68725987057749)) (node (lf 2007267) (lf 81367081844748) (lf 2007267) (lf 2007267))) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808193998979228) (lf 9297870667660967264284) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007331) (lf 108859637678088) (lf 15504007331) (lf 15504007331)) (node (lf 16980599019) (lf 882786895388639246) (lf 16980599019) (lf 16980599019))) (node (node (lf 15503532199) (lf 1080971123556745246) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848834) (lf 8855473069064303984668) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 1466404) (lf 66528037642313) (lf 66528037642313)) (node (lf 70927023841393) (lf 1044916484390125588) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 891820483057057840) (lf 4764803079)) (node (lf 64325524299813) (lf 1008916280780783688) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544200348022960848916) (lf 9150611973642008690728) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 110621361578709332567638062) (lf 98312) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268893331) (lf 3473751) (lf 8191345269503022563398) (lf 10268893331)) (node (lf 138001394393243) (lf 9150296712871999160344) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 8486511182484352008250) (lf 139103322218653) (lf 139103322218653)) (node (lf 8121131093) (lf 990876586591076364) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613777399830) (lf 107213926793227) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 8855211860285916020764) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 12012601356) (lf 130307766132963) (lf 130307766132963)) (node (lf 68727329366077) (lf 120952453365774) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 89464347826477860678582308) (lf 1116999921246863400) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1477237857281687620) (lf 9371720695450234617886) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 132506789388489) (lf 1112496872717058108) (lf 132506789388489) (lf 132506789388489)) (node (lf 70926621089857) (lf 140747421515796) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1206980094170578948) (lf 3309873) (lf 17180917808) (lf 1206980094170578948)) (node (lf 516119) (lf 1026938375871692886) (lf 516119) (lf 516119)) (node (lf 1761367) (lf 8855301941074556616748) (lf 1761367) (lf 1761367)) (node (lf 62129856913457) (lf 129749620129800) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893333) (lf 3539301) (lf 140753461313646) (lf 10268893333)) (node (lf 68723839311925) (lf 9150395792063801491480) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025162911) (lf 9372062987713613070400) (lf 123710025162911) (lf 123710025162911)) (node (lf 16443547829) (lf 393228) (lf 16443547829) (lf 16443547829))) (node (node (lf 1581213) (lf 1080971123154092056) (lf 1581213) (lf 1581213)) (node (lf 12953575613) (lf 9150395794262824747036) (lf 12953575613) (lf 12953575613)) (node (lf 61029808365639) (lf 417806) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304224719037) (lf 1153029265336860686) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1417261) (lf 1144021519279570988) (lf 1417261) (lf 1417261)) (node (lf 1695939) (lf 9298059819944828796958) (lf 1695939) (lf 1695939)) (node (lf 7449976939) (lf 1071964475467087940) (lf 7449976939) (lf 7449976939)) (node (lf 141304224751809) (lf 8117414153830718210074) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 548899) (lf 3178761) (lf 120952453464100) (lf 548899)) (node (lf 16040452263) (lf 1035935128759353396) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 6862999535715749363752) (lf 1827023) (lf 1827023)) (node (lf 13429788193594314408036) (lf 15838666860) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 46731190542357) (lf 3375425) (lf 130854501072956) (lf 46731190542357)) (node (lf 3825639465) (lf 1144040762276560998) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 8264979110216524578862) (lf 14832853203) (lf 14832853203)) (node (lf 1153054011731837160) (lf 1062970465587003400) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 51129237069845) (lf 3391859) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472885) (lf 9298275989428408090648) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821471) (lf 2023475) (lf 17248821471) (lf 17248821471)) (node (lf 1153058410315284712) (lf 14898937868) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88253503491431971867082756) (lf 1144021518205829148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377215173) (lf 8855392004271011168284) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498665) (lf 10335182874) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304358985951) (lf 8117261028144852451348) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 14764703780) (lf 4630585349)) (node (lf 11216124835161333661736) (lf 900827140743299136) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430150867) (lf 8265042157312772997160) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368015970476) (lf 1071984266676387944) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7822122132367603810436) (lf 3424585) (lf 8707863109667572662340) (lf 7822122132367603810436)) (node (lf 16711622825) (lf 8855139800492854706200) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 9150422829054728552500) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023651) (lf 9932275724) (lf 2023651) (lf 2023651))) (node (node (lf 12684861589) (lf 3441021) (lf 12684861589) (lf 12684861589)) (node (lf 8523358271) (lf 6862945485923151052828) (lf 8523358271) (lf 8523358271)) (node (lf 59930162520101) (lf 2023432) (lf 59930162520101) (lf 59930162520101)) (node (lf 17114816731) (lf 84664811470862) (lf 17114816731) (lf 17114816731))) (node (node (lf 15503581351) (lf 878296496611885096) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 9372026939125384740892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820840) (lf 130853897093156) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 70927023808609) (lf 8117414150532183326740) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 1044942872669356080) (lf 13355901063)) (node (lf 93091568007182266614972436) (lf 1117002671837872200) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510330785941) (lf 9150666016837537234984) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203907735759) (lf 122052099031048) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 3277149) (lf 129757136912476) (lf 10671546515)) (node (lf 1548349) (lf 8264898033328603856920) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 8855473085556978401338) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389566517) (lf 3221520396) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819095707) (lf 878288798956634136) (lf 12819095707) (lf 12819095707)) (node (lf 17114325151) (lf 6862972507520915324956) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132933) (lf 12012879884) (lf 130307766132933) (lf 130307766132933)) (node (lf 114852675792889672658288700) (lf 107756703318030) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 127555698237606) (lf 878300894926897196) (lf 127555698237606) (lf 127555698237606)) (node (lf 15638012101) (lf 6862999530218191224862) (lf 15638012101) (lf 15638012101)) (node (lf 128108474212521) (lf 1044938479656304700) (lf 128108474212521) (lf 128108474212521)) (node (lf 116061638510497148122693696) (lf 8707908119275567382548) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 25840603750407) (lf 3424565) (lf 1062977062656868400) (lf 25840603750407)) (node (lf 1564857) (lf 1135024766928781398) (lf 1564857) (lf 1564857)) (node (lf 12618104419007622332438) (lf 8412670155297269645356) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926084186161) (lf 127550328537096) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 32437673631771) (lf 3539303) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810925) (lf 7896044216647034552344) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579551) (lf 9150611991234194735176) (lf 140202699579551) (lf 140202699579551)) (node (lf 1040503) (lf 129749620228108) (lf 1040503) (lf 1040503))) (node (node (lf 1843353) (lf 878288799225069596) (lf 1843353) (lf 1843353)) (node (lf 17248559289) (lf 7822257242551085383708) (lf 17248559289) (lf 17248559289)) (node (lf 131407277777123) (lf 122053777408014) (lf 131407277777123) (lf 131407277777123)) (node (lf 139104664527069) (lf 14898937870) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33538393350157) (lf 900827139535339566) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925315) (lf 8855446048566051340318) (lf 1925315) (lf 1925315)) (node (lf 16040960235) (lf 13288529990) (lf 16040960235) (lf 16040960235)) (node (lf 141303956119745) (lf 8560172040397571784730) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 882808885621522468) (lf 1335429)) (node (lf 35737416622125) (lf 1144021519816441908) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 8855247895680004816936) (lf 16040845519) (lf 16040845519)) (node (lf 13429788193594314358828) (lf 15972884590) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 83418980732527781374738436) (lf 3522881) (lf 8117459212916736180292) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 1135043458626453624) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 8412616113201252728878) (lf 16846151899) (lf 16846151899)) (node (lf 1007715) (lf 103358119657484) (lf 1007715) (lf 1007715))) (node (node (lf 33537050976269) (lf 3375481) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971885) (lf 6862900449926877265948) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843421) (lf 3422846984) (lf 1843421) (lf 1843421)) (node (lf 1153058410315186360) (lf 17180917772) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88255274414894044227608580) (lf 878304192522305566) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7822338331541218279556) (lf 9298122869240100470812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500754985) (lf 1044933530176258074) (lf 66527500754985) (lf 66527500754985)) (node (lf 140203773386943) (lf 882786895388770324) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 15972810788) (lf 2483200005)) (node (lf 417827) (lf 1026927930309902400) (lf 417827) (lf 417827)) (node (lf 8043744303020015894674) (lf 8265096200508301541416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826572574823) (lf 1112519965682810988) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230220957885309060) (lf 3244363) (lf 8781713136357328388164) (lf 7822230220957885309060)) (node (lf 67624059232283) (lf 6420178589958019465240) (lf 67624059232283) (lf 67624059232283)) (node (lf 12839492374438441811996) (lf 9298122882434240004148) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056371) (lf 1062930883167813644) (lf 2056371) (lf 2056371))) (node (node (lf 990895282651873428) (lf 3383707) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 8264898035527627112476) (lf 4228243487) (lf 4228243487)) (node (lf 57731139018789) (lf 122053777408008) (lf 57731139018789) (lf 57731139018789)) (node (lf 2072701) (lf 10334978062) (lf 2072701) (lf 2072701))) (node (node (lf 26940786663433) (lf 900827139132686376) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 8264898036627138740254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659625) (lf 1466416) (lf 128108608659625) (lf 128108608659625)) (node (lf 70927023611969) (lf 8707745989688981749780) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9740061028098481635332) (lf 3326245) (lf 13288128560) (lf 9740061028098481635332)) (node (lf 1098981675520925874) (lf 1008922877850550356) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134705007206549) (lf 9372080988917983051816) (lf 134705007206549) (lf 134705007206549)) (node (lf 8855513644349823500462) (lf 990873288056143880) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642887) (lf 3375457) (lf 129757271130206) (lf 14429642887)) (node (lf 68723839311931) (lf 8855211858086892765208) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 9298276008120105762874) (lf 1826911) (lf 1826911)) (node (lf 16980582645) (lf 294924) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302681) (lf 878300893584719896) (lf 1302681) (lf 1302681)) (node (lf 35738222010417) (lf 8486285986010308657180) (lf 35738222010417) (lf 35738222010417)) (node (lf 1099008067021611234) (lf 2023436) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224768237) (lf 130849266073614) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11745468579) (lf 954870334929666092) (lf 11745468579) (lf 11745468579)) (node (lf 647179) (lf 9150395795362336374814) (lf 647179) (lf 647179)) (node (lf 136904835670185) (lf 13154803780) (lf 136904835670185) (lf 136904835670185)) (node (lf 141304359002305) (lf 846761396367917082) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9961593105864873598986) (lf 3359031) (lf 8560172059089269456956) (lf 9961593105864873598986)) (node (lf 1564851) (lf 1080987068958376032) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951430) (lf 9371954890327439704108) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13577380161132323209264) (lf 13153894408) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 85232590957989897477251082) (lf 3195245) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557187765) (lf 9150422813661565763608) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161129118) (lf 9150621011627589025888) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089207) (lf 999902477677985804) (lf 2089207) (lf 2089207))) (node (node (lf 1335331) (lf 878300893853155356) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 9150422815860589019164) (lf 581699) (lf 581699)) (node (lf 128108608413863) (lf 130853897093134) (lf 128108608413863) (lf 128108608413863)) (node (lf 9445872513900345131228) (lf 17180917774) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 59927477723173) (lf 1035935128356700206) (lf 59927477723173) (lf 59927477723173)) (node (lf 1810637) (lf 8855473070163815612446) (lf 1810637) (lf 1810637)) (node (lf 16040943843) (lf 14765416540) (lf 16040943843) (lf 16040943843)) (node (lf 9482770506746634698944) (lf 8560181047596826542106) (lf 9482770506746634698944) (lf 9482770506746634698944)))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 130852219371546) (lf 286725)) (node (lf 1433647) (lf 878304193998700596) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 8412490009113151242280) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 16577708126) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3522871) (lf 8117459208518689669180) (lf 14161191059)) (node (lf 2023615) (lf 1080989267981631588) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 9372026947921477763116) (lf 1794139) (lf 1794139)) (node (lf 141303419363561) (lf 1153030364848504840) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 981871590655615122) (lf 3309935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399665309) (lf 9298059816646293913624) (lf 103916399665309) (lf 103916399665309)) (node (lf 193520556818524) (lf 9150666049822886068324) (lf 193520556818524) (lf 193520556818524)) (node (lf 113643749955258445950943288) (lf 990899676335603724) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29139809902627) (lf 963877533110681628) (lf 29139809902627) (lf 29139809902627)) (node (lf 1728707) (lf 7822320292945868685340) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 1112496870032703508) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9445872510601273245884) (lf 1153052355081388046) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335443) (lf 3326221) (lf 891820483057057828) (lf 1335443)) (node (lf 62125695672361) (lf 1008913531397734458) (lf 62125695672361) (lf 62125695672361)) (node (lf 1974477) (lf 8412553059507934543912) (lf 1974477) (lf 1974477)) (node (lf 132507057823917) (lf 1044956071842349148) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339658901) (lf 3260741) (lf 127556503011396) (lf 99516339658901)) (node (lf 12953526453) (lf 6420169582758764707864) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 9150620984139798331438) (lf 1810525) (lf 1810525)) (node (lf 111830139851395718072385586) (lf 129749619949580) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164998020038606860) (lf 3506553) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9298023808194401697948) (lf 8486213928416270598172) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504023779) (lf 107764152565768) (lf 15504023779) (lf 15504023779)) (node (lf 8389615675) (lf 1062971565098647564) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154436131) (lf 1008913529518686238) (lf 3154436131) (lf 3154436131)) (node (lf 56630151028807) (lf 8486529180390187106332) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738633) (lf 135802839924772) (lf 66527500738633) (lf 66527500738633)) (node (lf 9408965512754617893054) (lf 882786895388868628) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 12616958000) (lf 1006706695)) (node (lf 1466515) (lf 1144021520621748288) (lf 1466515) (lf 1466515)) (node (lf 51132995510293) (lf 9371954888128416448552) (lf 51132995510293) (lf 51132995510293)) (node (lf 61029808201775) (lf 2416017416) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 2080563219) (lf 3539285) (lf 129755660517446) (lf 2080563219)) (node (lf 105016045559963) (lf 8264852997332330070040) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890928845) (lf 9150485882748046737466) (lf 123709890928845) (lf 123709890928845)) (node (lf 2007157) (lf 882790193923571724) (lf 2007157) (lf 2007157))) (node (node (lf 52231030431771) (lf 3539327) (lf 52231030431771) (lf 52231030431771)) (node (lf 12953575583) (lf 9297915703657241051164) (lf 12953575583) (lf 12953575583)) (node (lf 107598382910851810972958756) (lf 130853897093128) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70926889492541) (lf 107756703219726) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 57727112224777) (lf 1035935127954047016) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 9297915704756752678942) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915945) (lf 127555362160688) (lf 136904835915945) (lf 136904835915945)) (node (lf 70926889525313) (lf 127553281785876) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 106507) (lf 3178801) (lf 15570108464) (lf 106507)) (node (lf 466967) (lf 1135023667417153620) (lf 466967) (lf 466967)) (node (lf 1098995421161226388) (lf 8855247897879028072492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926084202605) (lf 10334978056) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10330428896601853558792) (lf 3375461) (lf 140753058660456) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 7896017195049270280216) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418591) (lf 9298239982621621616704) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980549845) (lf 103358119936012) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286297) (lf 1008913529116033048) (lf 1286297) (lf 1286297)) (node (lf 11806492703664705601584) (lf 7896017197248293535772) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892455) (lf 12012781582) (lf 1892455) (lf 1892455)) (node (lf 139105067049149) (lf 13153894414) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 128655344124076) (lf 1080971124496269356) (lf 128655344124076) (lf 128655344124076)) (node (lf 1679555) (lf 8486340030305348829214) (lf 1679555) (lf 1679555)) (node (lf 9150666052579047833768) (lf 1112516664463523908) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 141304358772929) (lf 1062934181702926362) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 103358119936036) (lf 548871)) (node (lf 61027123601455) (lf 963877534721294388) (lf 61027123601455) (lf 61027123601455)) (node (lf 6375989263) (lf 6862972514117985091624) (lf 6375989263) (lf 6375989263)) (node (lf 62129722662957) (lf 16577790056) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 29138736029715) (lf 3506491) (lf 122058407919676) (lf 29138736029715)) (node (lf 9076653869361316282518) (lf 1080990367493259366) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 6862999539014284247086) (lf 6241869851) (lf 6241869851)) (node (lf 16175177961) (lf 15838576648) (lf 16175177961) (lf 16175177961))) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 8486529178191163850776) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101321437) (lf 9372063014101892137072) (lf 15101321437) (lf 15101321437)) (node (lf 141303956283625) (lf 13288128524) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 55528894308389) (lf 1080971123422527516) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953868501719538221060) (lf 8855337961075482624028) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129454243941) (lf 84665818185754) (lf 62129454243941) (lf 62129454243941)) (node (lf 115457138711704186634747966) (lf 7231817312605183361044) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 872488965) (lf 3293455) (lf 1062957271447273508) (lf 872488965)) (node (lf 11216124826914795126824) (lf 1116999922454822970) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1974497) (lf 9297996775047603634216) (lf 1974497) (lf 1974497)) (node (lf 9298240007368016167116) (lf 1062971569863491678) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136348821) (lf 3211591) (lf 8560280149878373056580) (lf 117110136348821)) (node (lf 12953526441) (lf 7379400274593406222360) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 8264979113515059462196) (lf 53332555767837) (lf 53332555767837)) (node (lf 2007251) (lf 846758097832804364) (lf 2007251) (lf 2007251))) (node (node (lf 103914386186389) (lf 3375485) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592315) (lf 9371657643955939688476) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 417800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 16980599003) (lf 9932275726) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745419427) (lf 1116999920575774750) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 9150620974244193681436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 974884) (lf 66528037642281) (lf 66528037642281)) (node (lf 70927023841377) (lf 1062930883168043028) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1543626759) (lf 3490079) (lf 13153894448) (lf 1543626759)) (node (lf 64324987297813) (lf 1026930679290298440) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879316) (lf 9298185926231953539112) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203907735787) (lf 120952453169160) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671562903) (lf 3490135) (lf 8707908146763358076998) (lf 10671562903)) (node (lf 12819325083) (lf 9297870665461944008728) (lf 12819325083) (lf 12819325083)) (node (lf 139103053717661) (lf 8855446063959214129210) (lf 139103053717661) (lf 139103053717661)) (node (lf 8121131061) (lf 1044919782924828684) (lf 8121131061) (lf 8121131061))) (node (node (lf 10551960982613777399822) (lf 107214866432011) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325179) (lf 9150359765465805717532) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425541) (lf 98416222961676) (lf 128108474425541) (lf 128108474425541)) (node (lf 68726792364093) (lf 122052099211278) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 89464347826474012186542088) (lf 1135014319756378152) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 13490512069) (lf 7895990176750040891422) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 12616958003) (lf 132506789388457) (lf 132506789388457)) (node (lf 70926620958785) (lf 8560280123490093989908) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1206988890263601156) (lf 3326257) (lf 1044956066809086000) (lf 1206988890263601156)) (node (lf 319511) (lf 1035945575126450262) (lf 319511) (lf 319511)) (node (lf 52232641470535) (lf 9150449846254446313516) (lf 52232641470535) (lf 52232641470535)) (node (lf 70926084202545) (lf 108856349163528) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12416393365) (lf 3359079) (lf 8707908159957497610334) (lf 12416393365)) (node (lf 35738221912093) (lf 9297969744653746339864) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862815) (lf 9372081002112122585152) (lf 140202833862815) (lf 140202833862815)) (node (lf 16443416757) (lf 120952453464076) (lf 16443416757) (lf 16443416757))) (node (node (lf 1843357) (lf 1116999920173121560) (lf 1843357) (lf 1843357)) (node (lf 17248559295) (lf 9297969746852769595420) (lf 17248559295) (lf 17248559295)) (node (lf 61029808136231) (lf 1466382) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304224653533) (lf 13288128526) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33538393350181) (lf 878300895061114926) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794255) (lf 9298122870339612098590) (lf 1794255) (lf 1794255)) (node (lf 7315742819) (lf 1112519962998456388) (lf 7315742819) (lf 7315742819)) (node (lf 141304224686273) (lf 8560136011600552755226) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 127550328537124) (lf 77978150488493595035746308)) (node (lf 16040583343) (lf 1080971125033140276) (lf 16040583343) (lf 16040583343)) (node (lf 1958095) (lf 7084360464600666636328) (lf 1958095) (lf 1958095)) (node (lf 13429734148749317144620) (lf 16577822828) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 46732801155093) (lf 3408193) (lf 140750105870396) (lf 46732801155093)) (node (lf 3825639449) (lf 1117024662070427760) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 8412553062806469427246) (lf 16846135515) (lf 16846135515)) (node (lf 1007733) (lf 81365202747404) (lf 1007733) (lf 1007733))) (node (node (lf 33537051025421) (lf 3506547) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557073053) (lf 6198817663272125448220) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843423) (lf 12012584968) (lf 1843423) (lf 1843423)) (node (lf 9445854497302812360888) (lf 15570108428) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88255274414894044227608610) (lf 878294296917508126) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111478853765) (lf 8265105201110486532124) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642343) (lf 12013748250) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358985919) (lf 8559982885914686996500) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 14898937892) (lf 1409392645)) (node (lf 1466419) (lf 954870336271843392) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 8412616109902717845544) (lf 14698586323) (lf 14698586323)) (node (lf 9298226494919463764140) (lf 1112519965414375528) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7822230220957885309074) (lf 3457353) (lf 8707908145663846449220) (lf 7822230220957885309074)) (node (lf 16711622809) (lf 9150287705672744402968) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 9297996781644673400884) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023603) (lf 990873288056143884) (lf 2023603) (lf 2023603))) (node (node (lf 14832345237) (lf 3473789) (lf 14832345237) (lf 14832345237)) (node (lf 4228341807) (lf 7084306414808068325404) (lf 4228341807) (lf 4228341807)) (node (lf 64328745951333) (lf 120952453488648) (lf 64328745951333) (lf 64328745951333)) (node (lf 17114816699) (lf 84665616777230) (lf 17114816699) (lf 17114816699))) (node (node (lf 15503515783) (lf 878300894658461736) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 9298275991627431346204) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 107764152565808) (lf 132506789404901) (lf 132506789404901)) (node (lf 70927023808577) (lf 107762072190996) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 1062957271447273520) (lf 13356032135)) (node (lf 103916265447573) (lf 1135017070347386952) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 9298239969427482083368) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735727) (lf 81366276538376) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642899) (lf 3342685) (lf 130856648556636) (lf 14429642899)) (node (lf 35738222026805) (lf 8486258962213521129496) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811278492) (lf 9150620990736868098106) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 7852564565) (lf 103358119837708) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966579355) (lf 878294296514854936) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 7084333436405832597532) (lf 1581121) (lf 1581121)) (node (lf 134705812644037) (lf 417804) (lf 134705812644037) (lf 134705812644037)) (node (lf 114852675792889672121417788) (lf 393230) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15570641062) (lf 878304193461829676) (lf 15570641062) (lf 15570641062)) (node (lf 127556839325892) (lf 8264952079822667284510) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905372803273) (lf 1071960077420576828) (lf 136905372803273) (lf 136905372803273)) (node (lf 141304359002361) (lf 891797393312612378) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9961448981879698046982) (lf 3473717) (lf 107764756545596) (lf 9961448981879698046982)) (node (lf 1515687) (lf 1144031966183538774) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248573974) (lf 8855392013067104190508) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926084153393) (lf 882808885621522440) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 32437673615379) (lf 3309929) (lf 32437673615379) (lf 32437673615379)) (node (lf 68723570810909) (lf 8264979098121896673304) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194702) (lf 8855473093253559795784) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 974951) (lf 882808885621522444) (lf 974951) (lf 974951))) (node (node (lf 15101075609) (lf 878294296783290396) (lf 15101075609) (lf 15101075609)) (node (lf 1153027620231151800) (lf 8264979100320919928860) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608643271) (lf 127555362160654) (lf 128108608643271) (lf 128108608643271)) (node (lf 139104664527037) (lf 15570108430) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 59927477755949) (lf 954870335063883822) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 9298167906335885885470) (lf 1925339) (lf 1925339)) (node (lf 15906726115) (lf 16577511494) (lf 15906726115) (lf 15906726115)) (node (lf 9482770506747171700960) (lf 8707745992987516633114) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 891816085010481188) (lf 1597573)) (node (lf 35737416622121) (lf 878307492936286266) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101190345) (lf 9150395800859894513704) (lf 15101190345) (lf 15101190345)) (node (lf 132507057873125) (lf 16577839214) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 83418980840616371656237074) (lf 3547567) (lf 8560181070686570725444) (lf 83418980840616371656237074)) (node (lf 8120705081) (lf 1144050657881211000) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 8486403089496225153070) (lf 14967070875) (lf 14967070875)) (node (lf 1007699) (lf 108856348885004) (lf 1007699) (lf 1007699))) (node (node (lf 51129237020685) (lf 3408249) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971869) (lf 7379409283991684235292) (lf 139100905971869) (lf 139100905971869)) (node (lf 17248821469) (lf 12012781576) (lf 17248821469) (lf 17248821469)) (node (lf 2056315) (lf 1044956066809085964) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 878307491057238046) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9371909845535072895004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273269289) (lf 3422945316) (lf 57731273269289) (lf 57731273269289)) (node (lf 9445881521099734106334) (lf 9932406804) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630683653) (lf 3522841) (lf 17180917796) (lf 4630683653)) (node (lf 417811) (lf 1035935129564659776) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 9298113868637915480104) (lf 1744981) (lf 1744981)) (node (lf 62129856897071) (lf 1153052358504087662) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237015) (lf 3342667) (lf 9445795923012080205892) (lf 1237015)) (node (lf 11585104751533025091634) (lf 6641539518842936737816) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890978005) (lf 9298167918430513791028) (lf 123709890978005) (lf 123709890978005)) (node (lf 1859795) (lf 1153002877057400844) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 8412471988117571960860) (lf 8523341871) (lf 8523341871)) (node (lf 64328745918533) (lf 127550328561672) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889607277) (lf 1044919782924828686) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 57727112241161) (lf 954870334661230632) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 8412471989217083588638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 974896) (lf 136905372803303) (lf 136905372803303)) (node (lf 70926889590897) (lf 108861583835156) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 9740205143286557491204) (lf 3375401) (lf 990900775847247920) (lf 9740205143286557491204)) (node (lf 9002857885867424759956) (lf 1026937276360065108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 7379481350381815316524) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372026984762365821102) (lf 999880487445102600) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7895918115861830975622) (lf 3440993) (lf 130856782774366) (lf 7895918115861830975622)) (node (lf 33539064504365) (lf 9297933715856727310360) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 8855446067257749012544) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712114405) (lf 120952453365772) (lf 16712114405) (lf 16712114405))) (node (node (lf 12953313433) (lf 878304192119652376) (lf 12953313433) (lf 12953313433)) (node (lf 70922862567473) (lf 8855220867485170778140) (lf 70922862567473) (lf 70922862567473)) (node (lf 1062977070778040516) (lf 127555362160652) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 141304224768221) (lf 882808885621522446) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 12550791341) (lf 963877534184423468) (lf 12550791341) (lf 12550791341)) (node (lf 876611) (lf 9297969747952281223198) (lf 876611) (lf 876611)) (node (lf 9150666052579048063176) (lf 13154312260) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 141304358969585) (lf 882790193923751962) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1812111379) (lf 3408183) (lf 8707746011679214305340) (lf 1812111379)) (node (lf 1466535) (lf 1117015865977405536) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951382) (lf 8855464070661142249516) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13577380161132188991536) (lf 1044942872669356040) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 85232590957988797898440714) (lf 3244397) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187757) (lf 9297996766251510611992) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918370892693662) (lf 9150666047623862812768) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2023655) (lf 1044938474622779404) (lf 2023655) (lf 2023655))) (node (node (lf 6644080675) (lf 878304192388087836) (lf 6644080675) (lf 6644080675)) (node (lf 680003) (lf 9297996768450533867548) (lf 680003) (lf 680003)) (node (lf 131407143526599) (lf 140749501890574) (lf 131407143526599) (lf 131407143526599)) (node (lf 9445872513900345131196) (lf 1044957166320730126) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 59926403915789) (lf 1080971124630487086) (lf 59926403915789) (lf 59926403915789)) (node (lf 1941709) (lf 9150620975343705309214) (lf 1941709) (lf 1941709)) (node (lf 16846282987) (lf 14764925020) (lf 16846282987) (lf 16846282987)) (node (lf 9482770504547611443392) (lf 120956614574106) (lf 9482770504547611443392) (lf 9482770504547611443392)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 140747824168986) (lf 548869)) (node (lf 26941189316623) (lf 878307492533633076) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449731143) (lf 8855211866882985787432) (lf 7449731143) (lf 7449731143)) (node (lf 68726792478821) (lf 15570108467) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10403111059) (lf 3359035) (lf 8191246184813662093372) (lf 10403111059)) (node (lf 1368215) (lf 1117018065000661092) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 9298276000423524368428) (lf 6376104027) (lf 6376104027)) (node (lf 16175194345) (lf 14764703752) (lf 16175194345) (lf 16175194345))) (node (node (lf 981886983952629915) (lf 3408241) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100906021045) (lf 7896161310237346398232) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585337444088922204) (lf 9372026979807314968678) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 13872528070710259515448) (lf 1044942872669356044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 55528894275619) (lf 1008913529384468508) (lf 55528894275619) (lf 55528894275619)) (node (lf 1859779) (lf 7896107269240841109532) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266164902) (lf 9932529684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2089087) (lf 693635708891643924) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3162383) (lf 13153894436) (lf 1597587)) (node (lf 62126769446957) (lf 1026927929907249210) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079625) (lf 8486340035802906968104) (lf 16175079625) (lf 16175079625)) (node (lf 139104396091565) (lf 1071977669606621276) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525703317) (lf 3293509) (lf 129755526299716) (lf 117108525703317)) (node (lf 12416622761) (lf 6641530511643681980440) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057755) (lf 9298194936729743179822) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023669) (lf 693635708220506124) (lf 2023669) (lf 2023669))) (node (node (lf 10537361557) (lf 3539321) (lf 10537361557) (lf 10537361557)) (node (lf 9298023808194401632412) (lf 8855148809891132719132) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772459235) (lf 135802839924744) (lf 15772459235) (lf 15772459235)) (node (lf 8523833403) (lf 693635708220506126) (lf 8523833403) (lf 8523833403))) (node (node (lf 6912598055) (lf 1026927928028200990) (lf 6912598055) (lf 6912598055)) (node (lf 56630687899719) (lf 8855464061865049227292) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738601) (lf 108856349188132) (lf 66527500738601) (lf 66527500738601)) (node (lf 2105473) (lf 9932505108) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 1044938474622779440) (lf 1543577607)) (node (lf 1482805) (lf 954873085252239432) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 8486529186987256873000) (lf 64327135043605) (lf 64327135043605)) (node (lf 110621361578709332567834702) (lf 3221323784) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 2080563207) (lf 3359063) (lf 130855172161606) (lf 2080563207)) (node (lf 12685107355) (lf 8412426949922274918424) (lf 12685107355) (lf 12685107355)) (node (lf 139103322218709) (lf 8412670162993851039802) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389599349) (lf 891797393312530444) (lf 8389599349) (lf 8389599349))) (node (node (lf 52231030431759) (lf 3178881) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114341567) (lf 9371702679952213475356) (lf 17114341567) (lf 17114341567)) (node (lf 107598678058756990325784612) (lf 140746078707720) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926889361469) (lf 108856349065230) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 31339370061833) (lf 1080971124227833896) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259986953) (lf 7895981169550786134046) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 129754385449008) (lf 128108608430249) (lf 128108608430249)) (node (lf 70926889394241) (lf 129752305074196) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 122891) (lf 3211569) (lf 15838576688) (lf 122891)) (node (lf 417831) (lf 1144030866671910996) (lf 417831) (lf 417831)) (node (lf 9003002017000365523092) (lf 9297969755648862617644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946225) (lf 108856349065224) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261038683667218452) (lf 3391845) (lf 130857722298476) (lf 1261038683667218452)) (node (lf 35738221977645) (lf 8412526029114077249560) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664121374) (lf 9372026958916594040896) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980549813) (lf 107756703318028) (lf 16980549813) (lf 16980549813))) (node (node (lf 12953297049) (lf 1026927927625547800) (lf 12953297049) (lf 12953297049)) (node (lf 11806492703664705568816) (lf 8486313007608072929308) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 61029942616135) (lf 12012879886) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224719085) (lf 1044942872669356046) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 128655344107682) (lf 1116999921515298860) (lf 128655344107682) (lf 128655344107682)) (node (lf 1794253) (lf 9150422816960100646942) (lf 1794253) (lf 1794253)) (node (lf 9150666052578913616040) (lf 1062957276212330564) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 141304224751857) (lf 7231970438291049119770) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 107756703318052) (lf 286739)) (node (lf 61026184060943) (lf 1008913530995081268) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 8264925063722461151272) (lf 7449731087) (lf 7449731087)) (node (lf 68727060930605) (lf 15838576691) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46730922074131) (lf 3309885) (lf 127555966140476) (lf 46730922074131)) (node (lf 1515577) (lf 1117019164512288870) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 8486313017503677579310) (lf 6376087579) (lf 6376087579)) (node (lf 17248952557) (lf 15972810760) (lf 17248952557) (lf 17248952557))) (node (node (lf 15944730714125) (lf 3506545) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557138605) (lf 9150620972045170425880) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490653) (lf 9372081028500401651824) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303956283577) (lf 990900775847247884) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 55528894341157) (lf 1116999920441557020) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 9150485866255372320796) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 846761400327438362) (lf 66527500755045) (lf 66527500755045)) (node (lf 115457138711704186634616894) (lf 7305604288900155785236) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1409359877) (lf 3326223) (lf 1071964470836232228) (lf 1409359877)) (node (lf 11216124835161333678124) (lf 1135014320964337722) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1080987069697327304) (lf 8265006128515753967656) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 9298240007368016167084) (lf 1071978769118249054) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283269) (lf 3227975) (lf 8707854102468317904964) (lf 117110136283269)) (node (lf 12953526425) (lf 7895909108658213191704) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057693) (lf 8412553066105004310580) (lf 68725987057693) (lf 68725987057693)) (node (lf 2007219) (lf 882786895388639244) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230805) (lf 3391869) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592303) (lf 6420223628153316507676) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 1466376) (lf 1876069) (lf 1876069)) (node (lf 16980598971) (lf 1071938082556772366) (lf 16980598971) (lf 16980598971))) (node (node (lf 15503515811) (lf 1135014319085289502) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 9298194926834138529820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 2023460) (lf 62129453998121) (lf 62129453998121)) (node (lf 70927023841345) (lf 7231970434992514236436) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2617368583) (lf 3522847) (lf 990899676335603760) (lf 2617368583)) (node (lf 93091568025198314593337380) (lf 1035937878545055816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509764628) (lf 9150620980841263448104) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140203907735783) (lf 127550328242184) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893319) (lf 3539287) (lf 122060555403356) (lf 10268893319)) (node (lf 16845856923) (lf 6641584554839210524696) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976811344076) (lf 8486529196882861523002) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389566565) (lf 1062934181702746124) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613777367054) (lf 107215269134347) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819226783) (lf 9297933718055750565916) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 81371846574092) (lf 130307497681093) (lf 130307497681093)) (node (lf 114852675792889672658419804) (lf 129749620129806) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 89464347826477860678582280) (lf 1144021519011135528) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 8264925058224903012382) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 12617932860) (lf 136904835899593) (lf 136904835899593)) (node (lf 70926084087873) (lf 8707854076080038838292) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1206988891270258698) (lf 3375413) (lf 1044957166320730160) (lf 1206988891270258698)) (node (lf 93696104730989123072213014) (lf 1080981571400237142) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232641372183) (lf 9298023798844391161900) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926084186217) (lf 393224) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 101165338640532) (lf 3408231) (lf 8781713156148537688168) (lf 101165338640532)) (node (lf 68723839311917) (lf 7379535382582227583000) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612375) (lf 8855446071655795523656) (lf 140202699612375) (lf 140202699612375)) (node (lf 9298276040562678857908) (lf 122052099309580) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15101075613) (lf 1135014318682636312) (lf 15101075613) (lf 15101075613)) (node (lf 12953559225) (lf 7084387479601361141788) (lf 12953559225) (lf 12953559225)) (node (lf 108203214782563847118798886) (lf 974862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224653501) (lf 1153030364848504846) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 26941055082509) (lf 878304193596047406) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925327) (lf 8412724190796216795166) (lf 1925327) (lf 1925327)) (node (lf 8255283307) (lf 13288128563) (lf 8255283307) (lf 8255283307)) (node (lf 141304224555201) (lf 107762474844186) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 129749620228132) (lf 1106053)) (node (lf 130854635823270) (lf 1116999922052169780) (lf 130854635823270) (lf 130854635823270)) (node (lf 14966972615) (lf 7822230227550390878248) (lf 14966972615) (lf 14966972615)) (node (lf 13429788193594314407980) (lf 15972810803) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 46732801187861) (lf 3440961) (lf 8707908141265799938108) (lf 46732801187861)) (node (lf 8120639541) (lf 1135039060579942512) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 8486340039101441851438) (lf 14832853147) (lf 14832853147)) (node (lf 958563) (lf 2416033804) (lf 958563) (lf 958563))) (node (node (lf 51129237069837) (lf 3539315) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472877) (lf 6420178592157042720796) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821471) (lf 12012601352) (lf 17248821471) (lf 17248821471)) (node (lf 1153058410315284664) (lf 15838576652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88255274378863047984037892) (lf 878297595452440606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571875973) (lf 8486466129995403804700) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243881) (lf 10335739930) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304358887647) (lf 81367081975828) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 15570108452) (lf 2483134469)) (node (lf 434227) (lf 963877535526600768) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 8855337967672552390696) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007367613317292) (lf 1153049059969204328) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7822230218758660702340) (lf 3162443) (lf 8781695121958818873412) (lf 7822230218758660702340)) (node (lf 1531963) (lf 9297861658262689251352) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 7822284277342989189172) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056419) (lf 999880487445102604) (lf 2056419) (lf 2056419))) (node (node (lf 14832607389) (lf 3539325) (lf 14832607389) (lf 14832607389)) (node (lf 4228341791) (lf 7379454319987958022172) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971973) (lf 120954265763848) (lf 59930430971973) (lf 59930430971973)) (node (lf 16846119099) (lf 846761396367736846) (lf 16846119099) (lf 16846119099))) (node (node (lf 1384489) (lf 878304193193394216) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 6641584558137745408030) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835916005) (lf 135802839924784) (lf 136904835916005) (lf 136904835916005)) (node (lf 70927023743073) (lf 8117450179329202356244) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 108862792450183) (lf 3227941) (lf 1071964470836232240) (lf 108862792450183)) (node (lf 134702859460757) (lf 1144024269602144328) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206597) (lf 9372026945722454507560) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203773452463) (lf 846758097832804360) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 3318163) (lf 140752253354076) (lf 10671546503)) (node (lf 35738222026797) (lf 9150341748868272947224) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298154428528259072156) (lf 9298194943326812946490) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 7852564533) (lf 107756703219724) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581552459926) (lf 878296495538143256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356260913) (lf 7379481341585722294300) (lf 35738356260913) (lf 35738356260913)) (node (lf 134706081079493) (lf 1466380) (lf 134706081079493) (lf 134706081079493)) (node (lf 114852565098911132447113276) (lf 127550328537102) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127555698237606) (lf 878307491996762156) (lf 127555698237606) (lf 127555698237606)) (node (lf 745551) (lf 8412526032412612132894) (lf 745551) (lf 745551)) (node (lf 136905372803241) (lf 1112497972765573188) (lf 136905372803241) (lf 136905372803241)) (node (lf 141304359002353) (lf 10335059994) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9961593097067773902854) (lf 3506485) (lf 8117450201319434911804) (lf 9961593097067773902854)) (node (lf 1515671) (lf 1026943873429831776) (lf 1515671) (lf 1515671)) (node (lf 122609976631495) (lf 8265105209906579554348) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577380161132323242088) (lf 12616957960) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 50031738740763) (lf 3391851) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570745373) (lf 8412553050711841521688) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265145767599913156766) (lf 9150666034429723279432) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 974935) (lf 12616957964) (lf 974935) (lf 974935))) (node (node (lf 1843393) (lf 878296495806578716) (lf 1843393) (lf 1843393)) (node (lf 1597507) (lf 8486340029205837201436) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 127551335628814) (lf 131407277777095) (lf 131407277777095)) (node (lf 139104664395965) (lf 15838576654) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 59926672416781) (lf 1008913530592428078) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053962173398220994) (lf 8486529181489698734110) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16846266603) (lf 1071965574978715718) (lf 16846266603) (lf 16846266603)) (node (lf 9482770506747171700928) (lf 8781532969282489057306) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 12616957988) (lf 1204359)) (node (lf 62125695688745) (lf 900827140340645946) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695945) (lf 9297969753449839362088) (lf 1695945) (lf 1695945)) (node (lf 139104396091627) (lf 17181335680) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 83418980840616371454885892) (lf 3178821) (lf 8707755023276515573828) (lf 83418980840616371454885892)) (node (lf 3825541145) (lf 1144052856904466556) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 9150485876150976970798) (lf 14698569883) (lf 14698569883)) (node (lf 1007667) (lf 114700) (lf 1007667) (lf 1007667))) (node (node (lf 51131384569877) (lf 3424633) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905906333) (lf 7895918118056491204636) (lf 139100905906333) (lf 139100905906333)) (node (lf 2105569) (lf 3422945288) (lf 2105569) (lf 2105569)) (node (lf 8523849851) (lf 1062970465587003404) (lf 8523849851) (lf 8523849851))) (node (node (lf 2751782947) (lf 900827138461597726) (lf 2751782947) (lf 2751782947)) (node (lf 8412670170696942895236) (lf 8486511165991677591580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642341) (lf 12012879908) (lf 66528037642341) (lf 66528037642341)) (node (lf 9445881521099734106302) (lf 990873288056274964) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630814725) (lf 3162395) (lf 1062970465587003428) (lf 4630814725)) (node (lf 1482931) (lf 1080971125838446656) (lf 1482931) (lf 1482931)) (node (lf 51132995625029) (lf 8486511172588747358248) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826572574767) (lf 939622408) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080579607) (lf 3375445) (lf 120959567364166) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 6862900447727854010392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 9150620987438333214772) (lf 139103053766869) (lf 139103053766869)) (node (lf 1859763) (lf 84664811470860) (lf 1859763) (lf 1859763))) (node (node (lf 17044242358287) (lf 3441023) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341855) (lf 8486258964412544385052) (lf 8523341855) (lf 8523341855)) (node (lf 59930162274341) (lf 127555362160648) (lf 59930162274341) (lf 59930162274341)) (node (lf 68727732019293) (lf 1153006175592333326) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 31339370061861) (lf 963877533915988008) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486466157489704943750) (lf 8486258965512056012830) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404873) (lf 2023472) (lf 132506789404873) (lf 132506789404873)) (node (lf 70926889590881) (lf 8117459186528457113620) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 9740205152082650513412) (lf 3424553) (lf 1044943972181000240) (lf 9740205152082650513412)) (node (lf 1098979476296319124) (lf 1035944475614822484) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1098999269653364932) (lf 8486285994806401679404) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372022478413690945710) (lf 1044916484389896200) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253401) (lf 3490145) (lf 140752387571806) (lf 1253401)) (node (lf 33539064504349) (lf 6862972505321892069400) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001951) (lf 9150593972437638709312) (lf 53332690001951) (lf 53332690001951)) (node (lf 16712114389) (lf 122052099211276) (lf 16712114389) (lf 16712114389))) (node (node (lf 15100797081) (lf 878307490654584856) (lf 15100797081) (lf 15100797081)) (node (lf 11806208975238779568176) (lf 6862999529118679597084) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1099005867797004484) (lf 129754385448972) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 141304224768189) (lf 12616957966) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12550774947) (lf 1008913530458210348) (lf 12550774947) (lf 12550774947)) (node (lf 876635) (lf 7379535385880762466334) (lf 876635) (lf 876635)) (node (lf 9150666052579048063144) (lf 16577495108) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 141304358969569) (lf 891797393312710682) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1812127763) (lf 3424567) (lf 8781532987974186729532) (lf 1812127763)) (node (lf 1466519) (lf 1135030264486920288) (lf 1466519) (lf 1466519)) (node (lf 1108003719927611542) (lf 8855473077860397006892) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132507192107241) (lf 13288128520) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 102815008792731) (lf 3309933) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187741) (lf 7822284261949826400280) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371950412022486253726) (lf 9372026976508780085344) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2023639) (lf 1062952873400696844) (lf 2023639) (lf 2023639))) (node (node (lf 10699552943005363372067) (lf 878307490923020316) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 811075) (lf 7822284264148849655836) (lf 811075) (lf 811075)) (node (lf 131407143297191) (lf 140746079264782) (lf 131407143297191) (lf 131407143297191)) (node (lf 9445872513900345000124) (lf 1062977062656868366) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 59927477723149) (lf 1116999921649516590) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832738501) (lf 9298194927933650157598) (lf 14832738501) (lf 14832738501)) (node (lf 1958123) (lf 16577691740) (lf 1958123) (lf 1958123)) (node (lf 9482761497348356702400) (lf 122056126218266) (lf 9482761497348356702400) (lf 9482761497348356702400)))))))
set_option maxRecDepth 524288 in
private def p35485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2322938c3870c020fda936c60324d949be0c1802aa4db1804361526b8d2210ba903c491240d49a693383f6a3d71bfc8f552678bfa17ec3615227a44e0a3438887fea4cb072402f5263804e0fda930c49d020d497e0c181e8a463145c918525d8d12496e3cb865ca4b325cc0b0897ea2db0ffc8b65257870e1b0a92ac503096d494e123819aa3e70ab41ba43db87b60f5c8f95251840a0d54117524f887a12e2412c891104949362ff820303c9234649588d0a49717fc0f4802907ed49262ff83f6a48f12443cb850f09f549160418784a48700b491d52418bfe07a291fc49d020948f6016806ca4770f6491552398dfe1bec27a523784fa1afc2c15235805a017a919c2c7020d458e0598311016d210e4818842818b03ec07e80c522c6053a918c79709f51d7e3af876b0d8548be29c9026a29f070c8a7522d87d20f8c34285770cb148ae911806ca4531d340ff81210c2e442c037522786da0dcc1465225848a090c0155223a216185a910c1c10325453601681c92299487e3ff86550ff121ae46b886aa3d300e48f4521d80820ffc22c839aa437100c89e5219834643ca47fc03500e2442c30a44fd91ae23fa27cc4fd07da13e290bc3ef07ea13da90ac6530c9a0fda909c0d508f9466637d834d23311e8637d87a0a4230acc0eb520f8e3e1bcc3d5863f0f19483611f80a505520972905c05d104f209c4948812a41309dc1398156a40f144426a48bd917a0f822c3c6f90b0d205e48c88168e371be415885d50e35481637c871a91f724ac47d51278df2449a901c2b5224d480626e9062a3ff1b7c8fec5d723ed0afe11c80f3057d47ee11c82bea3f3224c49cc93b127147de37c82b30e2947d6247814301f147ce03e80f8a3e3479c03648a1925622828f7c0f923db20fc40d51e9a3d201aa2c3c5db0b0d47ae219847ea3d30e348f3c825112222a28f2c8af123220aa44dc89b113a24da439c92110e5478e04a8250910f24ec44351e1822e3e322e0c5c123bf06ac2c251dd8a961b0a8edc0951f7147668d48250a3271be41599192a3af1bec27487a10506120a8eac09123a7467c12851d18df2174438a51cf8df2464a8e6c239066e03cc37882a3017e470a8e5c6e30c461dea8d5c6f1052e46aa8e4c6f905661b6c2eb8714a38f0d4432d51af8dc646ba8e2c2ad237f0d1c1ba48c78de21b2c8828709237e231a88dc1cb04de446c42e51c38296458e1379163109521e608f8eca901f203c43c4251846e09428e0c6fb0e521e72460c931118146fe49d891a90c3243443051bd812e408625680f31f25405644b891f9242247a770d015204207cc77051bb8dc61dfa8dcc0e9236f203449251b58e521df27edcfdb021e3b928d9c861121a248a8d8c23f054a09728d7c6230ef946b615086f1046e1b340c491ab8e12093c8d4c87112393e2e7c581171f65469e373877ea34b203c44d4839924220e2465c8cb11e3243447851a38df21b748cd82750e29468637c86e105561c528cfd19d01cd244641a80e69023204448886a4a33b21c441b519b8a4a1612438c93110e1466639a87a0837b0a4c11b81c5037a4474129487b902221ec1375197912e217e490885e91db24ec476519581ce09bc88d8834a3271b6c38a490b921a242a8c8c6eb04bd20ee449835e901b203441d518f84821bec39a86c2a2ff1bd4291917e84b708fc12d425f847e097a8c6d0550e86413a8c5c33523131c9415ec2390579461e0c581caa30b23b449d885ca30724ec46351818e521e7a8bfc3a70ae145f606880ee9067240c419517b886611923c2c4970209096611f82588f031e143548780a2f31b8c3c191778d6e156a8bac36722e709bc88d8892a2af1be48ab51718dfa06bc29585828ac71aa435c84628abb1574355856299ff338467f87cb1a0145be6718d0b0f5e34328b6c13508b213428b5c15511eb020c0824809901223d28b4c8fd11472464451516785020dd223ac6f708e94596158871aa2c7248443f43bb87060eea8b0c6f90b0f0acc38d44698b0e0a0c3d1446188c21ab4234515f8d521ae422f45878df611f435c879c83b306ac2c341d583aa09d40ec515d85661c628adc0ab08c9456615a871aa2af0ad438c51558a2a13f28a9c1b30a4a160a8a8c6dd0e25453e01b81ef229b01b48a5c22d229320744958866a2530f1c894514786f214dc019838e900f01b440f880711460e3a8a2c5370c29450e25b91419042234e48188d2a27f0de429f803f071d44f62fc83f6a277229c42cc8d710b144e624c86c2a26f0b140a98102a26b1a0c2f98630a2670144898c20f2249214e8888852a25f12741fb5109806e4424036c06500d944b63468630a25700fc0e083c52253012c02f51278db61c5a892c06700f1448e15981d0a24324c448948ab925222aa88fc6670c294476137886f223724ec43d5119878a432288bc029004215dc1dd510d8052006c886511580a201e2881c3530e52440a889c81b222324a4413483f925220fa887c841125620a2886c3f90739442e47f88d7104544260cb881f10af246442b510789561b443a948df91c2237a882c43108e1440e37d84ed0fb21e82880c34d0e6a0b4287fc33106cd43f637d865721f706cc2c44cb9852e0a7465c50f9852208dc0c782e7049d43de068847ca1eb014c1df50f38a4615ba381c6f10e0543c6148829b15d5) (ReplayFast.packedGroup 6 0x4a8c361533ba676420299ec1ef22564cee952923ca6730474222892aa61720a4415881d1142205c985923ca66f050c03b5335888a026a999d14b00e14cc68899114a65f2074038532d88064cae3b6862ca65311141c65327886e13bc23e53258e7618b2991c81b00e14c861a687350f4947762a891dca63f14942c1531d8faa1dfa98dc3e307de18c298cc8f110f94c5e219847ca5b3103c96c531586f2012c1e2880b11520e32989c1c90792017c963838ca623123407e530f904a01aa986c53b07920e3a985c039078a4ad40c5838ea6130d249455307915a207403553058dca1dfa981c8ab102548b63cb922ca6031e5c27a52ff8e6e0b4297ec0d301ae00aa97dd11100ed4be604a805aa5ef1d0c339861aa1e714c487952f58dd21582979c60709714bc635e8560a5df15dc1db52ed82f64902897c41b225d4bae26f83b2a5d3038402d52e78dd2156a941d28307394b963a186730c2d4b8e40588bca5c34b1c1c752df8552096a96ec3c507194b6e40680e8a5b3011489852d791ae23ba47ac12711e94b561b1888911294b4e23583b2a5a3115436152cf823a00d403852cd80820e82965c1272209244e24e8912a58345cc1b152bb888a0e4292ec7970ff5004641f848d01fa004443f5251891a491e03e80fca46f159c1d75231805a01aa90cc3ff008211641d051f58bfe47be20c85770cb547a60228076a35707dc91e40ed81d603b4146515b921621f28aac0452249446e44d8752a20b020c05950f382fe21f24a4c20f222900260a1890d001201da325c5eb041e192a49dc577077524c6022881b222244920d2c8c30891067e0d2819f045924be016911a818b01a4062492b80ca47a247fc06511fd201e01c8806925300d48f7492186f2494248cc6cd2355245e1bc92c0922b106c92e4913883648c2486c06923e9240e37a921891ef1bb48ad48e988264552234c6fb08d1238637a90f28ae31bd42b8456f8dea15ba1c6c37907190e461bc8390871f0de41c744718dee11c244ec6f722091c1e37887068e171bc438547058de21c12384c6f10e1111ce37b84728f1f1bcc3c7478b8de61e2a3c6c6f30f190ece1bd83b2858308e416040fd80d203f207dc06901f50eae1bd83aa87630dec1d843af86f60eba07cc06901f101ee033807a849f08dc1274253846e094a03ac06700e901de0338076875b0dec1d6406b80ca01aa037c06500dd01c603280709123106c9234863913a218a427c89d109d20f644e883c90a32484428480b9122202a42dc89110b520be448882e910324ac44040159256005242ac92b10a9233647088cc91872384461484591c221120bfc90d02fd239e48688e8916b243445a48d79262244a2f8c9310be122ee498892e917324c4473488992622222423c93b108d223e46b888e916f240c4a4480592322012457c919115d21fe494887e900324a440046a5922e1a92441c9150d4917c647b85f087c322ec1f0488191720f8243fc8b707c109be441826e90fb2204137485190fe09ba401c87d04dd05fe428817e802b200c00a480b90160052402c805002920064008014a4270de41e4853700664aea88ac40900ce4452901c6f924051c6e3f8871aa41f0cf490751df8dfa477a2e0c6fd0b8110e621c9212a3031bec8c051d1856647428d1c5b72345466e37e919aa38b1f8c8e251598df245628a8c6f922a1459637c9164a2bb1be48ae51538dfa454a0ecc6fd03b1451e1e49146877f0e0c1df43b787060eda87ac38321e91e7637d879ca1e30a7487847a58df61e923cfc6fb0f3d10ee1c2843a8e331be438c47158df21c52389c6f90e250e6e1c0839a8f471bec3d147178df21c5a12ec23f04b9161637e8584a1f71bf487d45898dfa16222c0c6fd0b0143e636b90f88b071bf42c143bd87060ef21dcc383077114b61c3852c87330e041cc43a187020e821cfc381073d0e761c0839ca22f106488b50f78dfe43da23dc6ff08f5120e37f848288fb1bfc23e44818dfe120235ac6b5246d48761c0921ca3931f9c8e452c9887a13428f7c065021e01f48f78070a58f228440a52c588320fda956c4952559241646b8904a58715342aa86c280f30144033837b102a20a4456805d00be01dc03c83ad01860cec0d0911aa58300e40fe853f100d4afe39781e6a57b17ac325511ba46a017414f911aa30b46140e552bb871e4ae68b486149033224440c478582561e1295bc74d096d4ad60259234a24309bc352912110f94ace3718782a5630a9415780b0a55f10d425152ad89261b0a955c8e3110b09bc44e8884a5532d3c0b58c6e908324ac420525f8c02497a953c38107f20e6a952c815103b24ac40e52a3870a0fda840c02d250d41de83b874321014a860f491018482440294fc20319054a7651c8a450f66290294dc49109a14a6632a924aa52f1ccc3d052958e9a185a949d1990cb94a4601681c900da4524119528f98b2310c3d98c5a85a309041a582d0a51b1d1c869528b84820b4223fc6ff08fd4a2630186c290db22444365287839244a2489c9130d492136470884ca50b49c436152838a5e1852928c0390a6e201a031c7fb24a21972030c06300020182940c3f907a649aa932c04524c949fe0d482ad03a522ce49088b2a4fb1a1c217527b89ea49e637f80d908fd49de04f8831923220c293ac91f11b949ce46e88c99242)) (q (ReplayFast.packedGroup 6 0x134c2498497094a06f2730c5ad0b2e2ff45d68cbf161e335407980911d4d06f6232808b18a216b42cb8bfd175a32fc6848cd501e60cdc17a86d31b1e06f47304c519d463b946288b3f0b2a2d0a628c0f318a2316460e87250da60b94160c7570582221c4964c518b2a31441728fe89dcb2f0c2ca8bbe9d4730ac2ca8c269d333b0474c8eab00fa3b92678ceb91d9a3bf47518cf11e45516601c91f10719515e1fa83ed28ab1bf437d86589fa71a247e95451808a017a876c05307753f4e0bc8fd3212e30e424b849506e250741b6837307ea0fb43fa865b0df643b406e945103cd42ce8598ff4a62700cc989507180fa41c2a29cf531eae514c03e8fa51f56248475554539dca3bbc403c379100d3bbe7d2810f20a13b967778eab19e23b927abcfe31fba24847604f539eae3a644908f52a0e33f947d69071209233c47ac545182f20dc4101544f87e209fc02b9224a1673eec83e90b319e23da2828d05118a63d4a876d0970fea1bec24b849506e25074249849107ea11f413f92ad030630da84bc3f507da1f843f886589fa71bf40bc837106e6125c24a941d1872312c1f38c4928963dfe2e187189a0b01f46294cf796562c641708b1a99e73f4c87690971efe01f4678c11118a74da4486d10f1219312e920925f04864ab2624c6570ca21fd261cc17906e60db43f683f507da1f6c32c86fd0cba1db41b88497092a50743b4944f01ba30de10181e681bb0fc40128021003603748cb45a1986e30e42d785a1189530e661b8c530b52341261bc5ab0b6216946244c35986a30dc67885a719ed30de2d185ad19e530d661b8c390b3e30d2a27c6fd0926124423e827f255a15f423d544d903601b2a25c4150d1210baa24c04525f74bec40d543b825250eaa23c1f70cce185aa22c13d09ed510e08e94352883450425a44d980a20eba269c4d307ce1362080c3f5020207a2166c2cd059e1e7a273c78909cd488e9118070875b01441d6543f893a055427b543d8bf2079a12ac255016150ee1f483e7058e50e60849437804a079aa1ac035023a01aaa19c04b075950c608b942f807201aa979c3790072111408e806b1036207c410887f1146234c9798390a85b020ca15c2c7021145762ed915c8c6f1b24381462f8c5e0fa431b542981860a540738835106e460c43884710d3209428cbc02b244a06b4146472da32e0d9a395c72b0e5a0fdaa13c33d0f1950962c788e0a8470e041ff83f6a7a700dc29c93d2a8431ca43ec877aa83f1b34384541d86824a2aa0dc71f0f195066368829b05d6478aa0bc7d706a219548c054158d96039c8db8706a8271ebca08c33306c5503e35486ad09d211f414187a0a81b193c3d1540b86620d8aa04d2150f3d483618e920ca80f02fca02c09501cd0b4607f82d0a8070cc4a00c7c1053a1c1c80a8362a7ff17cc31953fd8e521e829fdc41107a20e641cd85b5002e0eea9fcc68d27ef0ff42175255890e49529e5c0670286123c9e58076a7eb124420d83f6a7e700dc9f8c1fd00d94fbe29c9108a7db4b5c2b753eb90fe23e430b521787de485c27a83530f3d4fa64308874a7cf0fd431853e58256125c26853e38e0a40541b052d188ba4b42980c41b26014f8697d8812a2d7049c8b553df8df2177a9eec805103d4f6e3b6851d09aa0fd4316485b90b624029ecc76d099d4f5e47d8614a7ab00b49e9c615221601b29e8c03500d901ee116807b279f444443243bd870614a4292802b077a0eec20b8438a76f0e0c9db53cd8be619729e5c82f11794f26375825aa78f002c02f52e1878a00cc97053c58e5e4a2a89dd13b032d4f0e40c805ea5c344ac29f92e08c07126c30153c1893612649d153bf910a249a9dec03f0a7e0e429ddc051081201da9dcc88705794ede20c9268a76b083c03d5131881e44c29d9c2970e094ec626a84d10dca1cac36153af901622a41c753ad8e6a4eae1a6879e9107237c4415329807a4ca29d4c8bb0ea14e9e2198462a74b128424f93a38a9e155c36146038c060fda9d0c649120a20b29cfc53f223d4e76412807089030364240511f8bd6447a9cdc6e30ab54e66248921aa72f102c43f5395855209729c9c38b147511be2379120a723114c2fa538f825e020c084538d8922133a9c5c815103a48c2042c085087711dc21d5389875e0ec42028470a46f101c91b53878bea0fda8c2c1a3230a240a9c2c87b10ba073a9a4c383269144160979104a707015414643db87b601da9c0c077222601aa9bfc4030ee6116c26b512f8be644ba9bec1c522514dee022805ca6f300e429b9377a6ba01aa9bac5ff225d4dce1a482169277106449d44b38a0612ca2f0c5770bc14dc68f392baa6df07bc036536d830614b29a5c6e126954dae0a189288bef17dc88a5369881a050c03d536781621bb4059536590f620d40744b4d976218945a653638a3a13529b0c03903de14ec9afc06d26bb479c1c745f79052207403645f58bee17d4361535b80fa043c48653598306157a9abc3af040a159432d5253887a0e2c92980b4a6ab4ab436185f707ed4d4e1c0840107ed4d4625082cf02114d3e2069154a69b0f249a25337881a4cda9a5c2ab0e2d4d262f992c481770ebc8f29114816b02ec00c80b4a68f07bc0e0923d254a48d29a2c02d038a4c349639234a687127c3615341a54a01b299fc4030c5a4a8e3b98761255a) (ReplayFast.packedGroup 6 0x2b6c7ec904126d63d3a290c90f00de208c43585210d4e320c63a8c65045a31f41758095031a3e62353c229180a182c6044521a55231a43058c6a857707c415d820318c631cc56c80951d650aee29f85391e0d002641f9111081a002215cd101283a1fe2125c68127fd06e639283372772246a07dc2a3012a5052040c3f5092e02bc09b81350922210c56e8c01164e2fec0f381eb098619dc2978491092e130409b813518022bac102810d092612541f3944b078205ac90f85cf03aa02045a586a7058206e47a28f2b1eba03ec7b341b98a5e2d2c16081d5049600d40388823103621ac42c91110372103460d91551cc506e683c90b12056070c0dc424b8a5e2d2c0ea82b904960b046c093a285733e8460d8f86849700dc0388823103e21ac42c88170496065c0dc800b00be395a125c1c30382397a0dcc22b03360bac16a8c2c8103125c2488e99169a06e415c82bb04963adc0408ea68577125c2488edf01023afa125c1c30492092a15cc49709223bec0408ec28497305460f8acf1826305c16d808f1df6314c76141b99d363a5474b80fb8492070c60a8c1f05b6304a040c48526d2050c6298829001e000c11e807d010201fc42088551d5a35346a78ea901f64ab40cc819705720aec2908293049606e48904c1ba6d2314c4148003265d30062428d991ae237446df8d5b1b1638140a181f312512fee057813710860fd45938c3697e72eac5a58b68975742cc7dd807d1fe92de6963912896d33a9475d8f251a0a3b3a5a5c03926ed035606a802a964f090c0c192ac95d746c412e82ab243d2b761938c4a9087125c24a80af026e130c880928b283a1fec3fc82730d0a1c622a5c843104201c2193c3f507da076e37e86fb0cbd034e06980dd81ba055e56e81ff03fa403206ec0d7209207e480b40d783e607bc81140d39d322b7477f81ed1dc502be06e849709220fc4057832701a60d2c0ef92fd02ad034e19380af01ba034c3b4854b09a5034e24b849107e22bac0ab828b01ae034c62581db0055152e06e8327097e05843768b69064a19dc1014327815e037424b849107ea0c9c97f81e703ca090c0c1821502ae0a2c956876909a61b7c0b0921e864f125c24883f106e21dc4195832709a608fc376834b02ae0a2c06b80d324de4ab2057c491092e037490483f50036152c0f392ff06e21dc419584d3015e1686376825e8a97152c06e8491092e006c5a58157241216841b8877109a60a2c13f83f507ce512c34487ff0dbe3dfc9b692ac8b43152c1f3868927b6080a2a5c0dd0922125c00d8b4b02ae0a2c13f920907ea0fb45b492ad0a4a1684342854b0cb6077410183710ee20c9426980af04bd168624880dd092e006c5a58157051609fc5b492ad07da03642d08493092a0f9c59393a307aa512a593c3e7164e512a5b4c7690dd2134a5a7c04500e92d367668cf100fa3ae25a5c34f069649025a4c4dd1139236e49c88da964f0e5c2ae4aeb850a0d3c625490989ba50a2353c3f507ce1a0431694570ffe4e8c13887188b4315f487a41bd8d121ffa06ec6891872134c0de86e90cee1b7c0bc8497092a0dc4a0e87f501ba195c926436d8b4230d206ecc3909a606f437486770dda1b7c22b845b0d4e05e41b8836d06e60372160cfa51fba01f477740dd87ea0fb432d8213040a134c21e8179092e1254a0e84930922129410181e70042037423d83bb0782080c0e883d112122c9c5a4890715d60b025a4cadd16962d243058b4e964f2acc5a6837912562c9c7784b4d9fba414403e8fa4964f14dc9bc8ba71cc22cf2559d07315b641c47f24909840624245598adb05822bac7f2810f1de52bae0e481c31cd50b0662882c095b73eb47d18fbb26c23aea559cadb15662bac3388c8118fe163c63e4aeba8a614e47cb4adb95ba2b6c7d28eab122e3e5a56ec1f703e207d476a4adb9fb607fc0888ec09213080c483890915663b840f881fb208d2ace487809118c6319c3058c64921f2b7456d860b15b124267d58eb91f7207dca2c490799e6402a33bc3f507ce1a0431641bd987205e424b849506e250741b6837307ce3f4c34094571896084ca2581bd1efe425a0dec1d107ea0f9c340862d09a6512c1c983c128ae096c9ff81eb0c0a10f424b87a70c72129462481bd121e2acc16086771212241c48f88bb15d62c4c6098c1f0e4a0b94363875096271b349d94aeb98b2307461586d305ea1c943a84ab395662c9c5898acb15f62bac17a80f318352c9e5a68091164d2d3614f8cc1197e2f6c65986770dea068c19b80bf0472456a593c29f046e2c9c6858d091806336c33b86f503460cdc05f915a964f1b4c17a82510eb2203c49b4ab385421c2c49189251216237c33b8ab31852142c6664ab38a162fca487c605169a243c5938b1515662ca25a6cb7916662dec559c677169a247c484490f8c0a2acc33b8909120e243c48f88bb11be2da45a6850b16752da65b58bb505c21c943698750969b0a8438286c70d9a2db2559c337047218141608b4d15662da45d586f1054202fca0f81a3277d06f60e883f507ce18b426983930782096c302843d092e12942c5855f0d7e0a3405e81bd058231545fd8c29169a166c5d54bfb97f6166c6004c5599b2166c6694c2981e6306c17282df1985306e7f394591d850b0662a8bc11682306c61487250da60b9407982c0837b))) (q (q (ReplayFast.packedGroup 6 0x45ae24e916aa58b0f4c9fc52a988020f4c2a9839ca4df121c25c52638bf2078a91dc411243544ee89d838ea46f4ca407343ad878a0eb2919c40d00ed48c69e188a8a41710cc23d5209890e4e5a8f2c3c7246d46fe2f586630c2946ce97c819aa35340348d48b12a2e3020c081515b8e4a1d4a8abc6cf0e4a182c3a851538dae09428a4c10f02263c7a83cc6cf20f1448626f8aeaa1eb1bb40559394a1671b242d3909785421c1283ec2f3031e093a83cc6110e4a0b8c3a850738546077a838c0c301cd41be4439188a0a30a642d686cd0f964f8a824c059039d411e36385ad0e0941063698250a057226c3a850238bae4582806c6cd049d402e1528fe58dce096a7edc7eb0562449a571c6cd15c53f6639291fa9fa70d443d14fad8f5e3eae38f878e9f4751249184fa18b8619627ccc7071f2f1d4c7c3c8bb12393d9e01c93f123ce4ef27abc6c728013d4e9ee806c9e9f00b4022938b00bd3c8e15391909dff14bc5a54efb87a224ea779c6751d210f5e37083d68e5b0a6439681ca84bb0aac12e43d785561c62060c0c107ad31562048c5487af02fc03f83d700ed3bbe37680ad23613b963b786329dc7205c02d4ee18ef218ca76fc1131d913b561c183850b413b063ea91269d7f0ac43f091be9d6f08bc8a480709d571b7c8ab4ea98366085a752d1e5246d236641788d88fa70d743a387d29d4708b414c822e9d3741f40f98f089d3300dc9b74e95a2a60eea735c7770d85342e24884131a15398624b81312465397e0e081ef0465395e1ae92909b170b1c0814d81838208b203fc07f017e03e26a7c12d2859246602389189a9b135426883f70eee1d9422992569a17143427d4d05a5b2083c6794395881a0e52679d3cf045933c6028923699b30fcc0154cd3a7c20172666c02122e20eea661c03126f933062038c28996f14942c04c8380960f1c8949303246d05468a5806e810f021c0a88104990345040374c7f87ce4f9a63ec29704a531d620883d498e71d342f5922298d708e419b888498d3068c2b8c5230ae1319e18b878098cb0b1c0f2454b89420b2c2a54c39881230e2631c3d1085e13a432f4c5580a2444445593572249314601c838c98970fe41e683989893148c29b85ef25ae238261cc8ab222201441d6807708d6511261bc3c9008a4d1261ac40307ea187c26b4c2980960eba60fc1f700d9305e1ec81fd0c29305608692c8980307dc91d4bfb87f20f341cd4bf3896e4c3c46a4bab87fa144c347842e96ff51040384b698c6a2d3637284628a1f124428793d8889f5104037444b889e1a642254aff852a5012575c0c911391e2e38f878a95c70a5c3834add80a64e0a56dc6e10556096a56cc00910352ace96c90e69557012c1e2805c9233012443d490f839646cc38449078b4a1c22421c18920591a9e9f4825287430e843538093012232da353c6a715551c3e1c192c48d4f2b8c04b8afe8cef148c890465f88324bba2d0c0d108fd152e93181088a4317640ea44bf88120eb21d0caab16c202545bf4395828647a2193c11b00d50b060fc807085730ffc1cc428b8ef21ddc2ac41df8d961c1a0dec4c70dca1dea07ec4ed06a61e8a069c6f1054602fc42840cf808a4f8402f40cb80fa00d42a580fc815f429c86283c51d1902a611b82df1231010e02187710ed21db424a849707ea080c0548b270d12515a054c6a703c5028e06488c6810302ac2d04043819e19dc05480af014602041fa80d306e21ffc3fc921f0d021a1437d864f037a010c956855d26d9010e26086ed08b60cac0ef8043019603ba0dec4c1064a1bb456e40d38102028c24b8495057205c416040cf8102028c15781bc81530f9c06780a9072a512a054c0cf08b2115c25f80a3010202a490f837301de0a2c59380ca8153033c22b80a3097e020424a849707ea0c9c6258b270572078c10080a8819f034c33b40cb87e2033c065802a81a702bc3b480d30eda148424a849707ea0f9c1f6870f0cbe0e82069c3f50d0a034ca2b92ac8e1f1db424a849707ea006c353820303c51a9e10a82032516079a32fc55b0306149432f8659220230da32fc7d70406197c0f38215251519de29080a30102125424b84d30572059c160c7ff243e1a0492640af81020b040574579826a116402080b8858309f4138827f07ce512c1e680ef0082513a057c6af0d7e028c04080af0abe1a140b887ff0eda158215dc27104fe03ba109c03900d903ae022920b224902be15d824104860fd40f380a3010202a634481710ffe1dc410140a38102124c24883f107da1be415a80af164e0b0409a80eb0e3243dc342867709a602a4051802b0426015c1e892ee84270fd41f685790426196a33bc68507ea0f9c1f687d50cb2170ca254573842608541464521826e1dc426942c1815e020415a86f909260fd438c8685058204dc1b887710ff6134c23280d3255a463c11f832481a7153406942c1815e020415a87190df20b041f385cf28950b0659383f501a64ab412081e704060aee3b6867681a715cc9b640af81021da436f816509a5020624b8491090a0fd41f380af021a130409b84c3026a0204a258689078205ac3ff87fb0e1a1c3c37086dd220219dc92682050426075c10180d303ce006c1d082bb15663d5c74c82c11ea6306c9bc906e857714845b482bb1db5148606982030a422fcc4838bab0a76) (ReplayFast.packedGroup 6 0x17ac3319144a27700e429b913aa73304ac9cc546f86e204a40bc546d826a134aa35c11d0e86488aa34c3c52569023e047805ca673101499c54678392320aa32c23f016d518e1638202974f169c5d354618dc6158246dc78f11b6141a8a5d14b183d517e09b84d2a8bb09041219240a8b7102c99c545382520fd40834b798066451c0e48b78a89f10cc05944b5891a111408984b489f31bfc37d84f8a89307d43a6861aa883239c2a1489d81862272195c32b03ba0c92a1bc1a903a550b61a18374a78f1cec269484f909e238a203c5eb080e21fa89fc5eb080e2202639c033227e14fc0f881c1115231cc40c93c6a83f0d1c3d1541d8aca0eeaa0ac5eb0c2d023e0478800a80f23c4491540591ae23bc481540391da500648d8708a7f713f430d53f185d6388a9f5c53f2021346e01f853f03e2346a9f0c12d02114f7e09c84d0a7a744fc76d529583ea4a529e7c38b09714f2e2f5866727d54bb615b92eca75f186c11988fb10cd4e6624b8106a67301a499c538f8a7e07c430a5377a7620fda9b7c497271d4db68a08070896f123408b84b6a6d70f9c1fa8632986b100c3178c350c694d6603891e707194d566fd84451b114d169bb9328a687100c9aa426787c6099a99cc48f10fd4c5611f824106514c3612282410211005600a8d6aa61317e431652bb892e353a95cc6e908c949de2509342a4a3079c98481e2875f17e41d75245804a040a91dc3e707ea18d2914c3ed0209488635486b70abd48363b793fca3db1bf49ef51d18bf24d640f351a988061de489ec137240d44ee1e1838e9a0f159c33487891a0d44de371855e98e700fc89d4c6383fe31ca359c41118c50ef635983bca0fb10349e5505180664c52008c0690021411e1149050a01b123c9b540cb821e032a805c2a328293eb614a94069eff1b1ca014f5383fa4f4a325c6670c953bbe03292289dc300c491043ad88120eb2711c29723513806367907c9bf31ef48234327807a0c9a483c6c9120d035e0fb80d68a3b09f4a2740438a3a010a6e6c3f927f5370e018930c9b830de499c417f847605fa6d3c03d2575367614b900c9b170ccc7d644d988121362634c59318d131f63668c7c9757104c5d54d878dbe3dfa69ec297283d244e0aa89129a3f044c92849038b26240a68dd2b9071d0c461888eee92770c4c80546018c024db2040c2a901011826373920c81a303448f544398dfe10e22f8c6dd23a1099e1f78632802b17c400a803906f217e4100893b1a7a100c3bc86350c6614bc68d86090d06099c70b4d1b86f2019c11e823b1a3e346c6e14d3d86f2019c11e823b1b82388c69e8d349a3701141e493ae84cf099c68d4d478d0618ca49dc5f1040217e449d84030ef21a3431946098072182268cc4031dc117c668c85f11b9934f602283c903922004409805e8be300e41bc8067047a08ec6ce806d103620040228d3d0be2346a68ccdf91b9a362c01c837900ce08f411d8d871a8e07ac0368da710360e0c40080451a32125c91d4d479b0e17e46fc84031b9a362c01c837900ce08f411d8da71b3a01b4411881b10d6216440080451a3e346468d8497279e4d242978e170c62083c330868b045e0d746a34d9d83e607e46ce4d879b0e37e66e6801500720de4033823d047637040f9806d103620040228d349b1b0e0c1fb4d879b9a362c01c837900ce08f411d80510812200440293dd103620ac086811b00da01dc6c381f9027a49146c645f18a7617c26d3c03906f2019c11e823b1a52369c02281f91ea517c601c81f90be201b26c5cd8b022a37326c5d42f1036002489b8e01002a362c6fc513780ce0de49ee804500a234a26c5c41707064e62689c497025613520a9c1531cc124ee00a8df88d470d0c10b4609a6de07bc2f8c82310b24f3a254c38308220ff489e43af858e50dc081426780ce08f411d804525b2201441540159a5a47b493b80151c2e103c01c837900ce08f411d8045100a4f746c38d931056043409080771b9a04f46c54235822e4f8a00ad3450c7200e41bc8067047a08ec11a8051081220049ee881b00da00541e28d2c802b08ec1bc823d002a22b4400889f10161a7c13386a3071a0e3c1d784a90ade22f447786090be108d69a293f123da49dc1bc8067046a361c6898def1b2634b449d8083008a005c02a93dd021a04846e6913727c14fc66f783d11c0d4d169a283c91a594f9e3758558a68b00e41bc8067047a08ec9f38045268a2004409805f039236729f3cd1b26c2347a49dcdef1276381a8f6c117286247b49f1c23d04724c429eec23d047600e49ee942ea38f471c32c53e195ba4f6e07682549b17020c6c553d98a22134293bc039047a08dca1a844524ed4dc601c937128694f3e11d8237006e066293bc11d24ee207a60acc51182a50ba495c37912554f0e3478632a76704bc9225221847608dc910539f8fd2480a9cbc49527454e2e0f8939ea26f04a489b538382aa12749bec129020944ce243944291ab235441294349d4b01442048ea522654b4e2b292d309ed4dde8f392cea6af0ad438b532f8052078a987c41707ed4c0e21e9458a5ff07dc49052fd87ee495e1c29256a4630f24918527d882a49f2918c1c92462451a97cc6df0e254bbe62a8812a4d30e0422884bd24d142060169081254a307a96bc37b090e101443f52c989da1e82963c52f0731)) (q (ReplayFast.packedGroup 6 0x312629e8c48a4a700fc92953b187ea4ec2ab6c73107ed5456a8a8828aad720a440e8e9898a701f40898c529dc707040168e992212207c0058ee2aad3115496152cb8f2219628b6c497008211649d9916d02be4b2aab3c4df211955960288797083602ee32e8659040a159405d5563840a47d2203c37b080d55861c083f92491557e40d881f1156228c26c858d071d557601881c100bd470e19d829f034203848e1455b8d7a156aaadc1f1032d556632c91c7252d555e89583c525dd555628f944aa88f17aca2355538cd6083c8a75551878a3152aa7c6bd0d56118aa81c1fd0cca17aca81554da2a24be4966554b87a649f2aa4c4592a8f01045fd554587a249f2aa1c3d324394ed620793b48a4f149c311939aaa830edc8769316a28713ac98b50bd83ee42e60fe9010a16b04748a192cea0b3416485a90bd0cea415282cd0b920a619bc82c50b98ce619c485c553fa69602c2a9ec121058154ee01b806ca6634cc496755398ce2453aa9bc3152a6b0bfc0f355338caa0d443cf503f83de07dc81f55318a7e369aa97c0951f690d261a481e6aa5b54948534d119a1e45bc674cd0f1a213396674916f1a1e3392674c7b10f721eac674552b869e085a688c7c51a21343e3e587b51a1d33963d887a919c9343e3e08d0eaa53413483084451f4d1b0613f86c108f9549e156942caa4b07f40fb900eaa47429c77381f11dad33ce6799124aa43017ca8fd4bb26f504be24b812f09a10b2e25082caaa3b1db49b1408f805e023a987c49d07064c3a9efc50d27bd4f6622c93d8aa37206ca7f5519802e015498f839c8423206c88892d904214a562f586672529545e0aa8784aa2b2074a7f525d8a2e4972a89c52f25995446289944aaa1f00b4038450f8806143a295c1af0a5616129d3c6df274d54361288123108a21daa85c7f10b921c5263ec09118f9542615886dd0fe61c5a9f8c7c127e14fa612793e90399501614a809504a53be637a852328093b0e76181f303de406a761d04303f2403a680c6c10d5e117a670c11502363c9a66fcce11d86337c3dc8d009d871edc3e78cea99c31f2c3e487b119c13ab677c8ead02263b0aa83c28704ea03baa82c5dd238e0acc56e55038e8648aaa80c38107fe4fd2393c727057953fe08b806aa467011491954fd8dbe1c5aa7dc84101f153e635786c1047e0914a7bc45f0171496e20d925aa9eb1de4a2f54dd82565372a79c5f308064fd2a76c27d04f653b2a74c205041e53a2a78c4010aa60f3c1ce54ef8bf2529aa2ec20528b953b62fc94eb842e529aa74c2430482490471c54e78802154c31654e583d650f2a71c201287b090c120943c9b6735140e08db2833300ec0cc4b8382722e0aa6ac20524814c5620083cf29a92e0e3bc931496df2e0c1708b6ea9c304c4a6e54df8da6456aa6ec49726194f861f38d4e8597020c16593e0a9b71cec91554d98032042aa6bc6eb0d8550ee201943aa72f124c9cb51e580964792a6ac5530731534e01881c519054e769ce8900a9a30a840e554cf90b61852160c037058153364e9818d13c1532e35c877c833309240cc54c9806e00d47cd5137870e0f941f98633226e18c2a63c10f1fd538ee71c8e3b05193e2e7c5811502423e4aa62d191064551d62568fc0a8771de4a3a4e6b8ee251d23b2c7651cd54dae18c80b6a3a30feca45850d1036227c60a5197a87647443184effa32e06c4146462f880618bc9b58eff09a9530e0fc9038a98322841c6c093071947462fc91d08013045c0044d8da57e494263acc751b1a0f52a45c4130a1a522aa5dc29f008a455403b81a129751dfe36d877ea7b3124409a93d8a6db00e4090936d297f1d1c92a53258be64c92a5ec3f509ad52ee05f833b232952e60c081e89dff043477f51d1858e18cc3ba91d0a537143494d54b38106049c05850878812103484348cba966232a63fcc7f093e4772a5bc779080618d2a5ac1171cc9139e207848f0286139a61ac7791869232e26c84bf277644540d388e111964482a32c24528c9179637e86f90bc952ce88a863d09b152c6a3987170bcd52be89387170dbe135aa56d2bb1fad52ae6a783f518c91e3e49c878ea95315842ee54a78482090c0f454a58e764d62a0ac7452829243e150890ea9473a241e290c0a3cf3a1c1e290bea23344647484da7a59e479c6d354a1878642faa4fd49f29420f0c73f54a19d16527e1e483c5218552762bb865f21da19648e3847d0d721e82a4dc40d10fd52663a19414a7f74fec411549791a612e2a4ac743211535066a08d3f051911e656e8479077d524e39d94918a360fec26a46138bd6198c3094cd3808a334aa47c53f0a6e40da190c23f04820c827e8c11b02423f42a46d23d1cd117861e885e0a917124461c54898cca17aca43c7450236488aa0ac6652829521608d8070a90748f4952937aa6bf14bc9af54818a7e40daa3fc6f90df61ff2a3ec15502520b1c9304211881e011440d881f2222205c03b912504220172909c5eb0cc6484aa3dd2770215318e0908c62925f045c7a74211817e0cec108892ea8f320744508c1480eb081409e8074a8ef0fec28c944aa6b300e426784d5087a04349ac46478de61bd43235475892e04c426a547387f61464935528983d2497c944538d87f614349c6544fa89e11f2991c10f28b64c8a908c1a9242151c60f79038a28b) (q (ReplayFast.packedGroup 6 0x178a432c27b0d7634843cf8e2504fa085c3308271048609fc1208865041e53bc0f48d451c7638f42f48ca290cb348433088651a8a34fc6a4868d1a86326e68a85eb1935219613e827b1a42085c3308dd50d1a219411681c11c32389e96c8829103a48f46a84dd59a4253bc3494ca3993a358464fcd45005a01b4411886b1b6608ca64ec241047e0d5410e835d1baa3584016922b0e761ebc3e3832502da311264dcd1d006e48aca9d882310d6241411787af0c952196022827b0d761e7c13e827104fe219c43288fb22224b645a791251c7638f409e83d9081a4b947178d0b1c4d31860d193e898bf218c493909698bb317c6308c5d193e18942c78c9a98c316442cc8c610c4a328a62fcc9d18be329431285a5194138a6107840f19e5389613e827103a1374e95294689b37189c3d48a429acf0dc41924d5d84064942690c6890d061a1c3308d211aba357c71893c71af253a48a64d5d84e209f413d827f1b3635746a08d1528ba453c68e4d5d848609046ae8d751ace352a6aec243048238946ae91ab1046206c27e91111ba61852712c045048609040e494d519e608b41ec93d710cd366e6b28d9b1b8b09f413d827104fe350429c8d1c9b37090c1208dc51aba46ac411881b09fa44446cd8dd387b253548aa4d659aea14e46b24d9ba222185c39d8dc51c6e4b943a28e251ba60feca708d9b072a44f47144dc58a72090c1208d511acf53548a64d218d0e1a0c3308d671b8e37146a98d21008a48f440d911123e23d4c6cf51f1848609041ec91f0a97b166454353c78d06350a97ed56104fa09ec138827f1a82070c68e51f1a9aa44928a4c823207e13f421e93c70c3513ce279835301b21e8435c8482a2730cec05f887a971f155c97e4b8d8cb61e7a59bc39308c116be59b8b43171e16bc5d84b37971a2cdc2d58b40971b16c42d68b8ca07f00e48f88390a0130e141c083e509aa119a7c3c73924ad3c7ea5e8d189e0b0d1c3d04ec58e6644e2757cec51e0a044c75748498192137c0a5884b1092232444484710d3a0afa76ecf8722b533660fe9530987b3b748094c3b9246247447388c10a8e1a8422441e19f9e452480441b199b206040d881e0967330f461d84af09562ce261ecc3d188612b45a24edda07e3c7c0f88edc99b3060466c81e6987730ec59d4ef19c8e3bc40e28ed29dbf3acc76f8f10ab4f0f941f9863491b71c7c270833f11b50afe19b82be829b136c0a655a5923e1c1aad1c4e1067e3eaaad0c2e522b5567e3819275a4ea141aacec9890055566e4c0802aab2b566caca8ba8ab37566c59e858f167d566e2cd85a717494b361f194949283100496646798c16250433c55998d961b445da4c7b854231eaacbc219121d30ee61d84b11885531e1728f8a87c70f8c1f384fa9f171efc84a4ead87ca0fc4268487990f23ab47c5811d298d3ab643c8eac921f06844874b9197122e3c3df8b90a97b0fa4a5e548389ca2baa783cff320f604547834ea78df21bec3fa4cef99de41dc8484cef8e8e1d148574c3399de165c6194b7196e216645bb4ba38a5e520c5d14879ab2e21e475381191d6921e60888878ab2f046c7c55595975a164c5a154838b4e167c4e34ba393962a542d18a86973b12c42578a5a972b00b4a414b2d965a2e745ca84e517452e7627084df17392cb65908b1f09ba2cb2a8fc6911df93a6e74d81f503ee3bd298fc1a92a551c3e019840d1e9e3704035881f102e206c888802d2a3d17f62899280896f1d0c25b41b5876e0ee429281b50d864c7c25085fd0e1d5116033911110fe01dc2429444a3a312448e8557f892e55fa9aec03326ba48f205dc051081202eaac9c71322a21b6c316559185be02448a9558f8e621e7261ac139186956362229442ab171a0c9fb558987fa4f0aac3c1a9042d4e761e68e7ea28b00e49ce9144a753121420341e58d9a2c4c9d4891c833717e40f241958062016a002c19b000a0652ac2c53f0a7242b2917c38307020f528bbd22f214913ae3549176890313ac24055838d7a1adc25155818d521adc2b0557f870610441fb557d8b8a477a33dc63b0cf555eea4f90a48cf71e3433d894192162502abcc5a92aef063481b53c1850209cc0e853878286033a918c03324614bf61c093c1270d187e3b0861f0ee64bf2abad4bb00b94c1e016930709b155ce02093a3073953c602094f08673221c19c510fa6b6443c1ca557181de05e2aafc50d292b104c21752f38dca45ea946c065090e103497948cb903622ac888955f11954626012810aa30f128424f92c2a2eb53fc08b8ad8a2af514440a88a11b85226e3e282db06c2226c8ab516f8b4e06349f84c7b834208648c342a7854e3f923aac7550d2a1d621b4c6f50532068c8ba4365866e4622130c36904c20d9263cc7dd2a6531de63b9495212131de3a2928c97970b3c9444bc98d9a47645894bc7978e31dc5e484e518f52f1e63c8bc709ba2f2a63cc4df09c231e2687cce522de343c67353438702153c9a1556f902a017a9ecc3ff27b155860e081c9206d5206a40907a99cb1e1c672551d88065472a6fc2e129bd44de1c091368bc31a1c2f0533986f64ce21d7c201075d192e207864aaa171054ab054c98562542aa02c6d928090ce619c8726810b12640425269807253226fcc2a11bf1450e06c914280f3102403c4d4d82723532262c4c524d1) (ReplayFast.packedGroup 6 0x20dc56a8bfd177e2f645928bf70b4e06340544ad595d22cfc60c8ad5188e0244ac880bf233d2ba65748ca51a062c3465089a91749329619b8239199e32945d68b0f03420b7c0799591017e363c88e4ccf831a169c66780a91561333e3788337047202fc0548b5b0342323e9df8d3c95d3323c65f8b6715d226a60d091cc906f26a46588af919aa2ddc6138ccb017e1b340488dc701ce1efc41b8cd710e21ca48d78253031a333a91fc735233244043cf923f093a009cad79214935326a45f28735233244043cf93752b5f18a41015585854a0c3c1ba557381221b4c17a950ca74319640d9865ca70b00dc0fc806ca50b180c942534d880255ca295c401073500ae2958585070e00aa9a1c32f03420a649c251f18be619fc32c4c718d1e18c234bd0af2b0a40a22a4d2d9041e103c9d045458a8a1a5c2a44c6d98da31c278fc039183d34663bc8d1923e23c7a92ec37124b9350621e8d409feb44442f5887f001a44c271cc10f1c7239927f9c3ed292138e60878f3b22f6043c08d810d1fae38e47f98ff5008a400c8028e331fef206c88891311fc13fd62fc8fe929c608043bc94b72922155c1f684931b324d0a7f9d17b021e046c7f995af1fd13fce7f9810f1fc13fce0879003021e00d48bd8fd7038207bc1fd851b008a38cc411881f10b2205c02f805b0782024493e80051fbb14e48004e398236043c01a917b1fae0fec28d8045269a3f9c7ee81ef038238e47fb95af1fea38cc411881f10b2205c02f805b0782024493e80050a723fcaad7c5ff04021a0c68c4e399a0a38e43308ff52b5b17e41008d18a69b043c8bd8fd707f6146c022934d1fc2400499e8e991ff2206caa29111226240129bbd2ad26ed4e5e37f86fd076d48ee9cb923aab571de43b88692ab531a3420883d127ed55c60f7913c8a5b307c889913087330ffc249849525860e6422b852c9dc7037c2bac1ef1dc514b61f683f5255a15d429680210775537e956845124ce508a8bdc10f023a3ff2896cfc1022e3e42645c3fd225932261c9917a990f025c1284c6f8f7e12aca6f4c6d990e31bc3d48c6c990f1ed43d78c8698e3322c63887c119114dae9b580b284971dbc100824aaabf0fcc0148341068607a2a9dc30503cd2f2614b8bc8aa631b9422f54fb83ba1ce2a77c75b0ece495a3b1c7630eea495a259c4870e8612caa76c1c1006238ea9afc0390ef2346431681eb26bd53a60d3864311c147ee19b91fb0296213444654e1834208740e554d5865e3d5aa4dc35d03da08baa2ec129075d51361fc8398a7af17cc1fe86832b254f1e0fe8e36a58f10f49634e318bd638c247cc1f7223e23e44809111104a44c40008c1ea78b07c4822537f83e2070471c53418e4a0afa97ec413084a0fda941c90d0729123e1ca8143091e01f4a7d8828a4e7104c24c83f6a4630f246e051f187ea4dfc9c841ad835a085a71ec0391c7944f633581c91a0944d61fe9134a0170114918457f80aa15fc1dd4f998d06197271ecc55289938ee0229451104e44c271cc6671a0938de01b9341198538ce0fe923c898b115c2624e318cc63d4a717cbfb002e0ee2713c04b25de017a712c3f907a60e726fbc74d17e53756033949a9ba708dc198911d1aa5236e25587ad11b5371e04880e7236e2b8a6e2c4af11870bd404b88c29b671f549fe4db185461b1c7cc4d9f853a502a6bcc29d0d9635d67d6919d23c509ae04987c11eae09ac8054d6585621c526b0c2b10fe653f26afc347252d354e36982eb049d354636f93568d2b098c13487c706c5113634a869d0899250e272833f29063eac46689429a97137c89092730a0d0c4e3ed831306e9039602c80e484bb1b8412e4d498dc20aac12f40db8d921c2206ac0db01a9351636f917a8d4f1b5c0c686a70399350e18693c491871b441288877101e230c49b844d0d3a1d4a6a0c52f207d34fe264845e9a43131c22f4d1d878a30a268dc5eb081e22f268bcc551035345688992329a2304dcab84ced842e07a2651cce51a2233b264fc3fb2abd090e12181eb287a327c1218ca31b8e07f46cf4ca3993e090c0fb81ef1b61327e6a8824303d650f46af824303e2354a64ec5932aed24c6498923c9937129c2034c5d805a519a432c7a914891ad60168dd300d9090e6dd827d04f6348410b82430d6a53bc6bc46b584861ad4432827d04f6348410b866104e209fc62e81c9008a38a4a778e3a98bb090c35a88650b1609f413d8d21042e1abc1388d451a86083c347871508563172121c6b510ca162c13e827b1a42085c3308c9b048635146e28d150bd6185447c890122222094898800100d9090e1218241039201149188e291bd635841fc9081247a37dc4118411079a13f41dd81e9002e17a49414c9b9af6345c6b28d4b247a442c88f46b59ada348435a868d0d22198464e8d451a92350c1078c9a993b09ec35d8d210d6a1a443cf868d1c4a09f4330827104fe328c71d8e3d1ac248f4411886b04fa09ec10b8243048207a42f48db3193e327411648659a42198413e827b04e209fc43286911c6635d46a0820f081e011497e8cf290cb3484a76886507823484330869307a635b468d8d43194638e268dcd3f1a8a34942f58d1b1a3934fe70c8ca3808a38a40e08e2690cb389469086610d5e09c44328d7b1aea345c3468d790bd6352c016806d104613f430a852f0e2e))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c3f1817101520c5c18a82fd05a656140d787a12a661e7c26d86390c9e05dc1c98ae115522bf456f8af915ea0a5c3df84af034e194c577852115a206cc2cd86008ca7166493a8b1287271bc416982a3072614843298b7116be2ddc58d88b716a5194e1518653017e2f4c5f28bdf0b322e92329c2a310d232d465686c70f7e12bc93a870687271bc41c98c1317a62d7c65a8c8d196232b405f86c703420cec2cd81b30f7e1a7c9df870487271bc411b839316fa2ddc58d8b7516662d4c426859b0f7e44e448d8b1287271b3411b86f1012209444378393184e2ee46068629834e44e21c9c6cd0122094443782370de20e4c5f28c97034244e2300c69b1626501c2b741af81520bf41a387e32b0a06bc14b82a315c106be21681ae87271b34048859b161906ce5638abf0c522be20d7c0a905a60bf418a8317068e1f8cac28355036606bc6568b7517c226a457a41af836e1ccc083871d05a607ac33081af07262d7c5be8aa90f7e41ac6d88ae30466129c48e886710e22074420904100de491c76843938e3a1aa435c8ac715c22bf436687bf095e37143a98af1126621cc48f90411626022c2cc858f08ca2bbc1c98af683671cc439986b70de202a418b831505fa0b4c1a387e32b0a194c0d78ccb195a2dd45f08af50c0208dc3668091033a06cc1288c930d4344e443741af8e621ccc38e86b70d521ae416986fb04861a845638af90c0206cc0d79288958f233c5f48cb5135302fc434c6cd23a91a8639887330d6e1bc45af8b7d15522ddc58d82370f7e1804571819d036621a448d46538e3a1c040548317062a0bf416983470fc6561432986a10c522d7c5be8aa916661b343df80bf0b3641ac3828e23124a070496d46298c522b445708afd0b361b343df84af1f2e1c12314c0bf0c5232d4467c7bf095e36c2350c0a9062a0bf41a387e32b0a32b45ba8c2315ea02442cd80bf0fa1194e3508bb88c5302446e387d10f7e166c6164421817e47ea054c3470fc60dd405487330e621ae40b58161247e09dc0bb8629283e10942108652909b068c0d38b2e906f02fc635465389ee0fdc1c1847e8c531ccc32a86530c52492a326c6930856178a300c64f281a16241c192fc81530d1c3f19585238a05ac0b88161247e0dd414781771d7e0d543d095330f3e136c930864f0c52180441b80a90a5e18948d792070c9a233c67d8cbf175a2c3c5fe8d09095e213436980f301225432467c8cf13520b941708b669353425484887430f7e3fac5f880f3173d233e5d78bff194e26a4588484d85be0b845d7464d987e30646278ae915a918061a387e32b0a47140b5817102c248fca99879f0c521e841ba828f02ee3afc37a86010c9a46bc215884d18422ee45688c2b182630342cc88b7834e22da426c6f503461a844268cc519662bec64c8059046e02fc19d9364909b068c37a859b109a32a45708cb500b202fc36391b90e11213645b8af51552213457e48b7846e02fc69e87d112360244434d13916a51f4669e91b701cd1a865e98be716362afc5f4859b05ea2e92326c6390d4219345e98be717c62c6c55f8903031a23bc4388c7c8c9b19340d186f50c721f446688cb315f632644818237017e22da3e8c6390fa232bc48186c928051f4631c82370fa221a245bc33b263121a60d186f50c722bdc56f895d12060cec90a88f309de22140648af28fa308dc0d186f51a7a246c476913912063252350c6f517722b446158c2518263034366858f046e069c89c94008c9b166c2c98cd08c030d1c3f19585238a05ac0b88161247e54cc3cf86290c9e18e43d0926109b60dd414781771d7e1bec3c3824306aa2b1c3e888cf0c4a193492b92150c023b12326c7a1247e54cc3cf86290c4e481c31c8ac70c9a49840f4801b0c4a189c0d1864f0c72136c01280290162485443c84ef2b2a21a445b86a0919f1f8c1a3816b2a661e7c0b0923f249921363df82f521291a86573833704721bd405f888504de23cc467884d0ade052c35080f308e22d9245bc33704721bd445b80bf110a09bc42888f3124e2134445856f02961a6c07982bd05c234f45da48b7866e08e437a88b701922214137885111e62134445856f02961a6c07982bd05c22ada45bcb0916162abc37491bd160d21a60d186f5120623cc63580bf019221a457246298c524932434c90311da246c47788710b26063436b824f05be34f455a47d1866e08e437a88690fa222dc5a18c1115ae069c05f911d2b2122de19b82390dea163c45b8aa3165e02fc0d38c8e916f0b7c07986871fd921a65988acf183a2c5460547d183d619845749095208a08cc4348ad3116e2d0c6208ad70fa203cc257957295a72b5459d8ad3181e2c560d391cc95d30b7c1708b45235e2cf256ac1eb0cc2425482287bf0466219c47d861b2122189c3128c4c958f2b1c58a8bc3176e2eec55c82df212a2e943df858f178a46bc5de4ac795aa2ba45638acb17a22fe45948091066a46bc16f8c0316432c8c8204ac78d9a166c5638b2117de2b145e782df235e024419a8bf504a22c8e837886e958f2b1c59191af165633dc7c54ac785be42543df8ba5158e46bc5664ba58d9a0244586d1d91a792ba65ed8bd517ae2c648d794c717b92b562c9890311de23b4438891b15aa036c5ed4ad58dae063412782df1a7a2ca2054c79f0c9e1e8493084db2a66) (ReplayFast.packedGroup 6 0xb0c101474f8532446c1df444d8e521b6c3ea877c84b3247445d88c10f4e198430587ff0eb21d3c15282d3089a022c12c4849899a4c12238c7c308e120e62d38c7a906f1cbc3c146a794021f044ff469f8fae4602072c2950dae06342d482530d4e21dc136880d01c91a763748c888d3302fc198887a8c531b1c3df87068a0b0b4c56d44ef852a024436982f523a511c62558754877f1f14114836086cb030c57f434b8c564aca07fc0ff0696350a19ac31b054d075e2d681af8312388a073c0c909be1f346cf829d112e247c46480e682971b74a6440e9818641c441a883d2306249c073c4710d321c1a054c3470fc6561405482d3062a05c40b081b31abe13bc26d80e90116039c0a58b1f154250a458c414b81520c543f181b31abe13bc1a387330f3e193c073836502e2561407480b5011654cc26d836f035e08e418b82d3066e052c55b8aa7154a2ac455783bf034e0324314414b82961c940eb8b51066a0a8ca7e8b6a866b02fc34f891083af1c940a4886f0d3e50a45ac414b96da50a45cd40e7868e1f8c0b8958501520c5407480b5011606cc6af84db062e13bc0bb8161035e0bf416981d7066a0cdc07980bf10d2052c34e8725109620e4464847101ce0a5465d43358fc6357c26d84ef068e561419a8bdd28522fb219ac2430df60d1c3f18d5f0e6654cc26d95850e4a0cd441b88cf17b61b7c92f8ec4866b357c26d84ef0a0a052419a8b2283af0d1c3f181712b0a02a418a80e9016a022c0d987332a66357c26d84ef02c206bc18b82d3109a075c55d8acd066a2c8414b8293159647fc55c41239fb2048c422888c83af06bc07988e3068e1f8c0b880a9062a090c37d836f03660fb46af84ef0e661e7c32781d7062e0f9c903849d02ee0b4c0f5866106aa10ac343868312a621244d48fdf25223fea424c0f3066e2c044248b0293530f1c80049539d963b447638ecd1d9e0f1c3a18b0491c706cc3f18d5f093a06bc47180f31cc9238e12186fb068e02a41b781b307da1f8c6af84ef0e661e7c32781d702c20c5418b83e7240e05dc0b88ac5159a2b2456184af08562b041d38e80909b2b9455e80c912a520de5ea8cbd01e602fc4d44505a8522f321dfc3470fc605c405483152b0a2a9c14b884d052e0a4c55a85d715450d9637a86f7172d075e56e83be81d30d1c3f181b30e661e7c327863902c202a41b795331abe136c18a831707ce481c24e84ef07da05dc0d7817105a656140f5866106aa10ac3438683076e2b3c55481d7106e0d9428280e915620e9c557450596ce0e9c5b2436596b60e9c5ac40e9852a02fc11c8ad506ca2e5c3008505106a0f1c0744365852a02fc19b82390dee0e9c4018365175d20de5c48b8716c62ab45c58b570dee50a414a81a7106e02544718b850a122e44444c6df1ac9075e19b823903ae2a9c5528aaf15aa03245698297109b459455a41d7866e08e405f81d716a22d9456a8ad3054645945b541d7852a02fc19b823911122d6c5ac8ad3033a075c4264889852a02fc19b823915aa2b4c5cd8b970dea200c1b2c88906c92b4e37b8ad295ab06740d381a103ae2cfa567c239159e2c7c5508b2516322c5c58e86f70186069c14a8335074e2b4e13788cd08e92b3e5678ad515a6045c7328f8925223e52569cebb1d7a39047588ad31d712b5671c81131da23b1c7678e431d9a2b4e3a183c717d52b3e0f08acf1c7239347878ea11dda3c741e3802f08122b460e480ce959f3f3475a8e5b1f5242047df4ac7aada502255fc845024b048c71c8124919f2af44678bdc95533b7c71c912c92a72af44a98aec93531c948fd49538e4a21a607991fa8a0b0cd411c86f5034e221442888f3111615bc34d82bc83670d1c3f1958501520b4c17e8315062e06bc0b08505036621a2499c18d00b23182434c3470fc61e7c398941f2b0a02a416982fd062a0c5c0d781610a0a4bf234fc3352771052614a9040818f01cc06381488a0b041c0bb83470fc605c41aa8027003a0f9405884d50d3e507c3cf86a90e3a40242828965134a261c53f8a5b012603cc5ce8f928a0b136c1f284d5003a009c0588107108221a425688b7135e254c4cc8093052a410443b88df0a0922de25691bd01e6256c0498f9290d326844b1842181e61082420c95124b225ec4c88983052a3eb404a919d20811a7e1f283eb2531194e04b809312b518a688e9040884b25d44bd818d13110e4e36b818d27d106be0b081ae8367109490a41af81520c5c18a82fd05a60d1c3f19585035e06cc1c98cb3145a2f9c5bd8cdb046e0a54048904110de18a439987310ca632643008cd525fa5032329c7e30caa4bf4a0f4629aa661e7c64c864f19aa180637a8628872706cc1a387e302e202a418b831505fa0b4cac281770726180436286a90dbe1b74a99879f09a602d431c86530d3e2d7c65a8cad195612bc350c0931f811a7e054831505fa0b4c34f86a1108221bc43b88ed101a23840d38fad1921210614a825123c602445b946a18fc6162c8b2469f852a08dc37a8cc7192a478c0d386a08ca71b7c2698bd317c22c6c5f484af01223f02300c7e30a430ac438b439385621f8c1a387170d8a1aa436f879f0c9e32c45f28cc9052a35d20d9c0a905fa0d1c3f181712b0a06bc57d8315062e05dc0d98afd15522bd42578ae109a602d457880971f8106ce15894fc835f)) (q (ReplayFast.packedGroup 6 0x189c3118b8516662cc42d385a5149e477c4dd4b85870e0e041c18a8f150e279c2c091df0ca2272c4ff818b0432403a598c849165206a42c5838707062ccc2d38b31170a2e1e3278580970b07544e24b3184862b5c5c287b50f662df4598838707061bf42c2876304eb09d48b34b85870e0e0c54991df139d2df61c38383147a477c4dc4b338c46090c56b838707062a0c37e85810b0a193c3b1827505022a2c1ba87b514752ca64b488490352162c1c3838316522ccc341858096df16a42d88a8696672b5c5478a910b621efc5278b31884e29e2594c969109206a42c58ad716522a3c5908a910f7e05dc53c4b29870e0e0c594858096570e1c1c18a8323be270a594c3870706477c32789cb139a1ea44e749698b160e1c1c189690b0a09d49024b03939a1ebc4e749698b16468437c8849048606a41c08a1312d2189c8c986db0ec6278c4e2884b03122dbc51e49698b1606a456b8a9112d22a4c3d79165147925a60d48a911092162c1f983e512d228f40a580a90c6925a68d08a130da62b5c1c2838305221f1c1758a7922b24be44b48a5f23c621dc406836514da2c06274847a9093162c1f983e52b260e0456b8b2b0cea36d42c58b3103520e1c1c18849160e2c2c3b18b2915fa477c5d18b8514752bf6547859f150521262c5838115ae2cac33a866920ae212459881a9070e0e0c5808275055a161457e8a8e90930fcc1c383eb07062122580c3811b6a2b5c1f8801d004e0dd43b18b011dce2c5cac282fd062a2c0c0ba851b021202c44a94b2b95ae162c59881a9070e0e0c54691df0b0a09f413a828116562e8c5c28a3f06ea1d8c592c177162d06a65928b8b17122e1c56b858b164a2e2c5c48aff0aca0fcc1f581a90cea16545ab8a4124fe196a0d4c58b164a2e2c5c48aff0aca2a1454a8a3f055a2df456b83f307020fac54b87a92442074c54c828103522e32598c3f307d651545994aff95fe2cc454a4b898b162cac5c482b1147e165c4dc4b8b964a162c1f983e52b262e2a5c7c58d0b26271a5c5cb25170a2e1e2c7858d15292e161aa8ad7170a2e1a5c4c2b316552e1e2c58b0716fa2a1a5c2c3550b162b5c38087cb160e2a145bec62b226d2dee37d8b778e52495a5baca410b1e28ea5b9c2911aa52dc6544859114a92dae1f983e50ec6080431a4b258b1607545924b3b967652f45264b3b8b222cea5b2ca470b222972592cb250b162d943138b6b0b26166c54392f90b2629742ce8a4d15120fc41f283810d06109c5ab8a77099e070c255902896d7270c2c8842b13752d9659282430b160e04ad38b6516d6270c2c789cb0df246848e78763136a0ac40c789b916df0b9c80d4b6b8b160e042c9859b150e46848e78a110562062451d8223201d2d964f0859313652c96592858b167e188c5b28ad696cf02547cd4b65885610b45b189cd13961efc4e04b638b3616745294b5b8956261a5acd1c502d60ca2592c68316492d167618ef51dce07b476b4b258be2188c312856515ae0e041c18b2516ae2d140f790250ace40ba353c6a713e12d5e1c0838320ae159c8254b25964a27a44f389d90f7e109c4ef4b5196a2279a5a9cb2313992d4654d82ef14812d161c083831e02159c7854b3f870e0e0457d4b3b8b1e294a599c383070e16041c08dd71bca37b42b3866915192cc62cd89c696570fcc1f291cf0e2a1b743164b2987e60f941c383eb25461ca48dd4b2196422a42592c9e70b32278a591c9b90f82272a590ca8f0f8228f258fca3314a61f0452a4b1d96162a6454a87b5147d2c6e56b91a715b61ca45854b19938e063450a4b0f87e60f941c28631161e1ca48ee4b07960e2a5c54a87c1147d2c5e58b8a7d14fe1ef453d4b17962e2a5c3e48a9a962f1f0c3df8a94962b2c2c54c87b515292c4650787bb14352c3e4f589e50f62279a585cb0b0f721f2c54e4b0d961a1ee43e28a9e961b2a643d78a96961729143d88a40961301644b74b07960e290c3de8a40960f1f2c3e28a9a960b1f2c53e4b0396061ef43e2898f02de2902581c991153605bc3e58a4296030fcc1f287631a8d26064c3842913012ad61f88ab481d700b40754aff8b2a165c4e54afd8b5a271257dc6dd0abd2be60d58588861b0c340f34af7940e0b8450e4af5a72628d2579ca85138616b454342e385c60b5c16d89e885c7275c1718a4285bb2bcc4eb82dd140d2bce16b82d513a52ade1f98ab695e32bc44ea82f3145d2bc616e82e113d12bbe95f925695db08944eb4ae9801e064a573c6ed08c92b960e48e3a95c3290c50c82d5145d2b7e96c81f7222648f256bc38121563a441c190c91e3641ac99e903c95ab1b2c3814acf878249f2566c6e30ab1232e01c806f16962604a2c842b11962632565c03903e64bec0364ac992fe28741728a42958b10045c74ac3838a0f248ab4ac196de0b541758b7c8583046c1604abd89220e0422b845125092aee35694ca957317e416382012312079a55bc02903cd2ad601381050612042a558c2c7040250e2557c12902aa4982556c5f3082a3e62553c4cf015a1352552c47d261e11fa551c4451543011498949a983923d3a4a9d17b23c23eda471c581082a23569d0919b0cb1233e2b39306909b235425c484b8fd63592424c2810b0a471a3acc0b726d62b6a161c31f1091000633381f71c52083c000914a842b08542ff81e903c6) (q (ReplayFast.packedGroup 6 0xe9c5808a3686b328cc1ac85cf160d05be0b784748adf0d6458385cf14a10d662e585c9163d06e65848a5482df16ec0518229044605bc0d4860515ae06e4586856f0efe17542de85c906b22c5658a8a9f0f7629fa58ac7c70f5e2a021acc16306b20a641c08b15153e295454889af02e61bcc0d1896f00b202fc6919364962b0d6414c83810f5e295c5498a8b136205cc37a81a30d9e148c4b8854100b202fc45c8d23100506e62dd80a3045205bc1aa8ad707e60fc41f2838707020e1401381b90c5a2c1c54b85510b9e1f1c8c78a5114f628ac0b6816302e6263408289ab12d603cc02c8e628cff4d2c50c41b982de16ec051867f162a1724ad38ad706ba0e0410081b8962b2b5c1ae821d06aa0e1c1c186a721fa54cc7e98b210e3a1cd426d81a312aa2c545c287c1172e13a451689ad14e205b40648869131d2c5654d8a2f14fe05b40b18173132226bc8e6896e92ab1f1c3e68a9a8b772b5c051821d02de0d544aa85bb0d4e2c1c1a886550f461454575cb8515361f3453f45bb95ae06a4051822302de468457d85bb0f8e2baa57dc3f307ca0e1c1c08afb0c592bae8d0915915d610b45074aeba3424be40d48381003a009c05b8fb9085a296c04a896492ab06a456b8381014608a4111816f003a009c586856f0efe46842dd87af14364be48ac80b714ce476c4b845bb93d228643129577151115be3da8b9f13d505be0b7856e84c70e0413187631b6e349c0e08da482df05bc1c08dde8adf0e0483a8ad706ba11d61c0904c84c736d469281c11b4506e68218e750382406a0b7d4e30ec505a63e787bb138e505c4e740a388ea028c36d86f903720fcc1f28387070200741c283eb004e449c9a5920304e20acc4aa8763254626d42dd845f136e26f405b82d5012a3eba051c1b908ea028c59481a90c0a2b5c1f983e5070e0e041c2838304c605bca0b90fd06a218c42ef93fd03ba0cd426d8169053a1f343e58a7b220613a44d58a6f0192231c4b48a6082d30e041c28a87152a2a3c5168a170f9e148c14882d50dae29f42a088eb101e454c045816914c61b94263846682d30254643896d02d2263a0b7cad7165206e4131816f16161a341f983e50c622e7c54a4263837211d40b78ad70c462c5423a862b165215441f9838700520e148c781e6837311d4051816f165206a456b83f307ca0e144dc8263037215bc37d94170e5218c4a1e91dc8adf2904302838707020e141c18b0b147e188c2ec85c1147628cc51e86c90a46150445c891d01b6257c2d08a3704db0e9c84c40db8546036a131c16f137211d456b8627147e098c5c68b0a84c705bc23a89b9066a281c3158a3b0dae189c51f80a30352181456b8387070643f41a88a3d23024ff429186390a822394476856f04c609b45758a41171b0acc8934aeb89b60e041c287c9147213a451b88c7146a25a63728d208eff2a743d78a9a88eb11d45948ad702de2e343468b0688eb028c0b78b290352181456b8387070626e44e68b5316061f143e390fd138e27044e2867f0baa172407e8fd31376270c4ca84db09d21b3c29189bf0a820e9c06488e5230611d2051c16f1652028c4dc8ad707e600a4a5381e303d225a43bf86270b76271c3e589ca8eff2b5c4e68b030f8a44044e3867f059916ee37c83f307ca0e1c1f5872f25461dfa051cb2907e60e1c01483eb294e07a44b480a30df2175c2e88b8d267e1cbc3bf40a392d20fcc01481e903c605bc59481a915ae0e1c1c28aeb14822e6c8809199231e0b3426d867f0b7628fc15386e50f92281c51a8a39052e440c274899d014628da5cdca41161629146cd8a3e95d72ca40b78b9b07e600a40f18ad715d62c2c5cf8a9d152a1ebc3138a9a973f1f043da8a9f0c4e2a62575c96907e600a40f481a915ae0e1c1c291012332463c16684db0cfe16ec15386e5173e285454a8a610f9a29ec69e910309d2246c4d58a6f23062baa5cfc3f107021f2c3e78221142e29f4821900f2206092447a8fa4973725a41f9802903d22b5c1f589f11736280c88082cd0cfe27f432d87cb0b8a27fa5cdc7b90f6a27f42eb89fe972f2b5c5c287c10f5e03f454e4b9195ae290c52087a90f7e291407e8a38971b0fcc1f285d70ba218b25c5c66d1a0905be1f9802902de0ab44248b2902de2e2c1008b8c8b770fcc1f283eb0cfe196c2dd862c971b0fcc1f286330b9a569a5c5c16f055a0fcc014955f06ea0c0449ac31703cd06e61f983e50bae1744318416f870205bc0dc89350486189c31189b3138624ec4da818f1b4a1d8c5984935926a273c0b78ad7138e1ec47ed89ca926b06e40b786fb068e0dd43b18317287906e60b78b2915ae09cc15889cb0372271c3d887c9139e270428a93fc837319fc34f89cf0f662e2a0b7cb2903522b5c4e68b8d0cfe24d44e587a90f7e273c4e083470f3e1e8c07e871d0e6a136c2748995136e26fc064816f054a26d417081b91a7905be1a3837502de0b4c4348974926b2ca456b8b8d139a06a430283f307ca16f42e482b1138a18d44e185230d9e1504473893516620ac4169831505fa25d44db87250eae12c4a7e89bc971b27344e387c3171705dc4e04b898f7e28e25c2c7c10f8e29f2599c96d0f82257a598c3f300522126a16884906e92ca60d48381214925a61f980290402078a424c34103d106a61c383830b1606a442489691652) (ReplayFast.packedGroup 6 0x25f44bd82d51af205cc4a84b6b82de25fc45b80a315ae0e1c1c286f916d6261c3e787bb131a264c5c3c2430eca11325b5c16f12fe22dc9cf8951098e260c013801d01660e049a5952f12f522de56b83f107ca0e0400e8385004e264426b87c1131e35449a586df0fa302c4232416f82ee05ba290ca9515321ea454b416f82d605ba1a1c9ab12d62a545308a15017e0a5c189c0950fa105be0b78313003a009c0b880b126ce0a9412d43178f662a520b7c31301460fc41f28381070a05bc3c084d104c71b94232416f95ae05bc58b831304ba05840b88263004e0fc40b081050a422b5a189c16f06aa028c56b83f107ca009c169831306860c3c18a82fd062e042423a816102e205dc58b84d5166221045b58a2f14fe26bc45b8a6496d70e048c68b9d0ce642ba598c3f10dbe4022290c3f107ca0e0426a854113221f0c4c3434387e600a4a9a8521003a009c1a18b0f82e202c21a1c3f3005206a41a149599b061d921a1c5210626028c56b895913d21f0c1a1495986520e044ac86730c1e3b9c7d28991058e38e24acc38120aa3c240f7902c8a430fcc0148252862705bc1f98029062605ac1298171003a009c05883f3005206a41f880270a4205840824521931a0fc41f283810a8205dc26a447595ae007401380b1017205d46a88b1686df182c4f04275885a0b320b7c27502de0ac4598866106272b5c013831507e20bf40848317061e52441c0801d004e05c40bb85210162150213ac0a308ea05bc2ea85d707020dbc4d989d902e2255c02c8e7a82df028c1218b0f04ea05bc1b7817706250dbe1c0895886270dac1b780a315ae0e1c1c0801d070a009c4f389df12ee1ecc3df89eb13d21bec9fe872906261d949c1877b0a821b9405c4275961e028c56b838104ea2dac351865512b2279c4f581770f66277a5b5cb0f16cf0fcc9974b0f8146080c1f88027061e0c5417e831702122c3a592c65503d12c3e1b5847515ae0fc41c0801d070a009c3439491161e0b34579879f0a821aa4a7b4b0f87e2524456b8381003a009c28a81750f4602c42a08991131e1ea44c94af39322263c3df898693a313b48cc4959aa5a548a4a9c38707062e1a23ac47512a6028c101495388ea028c1f883870702009c1c1895313a2429c215827502d605842c2810515e63a6c4ac8ee695e70e044d989d912ee278c2ce8f0693a311d4051838120b2279474d8ee720aa25660ff904292a711d41f980292a4e078a49dc9cd14aa2a24abc8a1891732a143088a9690cb2e8c5794849870215722a2c42d131911d60518ad707e20f941c0801d004e05ac0b0817102ee41640828475061e0c5c05884d50a8214861f8898d130e26440d987ad132511d6051838120b22b5c2908475131a261c34983f30052078c0f386550602264c3d6899088eb009c1f88105070211d42a0c9531d5d148600e83f30052009c12980b088eb0f941f883f3005213540d4c30103cd05be1f980292a6d028e0d4838102de11d405195611cf910861f980290402079a166c2cd08422a043d48a7e88431ecc3df8a9e859b2a6c54e87ad14f9094e17d81e6843326944c38a25084225920b7c68d02de0fcc1f282190c5a1544290821904a5098e54b8a1512d626344d580bf09dd094e0b78b2515ad086656b838104a6098c10c827904e21d8c5a28b0e843305bc49d847501460e042a089e5142a08640c489fd1b463694166454195ae08944f387c9068705dc4ef426384a6028c0b7847505620d0c112821f13a2098ca16434382de0ac437c893b08ea028c1c089e5142a08640c489fd1b460b363b1942c84a705bc1f98029062e094c158884884a705bc18b8275014606dc31591ed0352181456b83f307ca0e1c1f583830bbe0b342c493cd068650b4ac28271051e0abc951895904a62a2c54287b1150d094e1c08385031a1b5c2a288eb1172203c48e8253011615044328b1b8dca119a4acca15142e1ec450d486594c629843d88a668a830254384896c859b028c0db862b23da05bc18b847507e60f941c38381003a0fac0138383068e1ca487e958506ea09c415792a3260a02dc2a0821f150a28544b582cd14c1150600e8027016e0e044fc89ed12b227d4166c18d16cd05be1668201059a11d40b780a303522b5c1c089d7044a28fc12185411bca1d8cad38a43167e16ee52087bf085a28e22a0c9d7044a28fc12183f3070200a40f3854114762dac0c58da4859b0b341c0816f168a275a2a0c387070a172431185511482290c8c78864859b05bc56b83f300522e7c58d8adb160e2e6c2a081e922021a0c166454182de2b5c5218a410f7e28e436380a305421bc42dd8a3b17362c1c0d4860503ba19441a88655143a28f43d18b910472068c29184e9133a150451b833711ce032443e4651870e0e0c32890fa96372e7c0b78627163628fa5cfc1eb08ea05bc05181a90c0a0fcc1c3838107d60e0c5038293173e18ac3138a3b147e063436b8545043e368c8128da51dae23ac99f880f2052094c9988f44973f05bc503816f014606a41f983e50b7628ec316818d0d1a40da2ddc16f01462b5c1c383810706189458386dd0abe4d5c1ac895f0b76016473c4b1b95ae0fcc1c383eb047e2b6c5838b0b0c562c6c37d933e965303cc7f34b09a99a06240c58a108b77290c56b838507062c1c51f91a30f861eac51e8a39148a)))) (q (q (ReplayFast.packedGroup 6 0x463c4b78a2f05aa478a2ddcad707e20f9453f84cf0f9e1b7c8fe8a96884b10942c389cc884b03dc14880f501462b5c1c0818d205a109481b85d50b862a5c54882290cca4612212cad707e20f942c5866f25f22a5c21384ce834b074c07b80f50672028c56b83810f8e10940d290a70e8a10b45078381031a04dc80d41a58d9e1f1c3e284a5161a285453d8b01031a13245378b7314c210c40d28876884b074c36780f715ae1f1c3e280f5094a0ce41c08383084a2c3450a8a7b138e2c042648a6f14c210c422488c5101e50644b59159176e4262212c1d30d9e03dc56b87c701ea129419c80a30702429c39e9023136a2704581823709922c044de89bf0dee10c422488bf118a2044407853316e5074e07b80f50672028c56b842503a515161c08b0716a6112c54487c1150d112e2e6855c884b0e1c1c084cb061a51841acca770f9a2a1a186c387070a1be45cd8a770f9e1eec5428b871515074e07b8ad703a62a243e287c716e22a120e9c0f502de028c56b83f107ca0e1c1c0856117361ba4583842d099d06463e0895481ef03d40b780a315ae0fc41f28387070203dc2b0855d17361b8c37586e90b160d645208a43160e281c26787a90b9a16d469e8a45147a248c21288b5079503de07a84a5067205bc56b838707020e141c18a3b01ee090c1868a430996133451c8a350daa06444dc85c1239228f45208b750f66291437d87650a8a281c69e891d18762304225824920e906460b78a3b061a290c051838101ee429c12180f506720e1c1c28191063e074c3b28b091b4906460b7833901ea0c3452184cd146a1b542658a39094a1514503818d0b7629042d381908b770e040b7830d14860ce407a84cb14721514503818d2036028c36d877d0e5e287410182dc8a8b05bc0518ad70dce2b6c3be8a410e521ecc522430d81ee05bc56b830d0b750c761a886552b0d0c360b780a3070203dc8538ad70e8a03d419c830d204626e2186c1370702406c56d818d140d03de07a833902de028c56b8381070628fc1868a43160e182c84f902d01ee26e40c6818b140e2e944eb40f782de2b5c07b9160861b0fcc1c38029070a132c51c87b70f92291452086db089a463c2a241d3863a0c64521861113ad064661d8d3c81eb0ce40e983f302de03d41868a4281eb05bc0518ad7070203d42ae8a3b0d2e1d0c85340f587022b5c0518bb9174633bc0b780f5173628ec07b89b9031a062c5c240f78bae17142ed8a3f147a28cc3e187ab074e28e45228b01146d03d61c08ad701462ee45d18cef0e7605bc4a7838706ee0e0c5208b070f52429c5228743164617042ec85cd147a28cc51d83a7074a0ea43088607146e275c279831906122ad44ce8a07143a3fc40c8818701ea03dc9714b2382de2b5c52087bf14721ea452280a307021cec58390a716462ed451d83590b6a109451e4bb58c2206345c2c9d70632281a212c3c102de028c1c08385070615941d385e3146e56048eb4323863254ea0e9c33907022b5c051832319de109418c830903a62b5c0b68b8483a70e0456b80a317722e8c3e387c50e760e1c1c18b9b03a62c3453d8a85142a2c04537818d138e161c5db8a5123be2ed25dcd02d0e8640a25dbc5870b8a29445dac3a715192e8e1c08383213e1d0c84d4b01870a0e0c58041d381462e6c56b87af0f8e1cec1c083850706429c3a1909b2052074c5b886970b7a1754506818d160627044e289bb074e2c044df4a0d870a0e0c5078a1b142628241d38b0114192dc62168a7683a70fcc15985d703a650dca5c442595ae1f1405183f300522e8c5b882b3084a175ca1b81e2884b2e6c4f28a850c2210925b8c0a317362b5c1c090a70e8640a45da8b710c222c244e14bb5870240a40518b9b13664d2c5844ba395ae1f0439d816f07e600a45838ba30efd0c8e1f9832306720c360518781063e00a41864323864625525d1cba303c52ebe1c383810312062c50c8a89175b1bac2b04ba387e600a4a99873503cd255656b895514fe05bc5b5c42d160d0c8e19c8b6b06462e8c5d2c31915b52e8e50c8ba305661c5c3acc381003a009c36f8a6504da25bc3ac952e84db0acc1c08385070648142d085870b8a29cc52a826d15212e8e50c80a317362a241c089cd031a409a5cfc6df08bd2e6e1c3838117350c8e19c80a3070e0e045b8832317371b742b04b7187e600a4a9d8ada86472dac54489e902de028c56b83f3070200a450c86d705ce43e40c78875205a406c473860d06462a5c0f182c90ca231e454885230a8e2dc42c9858716052dae19c80a307e600a43c086db0ef61cbc2a2c31f03cd10961c090a6867305bc0518ad712fe2dac2a2898f06721f1c3dd899113261b6c394877a86730ce44bd85452696263a19cc9870a8a263c5b5816f12fe028c1c0801d070a009c1238291084a25440588b9b13221e0436d82d308ce1deca1089830e5e264c36c91e312fa0ce44374b9b848e15144c78b6b02de25fc0518ad7070e0e041c2873b0f5e33bc4c98325214e463c3a186df1f6e02544c144258a8a263c5b5816f12fe028c56b838122b24e7c9ab89910dba1f144c690a70bae1d0c21290288a8b05bc4bf8ad70f9a1f2c2a2898696d705bc4bf8ad707e20e1c1c28027116e2dac4c787cd0f6a1f2c4c38993131a131c37d91030e52090c4c1810512e61d9492b91010dce) (ReplayFast.packedGroup 6 0x199483a838707020e143b2828b0dfa3794545858f152519963328b1b04c5199601380f5021a0fc40de81090702096c2a045c595ae1a7c0b78449161603d40de8a2d152a0b6412183070a221d642d4c381070a54c42d4451181ea04341c38381003a0e14013880f098e1d9450b80b914c6025c6c2430781ea04340518381003a009c3c0880f098e285c05c8a63012e3eba0dec0f5021a05bc0518ad707020074013830716161124288869f0e5e1df40de80b904c6298c50b8a95012e0ba433288c51f5d144656b816f060e112458580f5021a028c1c0801d004e290451f8a450f52290c397877d037a281c05c8a350a22025c3c091cb061628ec2e289d68893112494e430782de2b5c1c38385231e466418386bb15d629045c48a428d7703d408680a307e20f941c0801d004e1df437280b909a21e049c18540860f0e141c3918f0e6a03d408680a307020074013877f220222fc18381bd0eee1aea45fc16f16d62b5a154c16f15ae0aa458389711482290c3d48a45117e03d4086816f12e22b5c1548a4314821efc51c87a9148a1dfc0518381160e429c3a1873d0e8a0fcc0148ae7133a2c945c84ae7943a03cc15f8abf111925c656b816f055219ba45fc34d0e6a1a1c3cf4257870e0e148808257231d1dfe1f8802702122744082469f8efe1f043da8a9e8d2f2b9c26b42a98b1603d408680a315ae0fc41c080270d3e1b3411f86e70efa04245bd825b05521ed42248541117e131c4b88a6701263ed2154c16f15ae08fc3738b7b148a1ecc51c802701ea04341f880a30efa04241c0851b0a81096e051877d01ea05bc56b825b0eb21e0212dc23f0dce2dec013810d07e600a400e825b148a1ecc51c84c701661a5c96f425b847e1b9c5bd8027021a007422484c701660aa412d46cd81ea04340b78ad7003a009c36680b90dca2c6c2638b230f9a1f2c2248a7b0df61ca4121925696470e0451c87b31bb6377c5bb8a44963703d4086801d004e02e4588c6e507020e1422f46cd81ea05bc0518381070a098c50382970d9a14443c082d31a7a24744388c87163628d2288cad7014605bc07a8ab50a2229143d98a39098e28d404b83811f692ad61c082431bce28fc3398dba8a231ca437d810d07e20f941c38381070a009c3b292570dca28d4268809722063ebc08282df22022872131cad707020e143da87cb04c6144455a4b0581ea04341f88027121e04249c19198956b03d41c0854101461e0407a810d07e2009ca15490f87021502288c0f5021a0fc41f2838109a2243c55a8faf05d20b6450d8a050a22466255ac10d07e20e0401388eb22060414880895512b2281404b8a2092b30b6459449559332025c4d0490f87e20f9408684d1070e0e041c280270eee231447586fb2206463c3b28105048636444d580f3145523ae5338097143523161c38381070a36144ac469f81ea04340b78ad7070e0e0400e8385004e290419c869f098e298c4078a1701720ba404b8d851b062302407cad701ea05bc5208339098e298c051838707020e1411f877d145a0b6440788bf12da024c6c288c18eca3eba45fc6e7116b0aa412f480f821a0074013880f01651df6373872f060e1df2407c2a90dce096e12d875987e600a434b469f87020e14a9880a315ae03d40b78a41067204341f88381003a009c34f8a951616508488186e7020a1aee05c85408d3f028c3c08ad701ea05bc520833907e600a4332872f0b521a5e18d81e68b53298c086801d004e285c05c80970b51199653180a30f022b5c07a816f14820ce40868381003a009c3bd91cb0dce2a1c50b80b9012e16a418589e70b8b063c7cd45a9870204341f88027021228b47c680f302c626b219cc10d07e20f941c0801d004e112453e86fb0e5216a412192570dca1b9c26880b914c6285c2568323812e3eda0e9c38707024f9a0d2c38707021b742e4855881ef17143e787b9150103d607a8339034a03dc56d81391a9103de0d280f701ea0ce40518ad70646074c26586e7236a1122191c3f300520c8a0e9cad702de2c1c33280f6834b03dc0b78ad7034a074c337cb070ccb10b457541d3834a03dc07a833915ae132c0e985bb8b522c1453d45a98f9e1f3454a41d395ae03dc0d2833901ea132c22486fb099a074c0518387070a090c3b285a90f9a285c2dd818f0406279a2ddc44907ca0e0480d82d5145a4f9488045a984862b5c22486fb0e52495c3629417141e29f44fb85a9138206342d3821d121d16a60518381214e2b5c1c383830b8229e42c785a90d0e52041ae90528b53505c1f980290d3e0d340f4444988922a043da8a7c88931f343dd8a9c834b03dc07a833901462b5c0d284cb0db611242d4844d0b7647f44e087bb139d16ee19c80f5099603dc56b8b8d0b75171654c87bb14f516ee4e387cf138116a637c80f5070e0e143b2854784e2449a224c1a50db60ce407a84cb03a614bc07b80a315ae0e0421286bb1b461df418f8b08884b1b6c37c838707020e143b29257089a1cbc588818d20360b5451287bb146106960e9852f01ee2b5c0d28a1905221b5c2128a550892273449d818d0b5216ec2de8a910346148c2a388eb101e218c127835d039516ee1c089cd031a2a5c114900e88931b5c07b829101ea129419c8ad7070e0e142dd84c914ca408c5868b0114e610c422488c5101e43e44f4875926ae)) (q (ReplayFast.packedGroup 6 0x503ca998a1714e21a9c11b829120820cbc0d3886f10f603244d6816986a64b2207ac10d15ae1f041aa80a307e20f941c180f505522c1c575816909ae298c19c84b11f7e3f341e185c482d32b5c3e0816902de0c3450b416f95ae2bac34f8355160e0bc43e0838707020e141c182370522410443783a11666034453884650dee1aa43749533150e1a9c197816f16a61704590826d034e21ea1d0cad70f822bac34f8381070a1194a078a71018613ba19cc10d15ae1f041f883e509ae298c2588f9f15ae0d5458387c106721a347e7433995ae1a7c1aa8b0701460e04302853f1f522a1c2a2821d2b0254cc35342a981ea043456b87c5055205a49a583a1084a0ce42e785d50bb62a145308a15138e06342588f9e8673162c9a5810d055205a41788ad70f8a028c19c85bd0bae172475a87430e8212c45058a5f137a297414890410a460634a20887486730e0c5308a5109620ce47df466581462b5c12d8a5b0b92194e1c58a768b53028c2f885d70a232a141c58a60884b0e8407a934b021a0aa40b480a30706109421485111d720f0c7584425a6960434154816905e22b5c3e38355173a3ecc7e685a906490e8607a934b021a0aa40b482f115ae1f1c3e2835501460e0c1d084251f7e3ecc7e683250786144421485a981462b5c1c38385162a463c36e8a770a763e7a288c2f115ae1f1c5258a09148e295c8ac829120822c044b08877149220341b24425821a028c1c18b9d0962045c5308a67084e1dfc5238f8f07863e521d0c0f5021a0aa40b48ad70f8a0e0c1d08b9d0962045c5308a670b7a17543bf8b0114be291c7c783a714b10e8608682a901460e0c7df8f9f1cb64cf47d44339878a396a07ac0f526962b5c3e0835501462c1c575830d0646298c0498b33116a1bac543838b0b890c8e1c083850dda119a186c10d07e20f941c083850d2d03d6178810d15ae1f041aa80a307e20f941c38381070a0e0c07a84a509aa135c1548b070d3e285c11b82910da6024459980d114e2119437b86a90dd254cc54386a7065e05bc5a985c11642069c136887b110a21bc49688f316e614fc29d875711c21c9431c93ab145909b6064826382be26b20b7c32f0522063410e8b7310e222541af40f5821a2b5c3e387c5070603d4131816902de0644183877f1602109c9ab915904da1b7481185bd0962044c52c8a5d1416291c4de8a5f031a0e9c7ea4307941e025c52d426d8322028c1c1842722b216f41368097141a42fa136c38323ce291a131c7c10702285c04b81bd88c2298a0c8c653141602444b1416f94c2025c50a41698702118207ac38104d9028e56b8381014603d4086819104c606f418381690552429c0b78a9f0e863edc136c46111d505be0c88ad702d20c341c080f5021a0c1c15481bd02de1ebc50c82e904da25bc0488faf064a0b1c487426d8146064456b826302d20c3458681a5151206f450c830701ea0e046a88a6504da025c581818d1f350c3607a810d032205a418382a9037a05bc0518ad70702290c50390a70e863edc048809712be354451a42df962a291452187ad147105a618381bd04c6064437c80f5021a05bc0518ad707e60fc41f2838100521b6c191833909a20e846a88d450a22495c3978541239207a416f830d084a05a216fca45143a281c4af8a3705be0244484454181ee29143db8a3e8a23090c07b8ab487430c8c18381bd04c6064437c80f5021a05bc56b83f107ca0e1c1c0838509a228e45078d5101ee0ba44b282430122230219cc32303221b6c18381bd0df203d4086816f07e20f941c38381070a4e7c2638163295e09c492b87650e5e3ed4086802707e204141c083a112aa2564502809112b90c8e0c886db060e03d408680a307e60f941c083eb0f021dec2a58540860f06f40c880f5021a0074013828a84c706f40c880f5021a00740138263051702e46a880b084c705bc1458263140e290c0c880f5021a028c56b838707020e141548cef064a463c36f8a3509620c8a145c19101ea043405183f107ca1b6c3948b7b0ef609c4a574263832203d408680a307e20f941c0801d004e06f41318d5109ae02e414580f5021a00740de80270322098c6a880b907ca0fc426b83811432299404b8fb7095a29fc3bf890e84c7098c07a810d032206f400e802701620aa4051838105170a2c85342a987e20f941c0838509ae1b7c232428b81ea0bc41c08b0520ed098e07a810d037a007401380b102de0f941c0896f143202441748faf064a46649c19207121d096e12d8a970f9e29fa12dc7c50f8e29ea0ded34b032305bc56b82a90cde0aa407a81bd032228b416c828b004e04341f8810915ae0e0419c8307220626b40798d9116f6144437385a883230aa4145819104b6098c11f86e716f50646154819115ad17162138b1e85530a2c01380f5021a0fc40de8109055205bc0518ad7070e0e041c18a41143a1bc411c85c5160e290c56490a712a61b1c39e87430f7e2c8451c8ae7133a2e441a984f309da18e432a8a370f421a9c35481a70ab228ec5ba852311c2427485888ef08da235a2e2c16f14820a2c15480a315ae2ad45bd86e30dce28ec36685a70b1e2df212dc28b01ea04341c0801d004e096c05c86e51bb62dea145cad702de1124585828b085a28fa145cad702de2c2c07a81bd05520e0434f85c50f6a28c454c82d90486) (q (ReplayFast.packedGroup 6 0x2f656b80bd0f0e05d413a852082eb1ec43d58a9a817b028c56b82df017a05d4131829326960ce450c86d922ca54242c58a890716093c52a433995ae02f40ba826305261b443d582df01464594a84858b0a222944127c5870b86093a149ca650f562982127c78707d60fcc32c8ad7049e2a2454b8a19139a2a440c6863b2075093e37987ab0e3e285454289c7151a08dc149818d0a460ce476a8a6f0862204443788e5049e1d142a14339942a10f400e8027016e25ac04a8f9c82eb05d43d587ad14f505d654b87b714fd02f616f871b055202f454482df0562028c52a838b29fa299205ec2a905be2b5c3d680bd14ee4d2c0ba82a91422109c526826314ba00740138967016e02548b285d71386016472c430d874e29aa05ec2df0e362b5c3d682df056202f4186833929fa296a19cc2df269605d41318a0b12c6408c4de818d00b239a2186ca4b04c6291a05ecad70f5a0b7c15886f301460e141c1838b149645942c585bd0bae293c4dd81a32696282411b8293031a0c34524847f1daa120405e8961133e501419f911c861b2b5c3d680a30716292c367871f08620ce4186817512c10ce629186f311e61a94a748237047227cc5048a1f05f650b2186c83d06c90b7e3c380f501462b5c52182df0f56098c51f8a350552109c51d826f871628ca07ac0a315ae0d5407a87870f5e0b7c34f8b0d084e098c154826d94aa096e532838b151103d656b835501ea19ba0dcd18f145d057e2da895281eb03d454f8ad7070e0e141c1815f0be21b748d182a9139a463c548825b152e0a6411481a3145e1bd42cb8b0126ae08e41968a7312de030c43d885d039e10a40dc415f81ea028c56b8a8902be096c1318a65071610a452a4263870200741c280271aa21b7ca7e826305561f420afc0f5153e097c5488a8901460e1c1c2826d0bae17544e68a550716299436f918f02be28ba136c0f5153e097c54891a104da29542c38a19151232744e6426da3422a2405183c10716299436f91fd1275097e2de895282d3175497c415f9aa225bc14d80590cfe164c0d182d5072503f636f825e81eb2b5c1c383830f8e03d40af816901fa261c58a825b21fa54cc1548a790d521cd453b91fd144a270419c82db0532068c2c985d5149619946a8896500b20e4c507825f855602b412f40fd82d203d40af80a3061a09b413784270ca2109458083510caa54cc07e87a30d521c7439a84db26ae47f41af8257066211cc4de8a5f12c629641d08a2088e70e2c4e18a8312ce29ac51383a18532068c06183a704722b4a1afc9bb148e29344b08a49143e293c14c81a30da2030c37b843104720cb433b426f84da2b5c3e280a3070e0e0c5868a61150a144458090fd0da229445378a8d0b0e1bdc2188b8f0a46271c9a58a15046e06345b9886f10ea2044473873d0a8509b656b87c506aa0e1c1c283830be21b748d1935705522c3453089c712d62a34580918f0da20a6437a81a314de28ac21880c304720cb416d887b04de21bc46691e308e628541d3856f234105a607a815f15ae1f14051826d07420c342648169161a109c154842482d32b5c3e280a307e60fac1c18b0113a203f40b486a90e3a4d5c214835f23460aa432d435f8c720d7c52889bb148e29345248a1f0c9e1b4421882391df2293a1afc5110c9e13b41c589f913862a0c4b38a6b144e087437a859d06bd13b64fa89bd14be258c5b28a591442087437a835f80b2030c1af44c9814617c42c3842502d21aa48fe91f70b522942212ca5715160e2c53343a195ae1f1c1c18b1504b627dc2798a6920462b5c12d8b1513820ce414c81a1043a162c2de85c90baa29e453b8a4b0cca0e9c6a8857112ca23cc431904884db057c56b87c704da2c5412d89f7134a408c4e083a106730ce41548a768743087456b825b162a0e1c1c2858b0b7a175453c8a4b0dea19946a886df12ca463c05f8059144a0d7e11c9342867327048d08953141e327453c430d87020e1436f8263116e117a136c0f5085a09b2154c5c9167d09b60af8ad70f8a0e1c1c2898d161a27f44d5826316020cbc5308a6f0dee03241368a850be21b744e39357231e0a640d0821d12d628ac11c82db0d3220ea136cad70f8a028c1c58a510b0e271c9a58299034228540c68dd284c70e041c284c9173d095e4d3838b134105be1c38383149e17044dd415f95ae2bac1aa8b6a8247048c32786551642069c3534123833a2b5c1c383830b122c840d386a706a2085a07acad70f820d5400e8027021a0bc407a808b04da2c1c575869f0efe057c05893670166095c516832d024626b41a984ed281a05ba091c381070a03cc09184a508bd057e0868ad704da2bac34f877f06aa2c1c04582f10f820e0c0af89ad05520cc405580d1142e098c53882370522410451686f7019221bc4388735233221ec42388952a66136c0a7835f040e1a9a154c08b05e2043400e80270172298c12b84b1145a0cb4079812284db043400e802704da35449a580b884db043400e80272a7d05be590816f0dea2b5c575869f06aa2c1c04582f10f820e1c1c284a508b6463c5168239065a098c055896d0536048c07989ad172e450c32a8a710d4e030c0d388511116462a131c08b05e2043400e8027142e02c4148904110de221c9a0826282df1bd456b869f15d60d5458387c107020e1422f915f0dda) (ReplayFast.packedGroup 6 0x16ec51c8a410f9228fa07bc47901ee28e23e3ca3709ba29123e2c777139d1ede00e8027130602cc43c47af803a009c9584317862e1edc3d88a7c862f0c5c53d47ad8db62dea3d5c381070a25a2233c0a70dca119a266c6e516f5119e1c08385099a119a3d4c1b7070e0e0409186e30ac2188c50a818913c91dfe3d887c91501190e1c383830d4e160231fc6230ac1150631f8541153118fe31f864315191dde3bb84e113291df6144827d29dd166e82693eb20cd073e15081a30b36317c0e7477789b6137432989be8eb3136c26e865314d91d5e25388808e8b23b431d89028e830e041c286ed08bd1cf6532860b14c11c6e22f8a588cff19fc4c846f387e60f949e4862c8de318140f246df8612289a264c4c913991b7657f89c5151a16b454746d98cde2b82366c6b3031a28543058a188d772a2450882eb14751ace4e6860b138d1a9e1f9801d00460fac0138383274200ac32c46a18b9e2cfa34fc9d31c46279a34bc32d25aa0af233fc029003a008c013959d0c16263233cc38707022eb233bc387070a08fca6b466f89e62bda332c6f90df61fda2c7c665152a1994546858f1509199657e858d0b2a2a1a2e8c5d1167d171e1c3838315f116160d585c70b0903661f8838507d60e0c23d847f01b213ea329c38507060364241464f85461c1a31ec2a3053629022fec6d30d8e285a2f8c4ab219d171659d8b2b149e169454745bd8dd6157a2dac643284d16a652082bd1459167634880f4857b1c9419682db0579164e14e8367112e247c38286c70d922a222c3c385070649e22bfca8914762a1c9f88a1081eb03d41838a42817b0c1c05e8a9e86df15bc4f4836f13c915be45c860f0c1a2a222a2c4df14e9150631e8a928a4718ec4fd45218c0a1582279c2eb05b62812277c299065a0b6c1df44ed8b160c1c3d38387070643ec2db8639149a19e43c644d7865a0b6c1b044c9936a0bac4dc44b1950a165c541448187ea485a137c1ff04dd094e13f825285271f8c14944798a02150223ac5f915610cee0198aaa818f0cec06344738db2321a213c38524e50e8614c94e0852b0a548f1426b85e209aa0f0c7b903c106f624881bc82eb00d40ba40db8b4a036a1c9c4130bf90d9601c838e86bf1eb4ad142b5856a45f21a2c4152b150d061fd929a86731b6c4254329883215fa183c73b01c901e60168078842300b410842fd8812559217bc41929390b3601a9322851717ac624426f806a521a12fc03528d5094e13b8478849f0de49ee421987d24ec20f0c66119d106f61fd93de82eb07fca44416986f644fa0a4c6870d6504961c383832af9048e58489c3136a063c4d940fd8ca6296a072c0f515ae0fc41f280d30246049451c87c3147e05a407e84d52696039207ec0f50246034c56b812514721f0c51f82a91476028c0a491a101fa17541378a34829303d4069812315ae049451c87c3147e05a4503814901c905a61548a3b01460ad46a88a35071628cc2ea920481cb281c56b87c3147e0074013895f01ca28d405b84ab012a3f02072c2a914760e041c286df02d2119c8fe8a33011626e402c80e4829303d409180d315ae049451c87c3147e0aa451d86cf017a291412f8a3d07e20f9426781370256354436f81692202257c8fe8a33143a0a544dc859d05c224ca092c16d024603d40698263146a0fc41f2897f09ae12c40b9897f146a0074013895f01661a82091c17701a602f41f8838507d60e0c091828304f60d1c1a28341049e0dac5408a31136213ec3708483143629d417095668247034c1588375003a009c0918125062a5614145831501a62cc415480bd0e36028c0548424824b034c15495a7017a0fcc1f883e50052079c0ae82ff037a13544c98a8113d6286c54584af031e30f2091c0d305620dd41f983f107ca00a409281e705fe13541f9802904a60fcc1f2863315ae02f409180d3004e0ca423a919917362cc49c181490f8627944c68a85173a18440f0414994f6261c1838a77173a182c7e7412581a60ac41ba83152b0a11d459883f107ca135417e8ad7017a048c16980f502c205c438b86a91e0a136c0928a250e4a0862092c02707e204243e18841142a28ac53091bd1355048e54c87c31501034e56b81490f7e02f407a82cd148a28e406985152331034e56b81490f7e03d41668a3902c603d41668ad702921efc51c816d004e0fc408580f5133a2874392838112fe2b2415f80f3111622344398845024a12942588a3501a6257c0ba8a0708c20a5c045904081a70cdc11c80bd01ea291456b8b070246034a166cad702921efc1f8802705be04340bb82cd162e0d1c054816102e2277c4d2810512ca0bdc1498a2504721c9419b93410432222c26d80d3283e503432a8a79034e27da16fc17702d6261a157c5cd0c4a1572149c1bd220105761a082a505f60dd20a4c0bd01ea0fcc0148a41153a0d1c0a482a52b0a094c1ba4149942e03d4520814905ea0aba0a4c0f51482285c0ae829312da052404882af82d6263a149c0f502e229020dec3f300520a4a0aecad701ea290405e8a9d02ee2c5c1a383f3005221bc44381bd12da0abc0ae816706ea26b44c79341145a0a4e39a82fd04eb54cc0f141bd81be21dc40680f51482285c0bb83f107ca0e0400e802702c205ac4d684d501623eb40de424f87e60fc414283411f0d05d61c0838511ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c44b891f02de2a6c44c88df10be057c54781df044e272c0d1904912da059428584af131d089e1c185cd20be0f1473941df87060f0c1e48e6c82df2b5c3eb89070c521c2c544859902be2a4207fc24301fd03a6132824302de089c07380e901ff1f743d680f481d3089c0b7826501ce28cc5258a530f9a0a7456b87d714aa03a407f8629124e46940ef899f28160b4c17590f51411077e113816f04ca039c0ad80e8831712bc28540ff94a62954519829d14961f3452384ab03be246c492918311be291c52583850706141c26d847b1492448417640e994a628cc52587cd15ae1f5c52a86c7005200741c28023004e0e0c4b0864f124a237c0748a47095609ac283959b09b6056423d899f09be2922074ca331496294c3e68ad70fae29541c3838501d20bac16d8a09143e1bb48c740e99496294c51987cd15ae1f5c52a86c712c2193c49391a51246218414e8387070a3dfca6a8363133e27cc196921f143e4c7c8c781dd0dd2062a073ca331496295c3dd8ad7054e294c3fc829d01fe03a45258a5707060b5c52380d11492039c176c15b133d0b5e14e87bb03be249c8d2941081ff292c52b82a714a60a743dd83f1070a0fac1c182d7066a291c0ef891b23060bb43048a0905aa287c07f84fb133e11eca418a4885db0b4c1f883e50052007401180272b36134417482ed05b228244ec8a1f0dce189c41b433585a600a400e8023004e119c87a959b05d2282216bca53053a292c52b87bb01d3258416b86e514ae292c1c0838501b21194524808b09ba03a216bc96114a6295c5258a4720e6036448d8a492306137444e42a78f762b5c3f38a55054e0b4c1758adb14110a9e3dd8ad70fce29541538945234a24f445d871f220e291ca098299053626ec4b085d71d550a9e6c5835f09b613744cf8653149105be11383e507d605bc1538171085e258400e8027048602a45bd89d90dca1b8c3738a47016e29345048095031e3e72153c16f044e292c52b82650fda2b5c3d98fdb14a50a8e1f283eb085d05be52a830702de1f8c132c3eb044e0f94217416f94aa0c1c3d3822707e20fac52b816f1376036427a8a4904ca293c1518a5316c61b1c381891b127217940b0899e8547293c52b8a4b09ba0fcc1f587f114a2196431d90dc84cb295c52580d9149213741f883eb09ea295418383f307ca09943f88a510c8616dc526862d0c16436a132ca571496292426e8a550e3e0c1c3d38a530fea0a84328862913e6246c19e878e82df295452b8307044e292c0db82a314a21fc40b780d914a61b1c18387a714921374153893f123e2324314870315c6193c1328b3b141225845a48f230156291a153c71f060e1e9c2da85e50f1627cc4cf8639263d0a8e52b8a55060e089c1f983e507d619843fa81250ba2293c32c8a4d0c5a18ec2764227885a0efc2778a530b2e089c14e82a3146605c44b042279072294c5288a570f622b5c2ca83550fee1eac48d892711da221c8d2822705a60b5c1538a0885af0b5c50f872f05a6295c1f98029003a008c1f5802705d20b9cacd89d9099607741a5865d13e629342e394e9149d0b5e16a82d714120cd44ec422786661ec41b08221044e27cc4ec81dd0e4e287a2cbc42d14a20efc2778a530b2a22e43d387d90fca295451986c7053a1c1449391a500520074011802702da058cacd899f05e2502a2cac3870706162c2ca91df149d13be2778a570fbe0c1c4318a5489df0efc15984ef14aa14163f4912689df10b41f583f3077e04943c3865914a2293c31d83e50e761744526862d09db182c87343bf885a29444dd84ef14a619f452a83070f4e1fcc3ef8a3314ae08a438f8333077e190c52785970cf50efe2778a530cfa295418387f314661f7c52b83330e3e26ec2168a5104520a643d38505077e224c49c920f0f1a27cc31d84ed149d14162168a51137619f452a84ef14a60c1c3f98a330fbe295c38f83330e1a1c042828a088e030a6418387a707020e1436982eb077e1d3c44b84a510e6117c1288445148d19f62778a53085a29443f48ad710c6295c3dc883889df26ec2168a510e0213bc2f38a4d0cfa295445c8a510f4e1f648598a570c86246c3a28a4e8cfb29342168a510b5a0fcc1f2873b060e1ef46fc860b0c5a248c48588bf0fca28cc114867c917f294452b86430d4e293c31d90ee89df13bc2168a5111732b5c3e5883889df13bc41cc1771465179619f84e51f55089630782250cf913be3d389bb054210b452885ad070e0e141148dbb09de295437187d914ae0ccc3d58927234a0d842f294ef0d861d7441c86791411179652883f307d61bf4a2a85e51c6a18ec527483985a61b8c16a82e7143e276431588368f571c1436587ab148d13be1aa87a705421c045288387005200741c28023004e1cec6fc86650fee24744938871234a13bc50f8735231e19dc3748a09148e0bac82381d708e60cc44ec959b133e0c24168418b94a626ec52685a713b2062c41c903713e619442f148b7860e1e9c36395a5127d22d6312867891170e041c286e91a7d16ee37185ba9103298c43bca5307162a1a43ac6230b961562437c6e30dce2842431c6db10972dec422c2711d8116161c383830b0920f613c8fe4907708fc37386c2901f0b9c4ea480d8e521b6c98e47d189ba29ba3e7c1dd145518fe3068a108b770e1c1c0863e88f3) (ReplayFast.packedGroup 6 0x22f4068880b011a25721acc927234a246c47686950ae10d2e0c3853f007e0fcc1f28387070618d409185c113c60d2c34890cc8697252c1bb8383074e0e941d489dd07c22014068808d12ad0cd61c1830921221a2c77e90891ec253542fb4323917621c40868ad714ee283c87c8b7313be14fc3a887250e46289422783092a3d0c6645d88710bfa090c0ef8ad70fae19843a9875522b61c84173857f16e61844502869f060b0774a6a89ec85cf4ef48b4938e8157073c05285fd01d2090c05681df15ae1f5c1c3838501560e2c17386ef01fa21dc65c918f095605bc76e82d685db283c50b829d02dd0b9e0748243015a077c0e780a50156057c1738ad70fae0f941f884cf15ae0bb434883e507e2133c86842ed81d20e0ca5042e78956111453e8a0f14f216645e440ab8bfa03a412181df15ae1f5c37d838114c6282c14e8707123a21c445d8b7301561a3c171c6910ab90a56910868b2b0102ae2fe8387070a1bbc52e86c30a7e1c743a840a5839e03a412180ad03be0294055829501fa0b9c531829d0d8e1c1c48d8927110e469415e82d70e6a0b8a173c0e910ee1b2c14e87071236247449388871176469415e910705ae1c74171c30505a2502c12b42d794420e2c513429587020e14135c6ed05ad02ae05281cf01d2090c05681df15ae1f5c1f883e509aa09ac53e898f044e28b443b8a87095e0cb453186cf22b602ac49b896d234a18f41b1426b87e20f940748243015a077c56b87d709aa02940e7829d0d8e09943828925124e237c8d2829504d61bb4171826084d7090c37d8387070a463c361871d04d50b8e00e802701662e740c58fc112ca024c52d4295853a0fc41f284d501d202aca05815b04ad09864c1838b131102960e780e9048602b40ef8ad70fae1bec1f883e502be19dc38e87930e6a029426a826b04c102ae055832284d709ac1348a2484d71b1c14e816f123a22ec3a984af12fa09a61968f5684c329f44c78a2d095e0cb41348a8f070a0e0c87b8a71074e432c0ad84df135902960748243015a077c37d86770e6a1bac0e7808104c209ac05293951e460c644e5822313cd09ae516832d04d325b431e83631126221c2d442618df619dc38e86eb01d2090c0ef838707020a743638707123a22ec2908750839f03a412180ad03be2b5c3eb8081153629fc14e816f123a249c43891a504c209ac0e78269145d073e14e8ad70fae1bec1c383850e6a463c33b86c50dd228645328473052a073c4c8426b8fae1bec169826b145e1cd433b8a1905ce0cd44f4426b85aa0b8c45a8a1884c303a412181df15ae1f5c54d8a7f053a05bc49391a5123a21c448d838707020e14544838b14ca098450c86ed231e28bc13482d905ae2642134c32d06c5098614e8ad70fae43e44f4826106c60cbc1968a0103ba28ba130c237053a0e1c1c182d305d20b544c88a2f0e6a07741688a01135e08744e685c1152218040e7c16512dd02b612180e9015a290c26682a715e902b651c80e91482020439d86c70f7e073c51d8265071618dc51a891b123a21c445d8261143a09a417680ac84c323b451d838b146a1efc363894f0cc20e1c1bb83850706463c3768a07052e38044eb81dd13e209846ce818d0a7e26e411987510eaa17044338721147a1d5c0d386452849098618382d30d1e080c4eb41cf94721efc363873b0df60e1c1c2815f147a1664381891d10e222ec1358735231e19dc3748a07146a0a5c2558dc512fe0d2c6ce875503e218144eb83090405020612186fb01d20fc41f2838707020e141c1808114722904130815f147a166415380f514861e9c3638703123a22ec1358735231e19dc3748a07146a133c255834b0eaa181422589b920ba0f140e7434b85a60bcc4eb83358c4a080a135ca430d8e03d43d38a1d04d602b445a82e2815b1c94883915b146a12942578323015a25fa135ca1d0e4a281c33786f1140e28741c3838118de4bd451a4261810203a45208243147609941c58a35099a03d43d382610c6e247445d83351472090c1c58a35099a03d43d38637124a237c48e8871148609a41359320866b090c26680f50f4e290c52086c914720e1c1c286ed231e287483c89d705da456c82284af063225fa176c6ed07020e1456482d7815a1192134ca07143a19bc3928d9d0a7e0792132c58b0b620992130c3e52895077e5758b7b099a1b8c1ac838b14b61f345314081848603a40408a7d053a077c0af8a790b3209a452d86cb0e12249c8d2826115d60a9e3718b7a84c32b5c13083670fae0cbc1968a7f13ee289417781dd13bd09a653e829d070e0e1426686e915d629fc8c786c7144a1c1480a84d683bf29f414e824314ee0e2c36485a514b6133457585930e0a09a4198832f123626944fb88ed0b0e1944534917f14f10206121808115d61f345bd86e50dc62202040cad70fae077c14e863d05222a6c4b68a17044e28b439282db04c2225445d91070102298a113c6fb070e0e1439a918f0cee1bb444041df95ae1f5c0ef826121fe0d9c169832f065a089c500899713de0bc439a82d112f1089e0748ad70fae077c1308367065e0cb4113816f124a237c87f921f04d64c84517899b05e205644be426b89b61422113cb5113fe077451641df81d2077c07482270b162dbc132c9530b89089e56b8383044e0f14348905e844f1a4473941df95ae)) (q (ReplayFast.packedGroup 6 0x1092063c0c703be036a13ac22915d909ae4ba897f04522632134c1051b1903ce142827b29dd031e06d803f018e03cc28f818c84cb373c6e894ee84c339a41e2903084af087c11489f0815b02b454d423792fa260c4c8844522b5089e82d81ab878a39ba06dc03f15ae036c58e8177039d036e06d803f0b7602f20d3c20f02bf00e42fb40db81b600fc1f283eb0356057c21784c70a3202f20afc1ab085a077c113815f0dfa09e414481d10bc5057e01f8ad7089202f407483f107d6069c27a81610316057a113c0e904370e0ca4f41df81d20e0c348949e835703a406d803f0436077c06d803f01d20e0c588949f0fee179c2ee82ad0356074210dc383293e1a440efcb110179069e56b81a7039f0c5c54e877f1531069e1f88387070a0fac1c182430eca058427d848304ee0a0c1ba418d88f21ff456b418b830e2a042a289b0830f061c4d284dd1345061e27084e514d105be4e58bc91369036e06d842d01d203f401f8425070a0e0c0a6847b02be1374535838b14b1057e1c194a2829b0fc41f580d909e9036e01f8425110203a428887b115ae036c28f87fc81b7036c01f8425110203a428887b115ae03ce1f283eb0fde10ba06dc88101d200fc21285110f622b5c063c7f502ee1fda046c6b3138500fe01f83e507d610bc04680c681a3146422f40a582ee03d2046c381011a02940a684cc814b02343ec8ad7014a034401f80e90a221f2c44040a58df61ca40ae80d1007e03a406d80a51422281c1c58a0b02be1f6c0798ad682bf13341c0814c82bb0e1c1c2883a81e728543e48a0e81b700fc07940a581a200fc07480a5099a144457a87db15ae1f240bb80fc814b0a5c01f83e507d6036c13d8271048200fc07483f300522b5c052893506e9034606882a7007e1ca413d83e507d610bc3ec85150f410296052827b0e520e043d384790f42440c27484db133a28dc06488c7146a05362638d0081e729040bb82a281b71f6421740a5870e0e0c2c585b10b3216ac05289c681a30234063c1770a3e03d2056ca950c1e279a055d0fd03c502968ef8a8c811b00fc151408187e2061a01fc6fb01d20fcc1f283eb048600fc1a387e302e22b5c183808102be0a9c548896f153616640468a19054a057433b8375145e1c740bb816102d60b4c2a58a7f135e264405f80f3057e21a44468503157d02363f18243054e02a41f98029011a1cd413a408d848e02a43f1830713d22bc45ac91ad1399020601f87e3060e05c405480e9010227a44b78a9b1512036c48e8871011a28640c78c7d02d62642046c0a90fc60fcc014815d03cd020601f80a907e600a4a0b81e2807f10b405681cf007e0bac16d8081142e089c516408181d2073c056803f05d60b6c178808d05de02041ab835b05a6090c0ef8ad70fae19841c383810706029427989d305da1cd41a6910105a2077448d80f1133227b44768847043a031c26485c1142616640d380ab11c20abc35d40ab8c7238a40a687a4814b1b1c074824303be2b5c1c0838501560994382891b230609ac05240ab8df60e0414a8676814b1b1c074824303be2b5c1c2838301fa099416b873505a2095c052838b0956567c89084db08f629aa052c9db0d1e080a046c6fb070e0e144bd897d0e6a463c33b86ed04c100fe0e780e9048602b40ef8ad70fae020433080a50bfa00fc055829d01a2261c507808d173a05bc0c5891d0e0d062e1f8887111762dcc12887510a7e022c53b81878dd240220b7cb9d053a090c37d8387070a1c7439286c3144a1ba41328a770e0a4fc40c7892713be46941b181dd065e27da046c29d15c6230c48e887111760232068c0ad01d202040e780a5007e02ac14e824303be05bc49288df01a2062c4bd40d181d2090c05681df0102073c052803f01560a740b7891d10e20fc456b87d70bfa2dcc128808b01a212bc255898320121ba4132898921f214fc4bb81e50e4a25f40ee94d512f103460b7891d117617f456b87d70486198437d838707020e143a987550e3a1c8430286c305ce10f417186ee81570fc41f2824303be2b5c3eb84d50bfa19841c18a7d131e285c25782910156502c1b189ad065e161c4ff8a710ca22a3c1d3832b210902ae1488897112a21cc45d8473011b2dcc3a987550e420b9a01fc1cf014a17f40748243015a077c37d8387070a0e0c055803f142e08dc148808d145a1cd48c786e9150e03441b18897112621cc5b990f9031a279c4e5830903ba170416889ff151e05944d6860112d90346056833102b226b2046c291065a1c940468a8701a21d4429f8b7310e222541b140d1852224dc8d28362811b2b5c121838707020e14046403f839e02942fe80e9048602b40ef829d0e0e02ac0748243015a077c56b86fb070e0e041c2803f011b1ba414a86c2807f249c8d2891d1176248c47380ad053a02ac21e81cf014a17f4074824303be2b5c3eb808104ca0c64191803f142202343a8869b0e4a150c50283050246274c10d89ed243e4c7ca058998811b14fc308869f060a09a4502403f894e247445d88711236221c5b9808d007e18140f889e1057a1b7c101403f807e2b5c3a88725144e03444f0812304360c744fc40d183d60cd2046c91d10e20a741288b73007e22ec56b87d7070e0ddc1c1916f21f214fc0c387510e421c941a58335129a26dc2e08a2906b20e9c1d283a91446) (ReplayFast.packedGroup 6 0x25b44b58ad512de247445d8ad7070e0e14368825912ce5684375918f12b903960b580bd02e200fc072814a835306a44c140e585a603cc1f883e5099e009c0b08105220203947e081a98322254404a897a829705ac0b880f3014a00fc07d8b1715ae0fc41f284cf06aa0dc47d98191108103ce00e802701e504664b5860b12cd03f6052803f01f62c5c56b83f1017a0fcc014802702d605841b8810525410396532898305ca2882052c0bd007e1f841838a651d7e02940b8816b28be046407240fb816602f401f83f10fc606cc18380fb0552175413640fb860e162c01f83f307ca031c54d85d90b7e172c31a864d0caa06a2069c0d314ca26442568a7e81a72e745ad8982816700fc1f883e5003a009c0bb817102d6133c05980d306e20c1c53280e592de264453f809328e9034e0b583f1004e0584082801d02e202cc01f83e502ee133c06980bd06aa039443c87b715e60b7c92c899112a2263cacc84ab15ae02fc83987e301f6263412c81d3131103960b583f1004e05840829101003a05c405981770fc2097407280fc81a702f401f83f101a606cc57d83e507e600fc05e83f101a606cc316816b004e0584082801d02e202cc0bb84cf06aa2c5c56b837106e64f2443c925912a202fc07d40fd87e2009c08283e5099e29944c88a2f14fe26bc8de8a1881a705ac1f8802702c2041400e817101660f940bb84cf07e618cc31a87e30526052c56b80d315e629944b78a2f14fe26bc0499020817b00fc05e80fd0fe6073e21480c6835327345328a0113d22ebc365959681fb00fc05e83e507d603f406387f1085d03ee4c78951130603ec4bd418f8962270a08cc01d004e458a07ec03f07e20f9426783c1017a0fc400e802702e20dc40b581610166041443c87b712e626044c988db132103ce0b580b2807f03f407980c7085210ac1c38381070a0e0c0d486e3007e036423f847b04ee0a1c3cb858907aa07442ef403f804e06a437386e5003a073c05b80f3018e03f43b4876b0dc60f0401f8381070604641ea858b04060bb40c7863d03be2a1c52e8a6b01860c4c43741df87020e0c2cd853f218a3a3499e8f16831f256c4ab818f12cd073e0d480fd0ed600fc10181a901fa1dac1f983f10052009c0ad816504d106a607980c7085210ac08c818d16f603cc063803f1b760f046978e1118e636aa08cc0f3018e10a41f880fd0fb60fac06c84f508560f041c1816b02c20dc4174818b1ffe3c4c86090631ee642340f981151196260207ec0f3018e10a421583f1070a0fac1c18ad708f2073c3948f0501fa2dec13f847f02c213da07ec0fd01e6031c215842915ae11e4372816b1d5903f607980c7085210ac56b8479007e0fcc014878118ce06a207bc38707022b32079cfdb0db6212c08c8ad701e61b6c37c8387070a1c5c1388765162203dc215842d055203f407440f782320e1c07986f9070a1b6c38b82710eca2c4456b803f01ee10a414a411981e61b6c37c83f307ca0e1c1c283eb0fd21f9c3af842f04e209ec13e87190b861964a7540f387ca03cc3f483eb0fce10bc01f844d0db60fc406c84f503be45741308119208a423413287c70f8a098c1148a9884cb29ec51c82291381098e3bb87c709ba08a4537411987e2009c18281090db60f941f5842f22ba036427a83c10232264c4c0826b2402261208cc1191ffa04547884119823204847644261860a00fc1f9802905a2079a0efc6db007e0f9407987e907d61f9c2178317060a1be43ae82dd02ba09c438c85db03be0b4409182d91b41077e01f80f30eba0b741f8930d04060b8a079c03f17360e0c36d871705664d2c901803f0f022b5c22680f309960bbc16880e902460982079c381003a0e1401380b108ca3ab4214842d0511036e3ac8a78807f0fcc014803f085210b406386db0fd20c1456b826301b62dec07982b1051218ac0f340f3807e10a428280c681b700fc21480c70fd2151a01fc0db0e5200fc42282dc807f03cc56b80db0e521bec0ae83f307e20f941c383eb004e00fc1e0842b08f20d1c0ef84cd054e4a8c3b191f302d605c40b0886506ea1ebc082834310f226043e4898e83bf0904138842106e903ce06d87290df605741c383850fb61db43b394ef231e2c4407982d904ca4d540ef82bf1469099600e802728ca059405c40f38ede099206dc0db0eb61d9c18c82dd04e21c6406d8319060a1df41f283eb0d1e10bc07983f30052170c32c8cec86330fac06d868f0ede1db41f8818d01b213d418e94ef0632381218ecb11070200740b8816b05d253e49aa87b6863305840c540db95ae0c6406d842b039d0c6656b83eb07061be418282ef01d24fdc9fc82430c4e188c8e4833923421d8c09182d9203a0f0c81b42ef88560bba18bc3870702173c2ac430584821cbc16e42e78dc60b9a178ca150c7e274a177cfdb01ed0bb67ce90331b823b6a174c3f1004e4c3408481050e5e058416e818c85cf0e1c1c0887485c70fcc014925085bb1be436d925685b30b7450e880f14090b5e1c3838128c10b4618f8202857f0afc4bd82d914090afe17482d512f90af658c8a8483bf189c37d83f1004e0c7c0b6813b02b205ac406810b08f20904a778ad681fb03f40ef8af4855f0fc41f5879309e90ab64e089bf09be265214eca97148608a44e6429597360a260748af50a221ee421241df8f76))) (q (q (ReplayFast.packedGroup 6 0xfe02c83e507e602cc01f80fb0c5a024c07a8381070a0fac1c1808d01d2031c151821b024a1f7c28985190e1a1964057847b08be052c288825b084a18ec305830d218d0236214805901f600fc04980f505461ffc1e085db036501660e780fb014e00fc04980f501e61c343fd808d00b20f941f980b30c5a19941f88383218a38447469257018600cc0258793099e436c869840501a63ddc08693811e2d030e1c3803f012603d40e780f30e1a0e1407d80a70ff6463c02c83e507e602cc316866507e20e041f5845f08ca2a9c6a680e52121029e02c803f07ca0fcc05980fb0c5a0e041c18429015e03a2046c059039e00fc04980f501e61c341f283f3016603ec316866507e20e1c1c0838507d60e0c09e808d014e1fec8c780c308f6033406889cd136e0ab44de82db1c5a117c2328d4d2121033606680c3014e016401f809307ca0fcc05980fb0c5a28e426f90da81a3033406180fb014e0a8c1e0808d00b200fc04983e507e602cc31680d104460994a2c84df1e49034614c80cd0192030c1c3803f012603d40e780f30e1a0e1407d80a70ff6463c15185c300b219943d38dbb24ae1c74068823902320b6c0a284d70d9e40aa0a2c331016600fc04980f50f4e0da45414119866200fc04980f50f4e0da454840d1866203241f283f3016600fc07d862d012603d43d38a251452137c7158368819b073c01f809301ea03cc1c28383018611ec1c3870d01f6029c3fd918f016629bc51b8a73137e29ac511822906620a6444d40c3812600fc07d80f5014e1fec09e81cf01e61c3433283f1070a0fac1c184f70f2611fc13f9256814f00fc04980f501e61f7c046813d00b2073c38683e507e602cc07d862d07e20e041c283eb014e11ac27f90db09ca034453340a7839e00fc04980f501e61c341c083850706144c28c847b0e35023601f809301ea02cc1c28383011a029c289842908f603a41c58a6a814f023421e803f07e20f94267809301f603d43fd8059039e03cc38683f3016618b433283850706434c70892570f2611ec53984ab14d1023609e8059039e00fc04980f501e61c341f283f3016603ec31687a707e20e1c1c283eb004e11ac0648e0f011a0a8c3fd84f70b86463c86d810b055a137c8018a3904ca29e40a28368811b11ac21e813d00b200fc04980f501e60f941f980b301f618b41f883eb0fbe13fc86d84e50852109202cc03f012603d407d87a7070a0e0c02c85a1014e08dc39e838b01d210a40b2815b01a602343058a6f1356352c53d408d807e024c07a81cf01e61c4407d86650702016405383f107ca08dc39e838b01d210a426780c3003a03bc0b294f90ff61c3492b8795051a067429f808d0b161e9c521829d03721cb2061c059014e0e0c0e7803f012603d407983850b421c3407d866501661e9c13f80cd24ae030c5448a6b134e297408c84290fbe250c212411981662974535803f1512024c07a83f107ca29dc15784cf09be17c2053c1cf007e024c07a80f30e1a0fc41f28381070a117c23280a726c5030e01f809301ea073c079870d01f6199413f8059019a0a1c141838507e20e1c013873d071603a421487fb231e042c076803f07e20f940748429099e059455481d280b303ec01f81cf012603d4079870d0cca0e141c1805908f611fc13f92570f26144c3fd408d81f602cc01f808c80b302cc07d803f039e024c07a80f30e1a162c02c8a43139a0a744b78a8914e60a6429f86f7018604640e58861037236a443e41b9870e0e14199832d03722a7a08cc0fb012600fc14e89cd01e6073c0d18a910b86089a02cc0b301f600fc1b781cf012603d4079870d0e220e041c283eb023208dc29e86b30a6214fc3058a3f14de1bdc061825703be09640e6805903462a342e180e92962117c28841cd870e0e14199832d1532463c515405981861bdc07d8093147e0a7c01f80f5039e03cc386858b0cca1e9c428887d110a200c46e88f110c221c40e68b7300b22854074823f0b86495c54684290e3a15c453d86a508da142212cc2390f9d095e07d8093147e0a7c059803f06de073c2c5825713fa068419783a110ba36a443d425781f6024c51f829f039e03cc2c58db9044e170c54681a30396217443d832d0f9d08de05980fb007e15bc0498a3b150a270c11482270782201c77542278706089c07440f381f603ca0efc0fb0126095c10e89fc83a703ec059803f0cfd063e0c78b8f151a168c4e241cf843606ce1f983f107ca0e0463a80e8829702cc52f838b150503f65458591152503ee07d803f0126167207dc3830856527c07440b3816603ec2e485cb018d03ee05980f3007e024c07a85cf0a3e0a8a079c03f012603d405e80c681cb024c01f86d8816700fc04980f5167e031c05980bd88521ffa059c3810aba00fc049868f01e902960c48a12812700fc052809307e20f941c0801d004e02cc0b584d5161e1182059c3f107ca0c4426a8740814b024c6b081ce812705dc05280fb0166162c05e83470df600fc1f88b1701fa05ac06980e5047e0a940498a6514c6296c4c186c70e06247449288bb11be56842838a2109b61cd417d93212516021c2b94093817a02cc07d80a5007e0fc41f284cf162e2b5c0b880f302d6034c0728fc10b160e1c1c28447012626444c7898d15aa247412c88bb13121bac8c791b105a608da049cb170126) (ReplayFast.packedGroup 6 0x2ac3f286fb07e20e1c1c083831bc602042c0879124ae049426790ad02d6034a040c029007e028c04b87e3014a01645488a1301020bd40b5898a81030164547803f01461e9c01480970fc602945098b13123a22ec438829715221b1c3f28a79151a0f941f9862d015618cc302838108e241ec1288a5f062a022c04040ab8052181402c80b3007e028c3d38387070a162c2a885b9231e2a3c5488a1314521c9417081e4814b0a941f983e50c660c3c3794097816600fc051842b08521fd2014c0d100b202cc04b80ff0052174c2c28a8d13c62a0c30680e8805303fc04b8059016600a42dc8a8d138a278c052860f05ae2a42052c0b30b72278c01f83810cf20294816402981fe025c05983c1007e0fcc1c3838107d60e0c2ef80ad06de427c0148b6721f602ec7b4402987e60e1c0148383015502b604b802901fe47b401f83f3070202b481680f3024502b604b80ff23da00a41f980f3012e03fc8f68029007e0fcc1c081231b462bbc04b812301ce0b4c17880ff0b161b9401f80a30f4e0e0480780f513ce27944d989db162609d448e817110e250144ab4097812e00fc1c08f02812f00fc1c08383213207ac04b8381007e39ea04bc0b3085201641e0803f01460fc41c0804b247a206c4558c2919820ec4202846b018e4c04854405980b202dc05680b307e60f941c383810172025c31985cb0b7902e6059842b016602dc01f80a3015a02e437982a5017902e605680cd016f02b411f803f014601643b7883d29dd02b602c80b7014e02b401f80a301b603dca77816b28fd02de059842b015a016405c80b3007e028c00e8027021602dc21481670ffd042e1f283f30c5a00fc051888b021502e6059842b015a00fc05180b9014e042e0b587fe817302cc21480ad00b200fc051876f0ece1db41f88387070a009c09d816b02b206348c7810a80b300fc1c08059214d02b602c80ad016302cc01f8381003a009c05c84290856429c01f80a307e20f941c08385024a117c3b684d4815b016401f80a307e60f941c080ff028a360c6c28fbb29de1a2c05880ac828b0e0402c803f214e00fc0518381070a1a2c05880fd08ca04961f983e50dca1ba431640fd832206a2058c03f01461a2c059842901621d6c3b382bb02e251fc92b40b1816610a401f80a30d160fcc1f2862d0102174c05840ad815a18b202cc05901660e041c180fd0ba60f5207ec0590c0a0b5c02c8605070e0e042b086e9016302cc01f83f107ca0e0421484cf209a42848138e7b038227344e084ab137902b60598429007e0fc41f28381003a009c26a80b10102034c8504059816610ac07e80ad0c0a016410189e481fb00fc1c080fd0233199c82640fd81fa03fe91780b281fb159433085df036e00fc1c090a91cf60e041c1803f213202cc1e083f307d63d9478180fb805a389a046c03f01460e041c286e5011a117a07bc03f0702376a056c0ad007e028c1c38381070a03dc06880fb01fa03fc6ed875e81ff00fc1f9838107d651546f640fd8cce00fc051838707020e146db8dbb0ebd03ee01f80a30ee20b4c02c87a707e2009c54a89e506360c7c1858a15131a04245e4808b121d03de059842b007e028c05383710ffd0336059803f01460c3c05e4059816607ac02c8097019a03a4215856e81eb00fc1c080f5201e07d480d40f583f64f12074c381007e429a066c05903d6025c01f80a3070e0e041c280cd1bce37a43af9091205a00fc1c081ed20a903360f583f3005203a4066824103cd03ce95f815c81d307d40f880e7807e028c1c38381070a368c80d8da50ebd034621580b2819b00fc051838707020e146db900f0ebe07ec82240ad8aca02cc215858e812f00fc05183f307ca31c202cc1eb007e028c1f983e5012e4f0c04b8059007e028c3b7875b01660b9c0f583f307020e141f5913729ca4774153827928aa37b46d28fe503121ea431d8a1a812f03440668059034600fc05187a7070e0e0416b85610cf21b1405690971246218404b80e703da07d481640e7807e0e04a6881fb20a9025e05680e7012d02b60f5803f070202b44218a1681cf00fc05187a703ae425c50c89231216089204bc03f01461e9c54a81af1429016602c809701a302cc2e58848812f01640598381012e174c2ae409780b20b5c06880b3007e028c3d383870702271c4e689cb0c1e039c84885610cf21ba44da816f137a079404b872512ea26dc21482ff0ffd039e16b89cd05e619e44da405981a207ac059803f01460fcc1f2838101b618cc02c85d31bc63794a77405987e60f940f5863329ca271c2b2803f01460fcc1c083eb054e53bc32c8059139d039601f80a30ede0e046e48dcb29dd036e01f868f014503460f5803f01460334347858b226d03362c58848816700fc051838707020e0c05980cd0b161a3c344858101b603440db855d0b89036e059803f01461fc407f80cd0b160e1c1c186890b0210b4073868f034a03f41c0814d01b242a485190990316159c06d40d181a2033407285b116c62a3a072c9cb0b322712068c0cd0b1602cc01f80a30f4e0e0c4dd8a5316c60a842d38a4f149a19444a98cb713e6295c31c8681067a03dc52a88b728350336059803f01460e0434890a4818f0e0401f90a28187070481340b38546029e01f851f0145024e2a089fd0a82148c501408d8eba495a02cc63b1bd9)) (q (ReplayFast.packedGroup 6 0x20c93b8108852b0d4c1a7865c852749dc082428f99be33fc67e87b519b9086e10d828f0b5a2e9a147cbb10b462ea2144cfd11d7a047c79041e199ca328c68781e10f7a33aa143c045081a5144413912484f304cc9ed4275808a02aa128c25128a109b622b94de84d707cc9b64269822e2b64a18426584ca3d0c0f98f4084b7092408d825a84cb07e40f790448433086472742639c7233847944261891a045c5bf425d888a092412dcae9013d09662508c7e84af12840b188f484a3209c1ca423d806a521211dc4030c5a35042674239887a4f9211bc051266d089e91b883511da460c4819388844b4884ac184a30d5a157a10cc21903863912111d3a501cd086e5a08b3d0b3e2d0a10cd5611de107ee140919b238d07960f5930283bf04dc1b5817883af116c9c8416788061a040b341d39872204c94341cf8bf2080463241cda11a3ca48b58f36839714bc1b241b9a8fa38e20d9d2d30cb50276124811b013906be03e80d882e305c477b41ada87641120d4c2db0d2d04c6098901e834b0484a5f41999d3240e20c8c5ff24b5063e26394e6831b00cc56140d980a203620c5c89f2651062624280e68263125c0984187892e03ca0b8c5f9040252da098c13108e905be24b811082cf17cc995415d892204420a6c5ff01ed003e007819882971bd437b83aa828b07b4124874705f104ee2aa854d255a044200ec01d26ed049600e8ac68247007497e40d5803a035208cc01d225d044600e9248821700749ba40ff803a489207ec01d0e5503de00e93f481eb007430140f3803a486a074c01d2429039e00e83f681cb48ac64d881a81b70074a7940d9921a4cda069c01307ba533c0cb40d18bfe0bf2066c1e7069e06b205bc539038602da063c68b265902f6088848e8173048495b40b78c36001417582328167049c8b840b18bf207a2056c23b047a2002055c143081a045c9c040a789424eda052c033072102862f586670a91027605080030139028e00e83511dfd025e00e92972ada1e82049c29b0d322442046ce8b038639a2040c52f097210f4a264059803a0fec209850d07ee49c491c8218807f0b1c094802ba48a07a2014c41107f20f341dc9519076d009e1fd834108262af2011c1c520210076059842b00461b1400e80b3007e0e040138605062e02040148097014a190c353802b150a2a2c541863b216e19c45ab402b810200a401f8097014a1a9c0138023070214d46f190b70056199c829402980461b14059801d004e181418b83f107ca0e041c2802908ca117c046805908522a9a046c0230d8a02cc00e80270c0a0c5c014836f01021be401f83f307e20e041f586cf0da61d2c5428a8b142208fc15592571b0e1ce432c8a83060618ec83f408180461b14059801d004e181418b803f01460fc41f28381070a1f7c3ea802908ca117c55380590d9e1b4c5084029804600a454486d514c900a601186d1005101660118a890dae2862014c6cf14b9009e00e80b3007e028c1f983eb004e02043ea8fa10d4d009e01f838707020e0c02c8081012e02942c080270051020602c83f307ca18b4074405981661a8400e402b8046007437c86cf0daa2a5c0468a60804f007405983810706176c1ea4023803a00fc0518381004e008c3ea87eb0fce00ac04b8a45147e28ec05286430d4e28f431d858d216d008e013801d0df202cc01f80a307e60f941c080ff0b9e175438685c30c5a376c8539257004642a40408a3f0fe61f8402c814d01b22a643e890a2804f02cc013828f0532024c917801d016600fc1f983e50702173c2ed85d50c5a270c35990a68127007436d8097014a1c62013c355003a00fc0518381004e1f543f3802b012e029432186a7014e378c0498dea814f009c1c2801d0df200fc05183870ebe53bc04b80a5060a0e041eb907505a20afa052c1eb007e028c00e87e90fce1f5439d86f901660fcc1c0837707d6170c6ed814d0cb253bc16e90a32152429c3ae840b2142121c7b2904d00ce4f2a04bc01d060a2ada049c18f2422024a015c01d0db60c1437c80b3007e028c18b875b01ca18ac0ae82d8804f00740598027005617541eb402b804e08fc00e86f90dc2495c059803f01460fcc1f883e507020e0c01585cf0b8618b484c8dd91bba429c011836f2152020404b90a30f2653ec0494097870a0e0c26d847b047e007437c86e124ae1c7454681cd14de15b42b5846d08dd020601f83810231016653d8a7f0c1629da015c3d70039009e01380fe8053063c8524027803a02cc01f83f307ca0e042e785db0baa18b48539027057a1b344e182292099008e01f80a307e60fac965401d80460074014803f0146029c34787fe80470074014805901ca008c51e8027047e090450982d51451009e02c8023014e29e4014803f01461d9c1f8838107d653bc5bd86ff24722a4c53684dd1bc1008e014803f004e028a00ec029007e028c00e8023004f1bf40134023807e028c00e87db00b22a4c01487ef0046009e07b94ee804700fc1f8838107d61bfc91c8de102c2061a00ec029007e028c1f983e5012e1f8c31680a50156020400e81d50db9007604b83e507e600a401f80a30fc618b405280ab0fca1bec30283f1070e0e0400e8023004e0e0c2c0802b0f2209f492b8125099e05ac06980b11f6e05c407e4081812e0f941f98029007e028c3f1862d014a) (q (ReplayFast.packedGroup 6 0x34634480d087330fec1a092f3240d0e1e286849124f6342a03ad51107d21a242898797122a01d4966415d87f605720a6c3fb02990e1602083f907a63894ab4839a82df10541fd816e86930fe408541cfa4c60d2475440cd8bf2080416381cf019a0eba02cc10d00b10e0e02092a8867f104c19f438180de442c8df41d7a96e075c61a431d882603d2154c3f90826109c562422f8a360fec2174073841e17ac333864b0c2e3a8c117941323f2362a01dc03b00e5047e20782a8807b047c01e42a588060a9216fd4f106390966a71825882131ac4084425b83f2096a049c0bf012507b633882de837f07b40df414586ba0512053c6b9014d02768ac809c86b30f341ac42af87ea0aba097c3ff025d092e1fe824a86ef10548f8437387fa4ffa12ec3fd269104661fe8118836b4e5c0da403d807a097212dc03504b5088e2008222828b047c0a240a78d62029a008c117002253fa1b4c03726fe0da21b5c36b20250dbe8ee8c8a86d7413c8368c371ce10a1606a828483a309dc0e840d38a3e4a02003c00701a50da6a81906a86cf0704022840f041e07bca768cf30782198421743619ce23a4c69b8d3506210d2e2ab845d12810a3691e92cf1ca902d6ab592d8813b468497c80b48133307c411881b120a4444207864b05524ed43c3828d0695003e0fc82c11046207c42c8831013a4b1c007809886bf558471d4099806e02621adc03307922b921acc4110776550400b8bfa851b04f4685425384a60a321a8c5191cd508c61e985532899031e78880a184620f04050851b1d3e0d449fc83ef08220d5c2a980c7191607ac7258f1b1dd63b6c0e08b8a86af392c78183c51e190d467258f1706673b6c9bf8eea84633a7c7258eeb02e353b476d40a19e22028478a81710782487478183c91c9505c60b88eeb1d3e08c472581c9006638ea118d5491e0505c60b882311c7e3a74a698e9684633a9472494ed1db105c67748e4729a63b4a070c53706a1028674f83570782146c1fd86391c963acc78a8eeb008a00bc89e92d903920f1c107866b03d620b44158f0d10d6205c208823100b63334217829b01c202843478edb1e36526c93180551d2a05c2050ceeb25b220b44828f150cd6083c89e8d551ab2103c31c8f170d26028495e81f50f4e15a4a08833322e50d5e78a8e9f1c963acc19e8eea86a30de42f58351228d0d4e09a80598682114c02c4351914e227c27e887f0c261214a49434f882e124407342a5892e0a94689434d8922104c0794327864e407a1a5cd3b1ca634e40c28e5c8553444415440638e76018a1a1c43d2a250cfe24e80e6867b07240178e3a866315dc20c865f21da11f2186c41b0661079e1ae830c80ab17e4010805503ce4dcc93143399d661114788433583de40ea08ac1151cc90cc63cb86850cb10cb615a87fe853b523c30d40a38df6028a0d1c3cf272e0a740d1423d83fe08f2195ce891cd24fcc40d883f1cb24d6c73242ad879e0ffc20b82a301ea0e6c15c8019055a4b0a191d23b09a904be22c812e85ff145c17f431f887211f424f8104830310042ab8180863b0f3c98a8553274e179a142c45508f9021622a8084842f1ceca7341818bea088a05cc1ff01710046008881a804b538c10085f9039e0b1c0f380250302060c10b86a3050a09cc1a78ab928f60f9c3ba94c50c690c6e30d86170a5e0f7c927839e863314e4002431783da3b6a18ac45928d90616000827e81f310cc26740998492046c04c409f83ee40fa039c07d00d2027c07c818500e6202a189c2c71acd0c460fb800100d90c3e0f98fb085bf07d412481c30a720b7a15ec2bd26d10006411800110350c360f9803502363ada183c53925ed0bd629b82f4860b04743a192cf04be20841ef949686071e04165877a85ff0554a37422b86f250c42468825053106fe1ad81bf04550b6e338853705b50bf63318c6285f70f1ca1942f5a292084a179c3c10e1d000643589052222000213fc1f727a103fe5d08b9909ba2eca05bc671016d015e13f827d00ae03fa176c3951fad0b861db90ed05c10406080803e85530bb415442f1903620846ea88d30c0e49ba177d0330a72434205bc1f5016d0bb632584e327690bae0e185392ab50866ab082188173048464080b885d31ab42ad4109859e0422173c73b1a250b9639d811f09710b8e0fb81c327dd0b8621c944e85bf512442d8004834749b4a11400183ee199c2f5820f081e23e400091310c9625249da8ea30c92068c634804d067e4c6216ec4190087010c08842db807207dc9fd8c1e85b3155c31642d782ee078216ad58f0f3a1ccc073429fa8f6009414f42d38402321212cc2010bf209648cb42d19a2a48f2114c7470451066e9908fd303350afe9c29141034909660948258857b2364273425984b211d2147ccdf051e0af43e687bb1a190af61478cdf19ce1ecc67142bb8252041a158c7a30f3a09cc3548714855f0fb4aac40598922016209ccb8302710a7e35c829e84a7105c129424f80ca093a156c49908750aae75392268553019c7fa42a788064d7a152c2430c3d0a8e1ff8abc8543149447141398272346214fc6b117950a2e37a828a853b0f3c1cc429980ce346a144d48f22ed08a60908bf284430a2484a421f843e2e045a0821d16b9087e1148221043e2cd2114cb2f04522d5214bcac116be2db416d8b608213) (ReplayFast.packedGroup 6 0x5bc869943526e23704243881b0a5e0f040578dd50aee3bec2f085e92a09027e78b803b83d2027c01d836b0a2a00cc3438eb31f4e307c0fb881b029a3ef41e883e1193e3f2c8fa8fc102bb19cc3a18205248624c20a6c41b078a0faa091c3d925c900ee04f81e90076048c0ae8033008a419460f881b2222053486884451b820c141e0807521c905761e4892126f206e40ab4123851200ee04f841b03d2011401d868702fe0574a1a93711b82206c29783c1222201d40d08577272e178419485dd05661c5c357825302460b7a0d0c44521920c1482d415d8d0e00ec04f81e9006605742bb83d1193e0c3483090d723ea307c0fb8673040a208c49884fd07b24e3c819415d82fe106c0ae90be82ff0f1404791d11b824182089c53d0a62062a01dc09f083607a434385151dd605342308f11067200ec78685772a8a0f841f48f1b0cb219cc3a1879919f21dec37183e280770f14994889f11560eb42358409029622a440c88a5106600cc022806706f202b441f9111088a136c61c93bb222a0ceca2882f1288a12140a0813f0342038c03e81130bda00ec43e817f20a10bc69dd911526f6470ca28409f813e3f0c04f81e905e20dae7d3900b1f890bc6206809f082a07a4019868705e23e9c60f81f7103624c410285ff23de55447de42f1813e3aca0c5c4bb0972142424584891105027e178818b06d6027a182c1f706090dae2228f672069027e0c5809f219d0cc680590d885e33c4c0c5c09f03d2062c94682f105560daa178c18b03d24a34206809f0d0e41840fb808f1262558c17842aba01643420c5c18b051307a4775900b1e29062e0f4809f1e22121c34384151aae032478685ff0aee0f441948331074243b432c91c70d5a1af428f82ab1b6652a2064c3c50846062a04fc1e900660a2404f8fa7183e206c8888fc3072a05bc7c8409f83d20a24064900b011e146c04f90d9074f0fecaa290c0813f146c0198c1f103e205c4118859011e402c02283a703ee00cca479561206e46cc04f43a787f6551417840c983d20a24064910f20c5032628d80c902de38e47f183c926f103261fd858b2a8a49f47f08dbd1b72416c1e08497122e51e403c408f8066307c40f8817103622ac88881f7008a019c204815f27760eb41058207019200cc1bc80ad115607dc1e2933d0d6a4d74a2c814b011e071c879428983d23bac805828908763f141d38fbc887707a4775828925c23e72144c1e91dd60a248058f15086f10543438f0d07a208ba144c1e91e260a241e28409006601f41ca814301b220a4a608cd283d339ec74684371c9605340f444379c9639bc72c81e903ee3a24806816f1cc90f9699b90a285e307dc78f8379201a3fe40b790bf023a0bc20d7ce39035e400a1d4c37920c254a4831811d07510bc622282f126e10ea69b8943505e3121c17841b380a2102488888ab2776445409e820503650a260b78ec883d339647348cd91d0d001ea92926900ce42947da904d204e428414481c30ce2307c884811d03da054447f80071036002c0bd9075040a0f7c2f482f703d20b1c7f743a78d0e0f8c1e88c9f07c90c16339830485bf1454a4a41d1a552005c1e9868d04621044ad483bb077208bc28a93170af6074416f43258d1e147c9fb43218a2a56a214bc0251c710a1602083cd0822551c0148ccd050909de1fe86830be6147cac98221a9ce078628f85150a3610541fe86830be64d4c07e842902ee05b40f081fb044251320fdc41507fa1a0c2f9855303f5078634182af0be61054a2a83fd0afa07846258221873a010416c41e18aae18ac8dd832124ee4e8c95784371c5d07761e683fd0c5a0b645fd801707721b0421b847d274609dc399873723220c940f0415b83ba466455640ed82b603b435f824081e71db420a868301e60ea415740438d060ff42f9862d026a51b4a48845b00860e9c15741e183c2088414b4241a4ee090408141fb91aa07ec04b44358a360ff4a7a8779026e524431684932571010e20a83fd008510ce0a18163178110ae1fc954a884b085413c430d8bfe0c3213cc017003e09e456e442388120dec033887f0bd23152210c1c9270d0fc620a851b07e1105e21e83ff8a5e51321acc57706b10c1e0f8830687ef53741f843f3a5f2454462543f187fe4f941d785fb04d90bde01a807d01964bb44004255a38e0aaa051c3d106621ae4356865f0d823bec0298017003e10549cb83290aee1a1c170954507d247d417b91c70cb2028c15580ed04aa1e0a170cefb002e15dc1e8841502e605b417043eb98720fd4aa843e587ca0cc20b2d4f902ca51921f2c6ad25e10f8e1e883290aee1a1c2f091230bb903de1fd80f6869f0fec1a743e1a45a551212ac13304a90f5e9689546879f4bbc66143bf805a46ac0e492a528a10ec634384150aee0f441db865921da4c9a1cfc36503d60e7a1d7c49701cd0eae1a283cd07060d2c2f984150d0651541fe921908b2153c95684cf0eda0e920f2c5f30eda1464ac481e509a50b6621a82d887531b8c1d3c5250abd0a5e14b9094831f105434185f30462063c96243a591aa07ec9fe43a187a20bda140c8d50f420abc140919a830301041c1840108220f34aa3939700520e7422a86c103010b665a682d908c50e7e297913486a30fec1a841238f360fa41f384150246108c14a83e287371a1c71294572585))))) (q (q (q (ReplayFast.packedGroup 6 0x874181868307fa074c1e083c5045e0b7c74380031d110876732828b200506ae82d80ad20ce1a0c0af81ab03a502b60af806d000e0a540fb8f1f1046206c41084fd2222234c0568df11ff239fc022839521820d4c85f8117091a087448b9030843b0f0403a821d219102b60af82951e3e207c451881b222217fc036863900a244ec19c933705f214540d986610d0e55ec05641b3882a31540d983c107ce525217cc4151d120be486c4339882a400473282f98d0e554214ac15f1cde416c1e2829485e7428400190a285e34304162c0ab217d0a2e1e282f2831352ec5ca415f882a057c78b8f030d0617cc145415f9e063c347758e4b25c23b6a036c00702be05bc162916b082a01b485f9099218a37d48608def1be6416c3418259210604840f9936d21920c941e0870f1cfd01b6003815f02de0b148b5841505e242848538ddf214603642f982f904b241d45a2902700da0afc40d90ab0312315217cc02d1cf50bc6003816f058a45ac20a82f90bfe0ce434183fd03a651541e291e704b239dc0f982f08673057c16283039d1a4cf481c42f9858a057c83381ab05e71a0c0e942c582be3c5c2f984151e061a0c145cf0d1dd63b6caab8e4a82bf001c8b584150516057c84c90c11bde37cc0b7840d20b642fc0fb85ff1cfe402c1688931218604f41028687016623d401f865d23320f9c84182b3aaaa0484179415f8516001c8b58415081201440af90a302de4284243904d03ee17fc73d9081235624c4852881b040a1a1c88888ab0cb64eec2b2813d076600fc26f80b920e9057e145800722d6105431c816f0bfe0acc0fb8f1f02be206c40f82052222228c9dd913b027a23d401f83e7058a0bc405686611c790bc61e083c52946555473b936d22310b1620a90d11d0e479c343821885670a2c0d58295922e4042145cf0306ae3c3420a8eeb0bfe0a2c62a86871e2a2de4725428b9e06227c9e9428983760a2a129c3c91351052e1a2832908324e5c77d91170849036634190a68007045c02880ab00060362056d2ff00a2102401c837900ce07dc60f9459100e057c40d86d50a62081c45580ad029612fc26c843111c20a2c477922b10fe1c8c46b424183e619d472b41d3882a17cc0e94225873e084a10ec743279e4bda10ccd17247907a67b389170382494a0dcc2c5052a040a0d0c2252269032610c8ef080bb090447a403b8dc60c0a003c0070d0610541fe803b00ba068408c8fb51fde032471c82df209a0f041a690a1286a12347a7881b0392108c85283d12131068602e80450076001c2f9841507fa3ed4851840d0192443c7f783af21420474a1a8fa3104204f4469904d28ba41d481394bf268e42ac0c4c3c10649032601d8f0280bb39ec01dc00707fa105434185f30342011402e81190076032428a82df1f4e0f0405e95511f7a56a47e281c926263d3c21e810d06822aa2064c03b1d6502f640d889f073e48f201dc00700ba04640d083fd082a1a0c2f9803b1c7250bc40d95510a2a0b7c1e08dc11e9e036c83090bf039256a4868403b800e017408c81a107fa105434182df1dd63b2401d8f110672123455080c91e2a0f44786405d834200cc022800707fa10542f9805d017a3f0c0c48fc101563e44073849f09423e9c0dc8fbd07623f1461b8f9c837336242f98683082a51541e280fb1c7a07240f5836f1f89062602e80070be610541fe81a1017a3f0c20680450d060ebc21a8f911f4e3ec40a18aca817b3acc02ec1a1000e0ff420a85f3017a01740dc90cf0312027a0dcc1b9008a41840f49347206507a620a86830be60f041e491e7064a0e84868405d834202f40198045000e0ff420a86830be60ebc71c942f1046206c40f888f2222554440b851b045e10d41e08f4f169624ac02e852f012a44d431681eb0e7607a483183a7039243620f4ce39221e4d3c7f08fe9043a0be205ec1a1000e105434185f3017a0ff420a86830be63c4c7888339090e03247868eeb15423c541d88110817b0ff41d784351dee3c4c05e8ec88343068472c41d39c7a31540f5889f039644d20d0c00707fa1a0c0d082df0782392c6e080db1d0d06860038e4b03423a1c74481b9890e027e2228dc1013e510a0d0c3fd082a17cc1d78e39285e206c41f8e6526b63a2204fc50107820d1201dc0db000f00ec853809f007607a40d0904d02ba429484090990bfe0d3c003415da09a46ac40d81f70a2a1a1c0dc90a103a642641f091f502ba42aa0e9c687083617fc0d98c5507ce2b3a0dcc6870a2a106c1fd822f2a8a0f04a459098834300ec781417f878e074a057d1ab03ee072433892911036207c8a69111102e081c919809300b5027e01d8fb5013e00ec0f490a31e06443c7f7816f000d027e01d8fb5007607a402290a3082a1a1c2068f03221e3fbc0b790a1286a0474243881b1f464444455813d269e08142ff91f5007e196c84c90750aca4bac05c403b80763f1c057809f007607a401980450a2a43841e48f171b82434c833849107f60724a3c956e815f00ec7e3809f0076145478b80af1b82434c1fd91d12a8a4312057c687082a0f04057822f21a64dc429783e2813f00ec7e3809f007607a478b90db221e438480183c91b82434c83383fb0a364f9421e8aa0829b07245508f4f087a4f9471c409f80763f1c343841500760de40f4809f1c22436c70a910f2006) (ReplayFast.packedGroup 6 0x3c5429c80311dee080c3a68c0922f23012018ceeb1e2a19c476d85390a2a07040f880310bfe1814048861b11fa240440b885710da5574175822d078205ec102951105be078c9208f1b06160c240518b3881231cec3a18f1b0d12497201dc057073500ae048800707f23b6c7898f111c9610340188eeb03e207040158f150a7200ec7648395028620a406788fb07824bdcaaa8f1a807702447258eeb00563c543388edb0a7207540e081f11e223c4c30280f71dee080c3a681ed180e30246028eb30d1200ea07bc1f1081a01140e0867119e6081401885ff058e00fc920813d02f648cc42982ea8057024476d8e4b1dd607040f880451e2610346ab8d5b000e542c20a85ff08561a1c069817702c605b478d867319e6081432e873323324a5c1c2802b27822aa410f40919dd605bc0038edb1e263b2472581f1081a0e540a1804500620704414882b019e215440b83c1032a4874759807d0a364a0c215809106323c52001ce7f1d12000c73240f3848614741e6822e81a34fcca4640bd88aa4a9a057c00707f23a44a8883c101a24e72054c5ff017902060578823104213f446980810c35028e33087430146302462193af0caa13c405482030f9a490462c83091d5605e204ec04500ce02b404e93d481871d0c30d40c1a21a060c97340bd83c6490410182c9058e4aba057d3f3051902b69ea83d91261028e3a1928f18b6310c44487bb1861006ea8585ff254e513400d84eb05d2078c92094630945027610283dd05ed01d60fb81231261018e914806280db20a491988ad102a10241e3912905f613640db84df1865018e082810307ea4a4a021c5f328aa088a003c00700da00cc031868307fa39ec781804322d601d416f8fef209a42941e080db039224bc85040438066001c781806d1cf600b402280630d06377c8518043081a027485080ab1fde049c826902703aa4d1c0f783c1126209641a2820520ea05dc090821e813b00cc003806d00c6010c85290a3081a3c0c73d802d0d0610640b7822f209a3fbc1e0842080c700cc6ec8ddd00da001c04590a7004239ec78190a5008a00b4031916b1fde027485094ff022e206c40f9111107e205c82681f70ce20724948914d00b60cbc10380c10536465204ec0630066001c6ed835280c700cc85380071e0601b473d802d008a00848528dd91bba022c85180af209900ce03680330a2a018c03a83450782027401c80a3015a03cc051809d00da00cc03180750a2a0d141e0814b015b01148329347206d028e04e806d0066018c03a8515068a0f047458e6f26c239a204ec06d0066018c03a809c80c701b403180071e2e3a3401080f6806701b400380a30066010c05680c3007203640a483c9017a4444079815ba0c60e547f041499d1239941348e8681b33a2c86c900104ea4342061c0a3015a00e406180d9079230dc80880f38392514440a881d1142089206cc0c3000e01b40518043024e02b4737808d1cd23a649b0853b03de208c1e0903f10b20d140b992528187001c03684190146010c05680330d0617cca2a83fd20ca3a2c86c90d1008a40dc74c934710420f0446982592aaa423c0d290e4815b001c03680a30086027678a80ad1c95010e17095a8806701b420c80a30d0617cca2a83fd000e04d428d816f018608bc1e0803303ca0a9c04e80430ec21dcc079913503d6056ca2c843d09a2124c157857d164e1b0c058827104f6387c32b8375051d00ce7758e4b1e263b2478a81c900660942051c06d00c6001c78b8e8d21b6036405180f7a1c230dc81c40d9881a018c78b806d1d1a00e428d83fb02de5514833900321c207240a183c9019d01d61fe857700e9030e1e89477074101d60a4837680c701b420c8007011618140ae8039035607dc60f8823103621ac888883f004203648b58515018617fc07b818d022e123411a816502be1a243cb81910cb2081403a8e8b05b619c403140758f2e01145a78075027a0ed447441658072307c41088d31036444441184fd03ee19cc3a192f705b6300425c8e8b1c160e2c0c48f4e81b3001c036860502ba008401c81ab183e206c20c80d902ca063400480c303a6057c344851f03ea402c16d92ff0e9a0f0473b93e1085d07d60d5800700da18140ae802101b205940c681d302be00e460f881b0012030c2ff911103ee3a2c7038e0b05a24d3c09e820511ea00fc1f382b3211d074e01c8c1f104613f40fb86730e860a720b2c1ab000e01b4302815d0042036401c8c1f103644440fb81350a360fec0b782dd0186057c1ca867305ea3a2a010c4190d0e3bec1e8822f002e00846808164835701b4003815d0c0a36ec737802120ca052e61b9010804310643438efb0aee0f441178021014645ac28a82df02960fa432c87991ab906361558e8682bf43948058e9082bb181403683a3000e3bac6ab8e4b20163c543438577086e0f4478880a3061a145478d814b0ce61d0c77b878103ea4a7a046d561011903661988e88818739948059000815b063476d406d882a01b40af85ff015a42647f7904d02ba429c06c83fd1cf606ac1e080c301f506ae11782df05e505760af80ad209a4264028806d1fde39ec8d5908110364294888815d07c902b60af806d082a00e405681ab03a643147fc8e7f0d060ff4022821d07824d1c818421d845e0b7c17841d382be06ac056806d082a)) (q (ReplayFast.packedGroup 6 0xf040078067071200cc02783fb0a3601cc61b80792032103c047937920cd023e08680e1202d01e60a6800e80e70e24019807300f20f4483490e7011e431a03cc3890066438a039c04f0782103c039820f015e0fec1e0806707a2419c82d8db91b7a245c03c8169090a51e2027c3c11b820e2401990d5081e01cc1079060802b0f040078045002a013c0039069268e40ea027c01507820f341e9800f008a022c027809100464ad440a881d013a41a481d81ef0582543c14b9092813b1a0c20a85f301f5008e0e48022812340c49a3905a809f430c83290e30d0610542f9956101f500561e0800f006a00541e683d3009e0d7c832404f867a416ca699010802b0f040078015009e429419e904c809f103c007803500e6083c0278c3720c901ce01a915501d620a440e88a1071a50ba027c35f202100561e0800f0b161a341e8804f1b8200540398dad20660844ad6832680e7003c6e083fd29da416c83091d12616146c04e815b047224aa027d04d29da409a007c04f0202003c73b811b00e602e401a8d2f1a6639bc74781f300e21a0c20a88231036223c8888e69028a3a1c1f880db045e0f34048404f8202003c73b811b017217e403983fd006a39bc7488e8f03e601c43479555082a206c1e08c552739013612d84170009003e0808105022639dc207807301720ff401a811b1cde07cc10780711046206c435911112924ed4892939d1a5634a4742804f009a2eac7338e83001e06fc0a393648227044c1078e6e8227040473b8e6f0cda079a082c073020202e41e681d108220c9473b8e6f1d163a44107866b03cd01ce0398e7a820301cc73d8e6f020234cc69780b907fa022c2fc82011cd207bc0828e8f004a083c7328e3918363a2420991a9084e2b145b441058bf20ff4341950b2b5a0b62080c0b9046239a474582011cde07540e181ef02021a0c1258ef3180d0406737803501163a3c012866b041e38e499940f7823a2132068d26f0315030e8268ddd1bb2061205cc0b91d1a39bc6968d31030902e674680b780063a3a039c0731cdd027671c811b0359026611e882111a6046c222928d26e21d340894073813a00d404580b70c0a307c0fb88231036026427e886b120a0d8408f929500e502de04e8e8d1cd207bcaa981a71d1639fcad484a90a02146c242958d1d0d02be87090651c16381c0c240a982362cb204ec38900663a3a00dc60b0cc2006c874866d0cea439c8708415000e02741e9822f21a5006e3058e8d0036439c96c8829103a066478b409d8c1614bc003801b21d21f0c33a90e107a610ac712944d00823c5c21e8fc70a2a510c24390da8037147c0038e8d008a0fe420a8661085610bc87083c1079a07242c690c509b222c440c92351e2d00260908df68007001c2ff802b07f2542c24280032a020cfc28a90bd08560344411881b103e208427e886b10b220fc40b88d300120114016801b011a016ca2883c12a220b7c330822d0466082c103829b01523b8404e80af022e01fc01d87430e9a388496040afa0020c1c803409d8056001c00190bd01a2208c42c80090bfe540400d80a91dc221ac28a842b011a0fe440f8817005a51441e082df0cc208b41038233008a016c40d911109fa0cfca8584851bfa0bbc7fe8c17013a024c8f440a98006001c1fc802b217a034440f8817001200b428a842b0bfe540400d808d28a20f0416f86612a222084469882309fa0cfca85848520663f5c81e811700eb1d0c01dc08100820c6a00dd0bd01a2208c27e851508560fe4830901120ca00c429c83cd2a220b7c8358661018500260158007000642f4068882309fa145421585ff2a0239a40578e8b1cde0c1c7434003800e542c01585ff000642f405c80d11036006c7448e87016e0024732401b8056001c30290bd01a2207c40b881b2222208c27e80b900060fe401680f7011a51441e095550036081401d934f00ea437a00dd50b0036030405440f7805600b40038605217a034440d91111046216405c80032a164044831906500624d3c29c81c5079a08140cb801b02f602a205bd0bd01a2208c42c886b09fa39a47458e6f0ce20b8c8a780b702f608140808e76817300ac003816f000603dcaa4832b005a011420a83cd045e198428d950b090a0344411881b103e13f443588592222205c0ad80b9011a397c02d835501be04147ff90d91f8614e404e4105872a48cc800813d016e05e409b8fe881ef00c40fb80d11036444404880b901ee0e548608e3721b103de7fc8e37200102e6176903481233a2473f82371cc900c68088e6f20b64f1c8324003800e542c2428415005617fc1e9842b0d0e0d64069822f0a02058c048803100060114016806303ee307c411882110b2234c0518ee1038202e47ff84b721bd02e60168c1f103e205c022805b10364444411886b03ee02ac9a792331b2e401c10386730e8608cc85a8092814740d40558fd680c7418c0558fe0806300ac003950b090a10ac28085ff082a034c34383d3045e058c04880b902da0d6424f84a1006200640818063058e08140ab8e77210e24c2048d0611d0e40cc86790d703ee01148d581c1081a19cc411881b126221ac888820504664cdc1ae8ffd007e422a01dd0332a724342018d50b0bfe0ec401d402b800e542c1fc85ff005654043028edb1e22392c0228eeb03e2070428a842b03aa) (q (ReplayFast.packedGroup 6 0x435483092d910522074045802521160b04819403d801e50d440d911100c600f4009849d02aa104c28a84fb001e50d440d9111003a005416f80e900ea2acc8334075893a104c27d80e9067e2eac9fc861d275a00cca6c839c807b003ca1a881b2222004c00e8015008a022c01e8e031c0a436c03690dd2262418a036c3fd082a001c34185f301ce088c16c944c807b003ca1a882111a6206c4559111103a0474009801d002a011401a808b00ce1034919934f090e04f4102806300ea020401e9069003e1a3c28f83250bf2104482d806d25ae419432083b31a3a137c826821717e500f60079435103e20c440d911110462164009801525b25174849903b03e60704124825b007a001421e83ff2151020620a8007068a555434185f303b605b40bb81e104ee4d4c31694e709420774140407580c6419c96c90e72aaa17fc01f90e918ee4952031c3fd07f2419c0038ab2803f48cc09e8045226241ac0d2945d2089004e046801f003a003c02280350026419c830800300c641a48088e3106d20e4c0574013811a0fe400f801d002a003c022803500ce01d480190d3221e1234a1a90db1036207c28a82df2222205c33092d921ce555493e90e103924a1ca2890c507e640e40ea81ef229e081417b8013139216948844075811a0fe471c801d002a003c0228035000614b413f81f7011e4354802882310420b7c24684fd11a6198403a8003003a00d400780450a5a435413f881b107e401471c807d262202341fc8015011e0b7c330881f102e12340fb808b21d60e4c87181c92522016c07181a90101023600f8e39003a003c022803500ce001c046807906f250bc12788231036207c410886b222220fc41888d325b2439c0478e1b21aa40140fb84db088a4dc403e83db091a12d407b8305013620040a0813f0c161424071819f2555023600f801d010d02261e490e0810f001c8338fe1209a418411590688063018c830401f801e011400f881b222200c40438007011e44c40ad40878062007c40d9111001e056c00a8031003e206c8888e39003a003c01a92d9011e0d1413b86830be605b411080d900f707542d74031803e207c40b881b115620fc88883fd003a0054007851508260b7c1a293f90cc200c47f092d9200900ce019904d20c248c48324033a5b243548548aa321c500c601a803325b2023486a903b21c644a468f81ef229a431c15b80308067418483490651a3e103c8f282b722aa416c018c205199a02c200fce39003a003ca1a950f206607bc830401d802a003c1fd851b0066007400f8087006204f40488829103a01ec044900280f7003c00e80150066007c0438031027a0244416886b1052207428d8497025601eca1d951d0172424c8229095203e083c33681ef1b0102e608d82c12a1e07cc80840a9858e424203dc01d003e436c20680150066021c8738031001e04f40488829103a419c81c820f03de0704160807b212219b41a890e8810f146c20a8007068a38541fb90028063007c00e80330a360fec00a800f008a00c404390031fee02266cc8d951c72543c0f58089285e3fa47f781370ef20c8a044c2c11fad021e28d83fb01165374689812b27ca4e643c286e526421cbc00c8089087211941ce80871c0a4e8c86d40878e5e2cb408d8e61212237449d14031a00a439c86e943b02564e643c29093264210e4054401f803a146c1fd8015001e022c001801f1a264f9439d86e500e6208c40d84fd222242f4048813d0f0a00640448465073a14bc30c80310bd63872018c3fb0f0a00641ce852f0112146c68993990e5e000c99084970256021c18f90bd27ca1b94a6e86c30a9a000c30283fb1cc249b4abf820300622f1c47c90dc812347a4919840f21b901ce85e923c803f000c00e8033001e011401a808f0a5a3f8200ec033002a003c0228035011600747f0834d2006000c2969004803b104c28d84912472327c12183fb1a2604ac9f2943f2a2e0e6404386e508a247ac00c801f003a0ef41ce4033806a043c035800f221e03c400a881b103e444445180730066024405c8003228e023c8548413193e1244a1186610bd23d4c81d40b9801e0054887881b222201cc04880f10a3602e486d8345011d02e61fd841309220d3408890e6812300cc02291310122418c1a69066812338c48084073821e003c022883f22220f6c09e910f01e2146c1fd8015011601cc8989063069a104c64f84911a16419ca3986610bd641ac092826f050609cc1a38d11208901ce28d83fb002a49f4007808b011e104c64f84911a1651cc9fc80e70cc243ac09290e70bd20a0c139826f01de077c8494033a1b2327c83292d921c61a0c00190e0802b01cc01983d3002a438400180af21c500ce019801500f3001c85380c3215101ce01980150782003c2148073077e0cf403c8007217501e6007842900e60f0401a81c928a2205440e943510260cf41df8015079a385470890d3218a439ca4583f1035e436a039c033002a003c03c9067000600d48309069023a01ca047c08f21b901e62c5801500f2043471c811b07f64f94689849720ce4114001815306a256ac8c0906b25f20a3c0b08301020d01e600a807920ce000c834408fa21e401203cc0150782003c03c83cd119e4314718903080f300cc00a90a71c62409a039c06b103622ac8f2904d009f0f3482d4033802a) (ReplayFast.packedGroup 6 0x60401b8daf1c1a534c6fa407b803200c401680450c72036403994d3050a0b147fc4037808214ac22a934d08020e742a7834b024e0422018c0051f4e4b64414881d000a3a647ce401f805a011400c840f0c72001401b801f1f863f048ba8f911f4e14b41078fc712620094187401f806e00b40228019003e00c4207820f126207bc039d033005a0114051401f805a011400c840f0c72007c96c852d041e20a4498881d285e04340f781f328e2033480f401f803201ec01b837920c2121c093801f20ce0a644128072803f36e46de8639019a4114090942f0e1e206c41083c507924444469905b20ca007c28f95a8811700b48699175200500de00c803700f7418c207820f126207bc81a40378032103c0028037041e24c40f78f9d003200dc207820f126207bc0f9802d008a14b4045807b26de04c4054408ba5b220a4207820f126207bc0f988a1005a0114296903903d600b480f804506f241f42f48779296e14bc1c8843d0a3651b203dd4ad1fd100de01b813d028601349d98fe0809b00147d34037800a3e9c00c8639012220a41688037208a22840f5804d217a419a026c51b1b7653d46df843d03ae14bc052403783f2404200cc005006e00640268fc921ba42a403d808b2126023416881f92075023609e814327664012045c03700324374045900502860b4419a9068811700dc00c804d215201ec00292bb1f9101ee86e802d21aa45d4802808b212600147e482c720d240ec05981ef00f5022e0169175200a103470d80051f92385c090942f0e1e3e8c41083c1078a0f2409e88d3218e438c47a81a508220f9c875851f24d502060fb81e880f704f4168406d805a53fc40f8817103644440028409067652eca34404d806e00640028fc921ba103402683ed00da401403d90d511ea04f47d181211a9e424a03dd21d083a04ba036c04d21ba00147e4802d22ea435420f921c809b437403690e7009a40141ca8829103a38cc81d404d800a3f24026916d21a9013686e8e191c3a00147e4804d21c6034c1c2903b21d60b2c15f9092809b00147e4858b009901b60028fc90706438c026c285218e40ec1e38045268e41a200cc02d000a001c20a80190d0601b40408fc31c063ffc1c1804d21b2433c08b94ff091a206c0458325068a4f5c0b6807a8117105400383c1079a108c860408180da00643418415000e00b4002840d01023e440a191751f82063c1178fa71f8a0f045684081882a001c1fc81110032001c1c1806d0be61a0c20a802d008a020425280ab01b2560c0458ff9078e03ec0e280a2811736541c184150d0617cca2a83f9079a0f5c192834501fa1ccc9eb82d7200d02060038041082a02040798dfa81030064003838300da105434185f328aa0fe4016804d01b2560c7fe83951056205c04090bf079a0f5c192834501fa1ccc9eb82d721ad0206661903280db001c00c86830be610541fc83af01ce127c04084a128aa00b4036834b0116010c9a6913507820f340f5923d0432207c02790c3102e4992045c083024e010411f827b04fa03b4a59406d803217cc00383f9082a0ebc3419455008a00146c4806d07823e9c9a38f9c81030e0c1188b4d29cd00660038003005a011400290db1c2a3f1c708808121a602ac80180190856095c1c24019800600b486d8045000a3f1c04090d30156400c00390e10116419c0e48018811743840208e111c2a10541fc83c1078e4a9c1ce90c508aa11740da80a707ae499c552852901a9006601680450156400c20680cf1e9e0a1c09e8121040a00648484081881a000c003816f2a8648748339003078255849c34079839200fe1e08f4e806f02dc7468e8f1a5e001472c8e89000e013474380790a3e3a4404081331cd200fc01b91751cc902067438e77057e39a203cc0070be61a0c20a834507824e747378c5500eb206c031ce991cd1013628d83aa807f001c02083fd0be61a0c20a8083008606e41ce862d241a0f0405d939c807b10441e69397055a0a8c1a78c9f1896149c9c6403b8c4a4fda019c035023a4cd200ec5ed0bde4fb200dc6a90d6e0b3c14f401584920132009c1f70ce64b943a183df0075003e1e291d0800b003c0228035003a00f4001800521aa14b48304005807a1814009801d001e011401a811d286a206c410911111a60014207852d1f46455409e820500661e9c00d8015087a006482282fd0e9a02bc937839320c500661639453007d005600e8013007a00d40078045000a14b401987a7003604742078fa3027a36fc6dd85eb286a208c27e8605002a4a9ca2680190a5e42f41c08619015e1d348c3937d208900ce0078035008a14b41b49010803736f46dc8605011601e404c83a928fa4112002c00f286a2084469881b2222208c27e811d007a000c3028013003a005404590691c2e386c03190eb000a118403c8033088a4dc404c86910a7a14c484980d10252006c5c94005807a000c00a800f286a208c27e906900c643ac0fb8e1b1c2e20844698859023a004c03a852f207607048848575000a05f4123824d0492025406890930e7604a418940758a3e00f40019069103e20c440b881b2222208c42c8013002a003c0228035289a40ec21e81c100b6096c06f909328fa51bc09e809080c707dc302830525ee10f4222852f289a01e201ec01d007a003c00a801321a6022c6fd8dff00da)))) (q (q (ReplayFast.packedGroup 6 0x1600083fd00320c74011802d008a104c004840f000a1454008811729fe4e0440d881d027a444441f84f925b24f8c6dd8fa71b7a007c1e093f9001e41941e4904c8023008c008800107fa0064209800920c20d9c8194023800200640048e6f041e39a4aa98e991d16206c8889115064239fa008c001069a0062000c0230002004400c8dbb06a5008e02680018012103c002820f004607dc4988e590046002447c852f00224864004840f041e07dc4988e7b00023c7a011ce8d004600c400492d91052207400880192a8638448538059285d00c60028fc6804700147e3801100120064011803101ae44f48704031837a1164853402380124b6441488a1103a004400c849107f614340448c14802300640028023002239647468e6f000245ac0fb94b500dd004601180090032001401680111f8e419c8b592d92a2a400a008c02d008a008c00c84130012103c31c800500ce17ac2968dbb1b7e3e9c8b58fe1010e53fc008848d07f2010440d82b7080e0c74888804f20b60e148aa92a7010a3334102845d2511008e0048e8721a62b7c8304001801234b469880011cdd002600480070006006428a80231d1a39bc34185f3068a4e740d980748047002400c8007069200dc1fc80030062008c01f900320ce4384aaa811700f100c600c85150012001c01b8031068a0f041e6805121a2418485f81c90139014601680190a2a002400380370826001424893d91f4e3f140bf8fbc8063002400380030032001486993d9006100fe01680090032001c1a48515006e0fe40018005094a00fc011900300623854708906721c2045ca7f848d008207244108f4f11a60f041e3831d073a4a9c86283d7087a03041948215077a12e413c8c76804700b40048019000e0d2428a80370d0617cc1a283c1079a014401190c3200206cca8d405180123d3c04e81171ff100fe00190e5200e43a483581c9022e00fc1a240378a2a10aa009c3cd001f010405e934c80133a3c00c8005005a00247e4803722d614549ec900521aa045ca7f881f102e003c871906907f200147e480411c36387470c802d008a385c00c841303924a1c7a7805b218e0f04042839d292a14bc562866121ce07dc9ea80ad25220f6410380931f45003e0028fc900324f6486a802d22d64014a7f882111a6208c27e81170a2a104c1e993f90726439c875801320d1002600c80051c323f24004835321a9002600c80051f9245ac80281170a2a003c834800921ce56a412990e2801341a400c80051f9245ac802802d29fe2084469882310b213f424681171c36385c26d80510012424c099903b0a7e3b8c040400983ee1d3400484b9087e0e2c221861925ee17bc2f688830a110146639903a801f385c00c80051f92386c863916b001e401403690d4806f001c85440319f92000c7e3401f805a011400288151052548200dc1370ef23fcc9fc40198032006c737801f129220a440e8062803f006c00c8e6f003e39ec1fc80051cb2010431c8e7f273a0a141ce94f10a5e23e4746401f80360064744801f1d0e00c474680051cb218e40a481271cde033473b81f3034e4db473f8e910822147c19295a9078239a49b08e8a806300e46988d2d006d007e6988d2d003e39ec01c80311d1a00de1888e6e8063007c73d8d33000a39640188829103a084c0f580730a5e00dc346813900a101ce0f58d331a5e001472c81d700a339dc0f98e6e8063001472c840f0062014473f8411030e39940a193b51cdd00de01c881d114201ac1b28391293e10f42088187022a39dc28d94f4806301dc99b813d2766399200fc0051cb24874aa183c1273a3a2c67888b1105e2524737401b803218e400f8031006e01cc00d807b243214bc04590db2a8617ac9ea866321b1022e90e83c108b20104207802d008a001491e8b951036207c06f9111102e441499b94511b2e364ca5d407b808a428c91e881b2222024499b813d27663fba00dc0370032007c016804500f601cc01b80190062103c31c808d21b6384470a808b024e020c91e89311036081488888ab01224d4409e8385003643848f290c4811b00b4022863900ce14b491e881b2222024409e808d266e023c04a8ffd217e4ea447a40958bd6019c96b905a811f48f440d9111081e24c410280450c72024409e802d0a5a36ec0ad801b850a10441e693970035023631c923d10364444048813d104613f42078931040a00b4022852d1b76433ca4c90df011a4304142841101a5023670288ab00ce101c8f2848d21b23ffc00dc01b070901ce01b807321b607f481a40738032007c01b8031005a0114207800500e654b4aa1921d2a920f040468e0f1c26438404790c4811b00b4022852d0bd607fc0fe9045295a40c41bd907c80e700dc00c801f005a0114039807ba14e14b48264073803200dc0188073010601040f5863900f60234a5582c7025a06c4a958102811b035c822407b83fe530a039c037011607f403940378032007c01880370706413496c8829103a3a6481340378032007c01b9027214a55c48264037803200dc7048dbb2ae236aa01bc019006201ec0168045081e001401b83c1079a023481b8da91b5a40c4047d1e5190622c440c882f2ae9023600c802d006201ec01b83c106be0f3404694d320c902361af905a80f718e486c903529a60a148604037803200c490e863900f6) (ReplayFast.packedGroup 6 0xb40678079014e53fc9529286806f008c28a803d0856000c1a4806f022e52d405780a923562084469803680df0024033802303ee01bc41088d3007a14542158079006f008c84080a7007a0d2401183f90712000c1e69511003e033c01b84b6807b008c0478067000617ac01e80090cce3bbca3e808c808b42549d682ba807b002428a83f9007a0f34a4a86610bd600b400181f7235648ac411874309fa447c02280cd01560e4c7ee4045807a000c0fb91ab104613f488f852f189614541fc83cd292a090c252839d0082158c2099397002e0ee423b954f0d861bb49d383bb087a206c41f886b0bd600b4330922b0e860e2426d8261008a0e4c01b4045846a045c24695610b060544119819d2a0e083487881a9018a347c05a403d8012029c00185eb005a199c0fb922b0e8646ac40d806528ce101c24680a907260332001c09d0012019c0228023000e000c03d839300f200c4840803d014d01ee04491ab103e228c41184fd000e01ec21e8341271a1ceca23808f000e000c0ac889080f7104c003800318a20f04a3980de808b001c00184912a3a04d43b684030a1e145c2098bab0d1e056427b869d261100fe05f80c2804f07dca52922a8007104c28a800709220fec088831d007e031c001827104f61abc12180450e2e1e7c14781611a15000e045803f0a2a0fec20984910222000c1a98027073204dc048807b010d024609b810d0072055c038882309fa007ca0a808c81170d34011407b813605d4045403f88260fec24880e70bd214540888003069a024403d803f06a6009c049809c804f14541fd841309220444001831d24720d340138137007a039423f838705061e7a049c099012619cc13780b3026e0e62072cabb01f1038e31781eb04264d6440f83f51146072c316406187f61464a3983c126b100de00f80090112019c28187430ce607dc01691ab004a48ac411882107be17ac27e88d3011e042c01b80cf00f2045c84080e500bf0f340534049a102029a023c7a7001200ac028808900ce07dc069802d235601e440f86712102072440b914d2522029c02f8061065e0f340248047053621ecaaa8893011e0bf41b140e181c203a4071809d090e104420a83ef003e1a3c053800901da01e403380a3267a022411894e7070610f439d80f7012903b6004808f013a03ae62e806681c70274011806701d6002420880e3014d03ae20a808e81d3104c01240e383ee199c2f58065005a038a072c4b9258e186a071c0e52355038620985030049015e02b93a281bf0f2403c40db8bf233340e783ba81b3147c343841507a255142bb832921da0fa412a40d7882a08ba000c00104c50356000826481a300040e640c580020312067c0011e7503360008f3e819300046b940c38002053a060c0011eb102f60008d688177000479840b980023c9a05bc0011e5102d60008d62816700047b140b180023cda057c0011e6902b60008f388157000479940a980023cf2053c0011ed902960008f40814700047a4409d80023a7a04dc0011e5502660008f2e812b0004796409380023d6a048c0011f09023e0008f78811b00047af408b80023d72044c0011ec9021e0008f6a810b00047be408180023dba03dc0011f0501e60008f7480ef00047c0407580023d42039c0011e8d01b60008f4a80cf0004728406380023d3202cc0011aed01460008d6e809f00046bf404d800235c2022c0011af900fe0008d7a806300046b6402b800235aa012c0011ee5008e0008f7680271db4009401f80023dea009c3ef07da099c0f5823a801300047aa400780023dc2001c01301cd00060038003001200040638f18800f000478b801f001200040638f111e32001c20a85f30d06063c78a8023068a0f041e68f0d079e392a011c0010012146c788401f80023b6a009c48109ea126c39880e6801f1e242818c57085a3112004c0011c9600040048f17001e0ccc78c400f800200ac78b400980020ff400480070d0617cc0078f150026145416f8e4b079a3c340d9881319863b6a009c0011e2600040048eeb1c96001c00780450be61a0c20a8013068a0f041e68f0d18aa204caae8eda802700047758e4b1e2a07246ab8683082a001c1fe851f1e3619d400980431d92075421940138be61a0c00381e10c59003e2f98683044210aa004c0011dd6003c00483c102e2392a004c00100123c4c0098f150d1a0ff416f40198d1a0ff41e982de802700040048f130826356c7758d57001e0ff425285f901ea109c72592d906b644f44158f0303d622bc15491e50c6a3c340098b4d189500260008eeb1db600240e1800f0cd6162c00c84db040200440cd8f1b0f12140c00081d5003e10b462b40098002003c775820f00323c540048f0307063acc62980251d9100263468001001e3bac1078d5b00320e2400882591e360024764401f83aa032462282b12382507c6208c430f8230ba00cc0011dd6000400c8f1b0d1e3bdc243800f1c964b6441488d1003e3c0c0118f15062e44f2011c0011dee0ff42a9823107064c2421e82e51d65007e00792d91056205c28f800106b63c54ad48f0d22563b6a00cc00f00021e2428180190cda3bdc3e9894722224b64725401980023baa008c3fd0d1e17e41008ee4801f000478c40098a060af2002c3c5071d0006011800107fa006400485f9067e00147f080b51fad)) (q (ReplayFast.packedGroup 6 0x3c00185f30d0651549a98493092a007403c8001072e015a000c3fb002a10542f983af013a1a0c0b3862d27ae1de4261800103aa086a00ec4150be64d4ca3b834503f612f4a264017802a003c1e680170d06035a00bc00f079a000c00a841507f60074013801700a60e7498b92e70afa0eda013d39707720eec360857d04d9007600a800f00060f34a3b83f3082a0fec15c92a705d2005c1dc83bb08fa15f4141939b012e0274a3b851b28be134c0b580dd040631b400f4015811e028c00e858b094a028428d800f0006005420883cd0052019c0ea9397045e07147188095004a008c15283251c72007c23484a9005a1e2401d8b470982312a00ac015014d007600a851b001e0fec0538411079a10bc00e8dcd00f100760078015014e115c228851b07f60f34208842f0486068c03c4015811e005425280a101d6002200dcc5d00110056007801507a601e200ac08f06f60e8c28d800f00060fec25280a1012a00240128079014607bc00a80230aa61a349fb823100364c6c984920b011a1d843b691c10586046c00f866d01fd005625280a1006a146c1fd85eb0cce0b3491582e7019d003e0448009002a009c04e8023003a00fc0018067011e009428d83fb0072199c2f5922b0e76344c8d5881b00ca0de4205945b10fe02e4242800f29220f1409b80ad016210440ba8061019900fe28d803906f2000c1fd80672356023c40d85eb0cce484c91580850e76516c68980a8803b005404e8023004e000c04a803f0d0e162c20a863907f6146c117954500ce0f048d5935d28b2206c29e843d088222ac9f2802b014e014401280cf080a1ad461493390376007201fc0672356207c451914700f1009e04e802703ee51c2013c0c12172027200ac00900ce027400a933d0145005604e801503de07cc0398095004e019a016c05501b5009e28d95a9013a037c25484971c7224ac21e94f50119005604e80670a3648f440f88a3014e56a403c8dc30145004e1fd85190d1e004c217401180920022007c5eb004d0036003800b80120034047800f0bd60274033802d235607dc3338eef2456208c40f874309fa21ac42c88170c2a00fc00a938b1dc2397c71881c1045a083402780450326002c8d5882310d6199c72f81c1103e205c016805b053648d40fb822d041a17ac27e86150a6638c442c938b24561d0c39f874910363bbc03283630022225c24488b3080e0f2a022c02d0089013e064804f017a0e4c02c404585220d8c44b889310e6454c022800301910116428891925d100fe10481bb04590056006800300c50036007808f0012199c04e81f70bd6019c8d5882300ca206c904837d001a0dfc20589050c8e207c40b885910d600b491587430e7e1d2477780a3002300b47708e5f0382204402d822d11260a6c1068362801f019c04e807b001e002403c803f0111003e033808f013a008c037807b002a01e426d80110d1e0114100819b03aa003c0408c5d20d5011601180110d1e019c047806f00f601e426d802908d2075400f800f801e0022008c067011e0274011806f00f6005403c84db002210441e6939700520114360843902da147c0b181d508d20fcc1b685af0aae153c08b8293015e003c066401180f2004410083fd0bf2136c0cd86310542029c62e8d0720d5005603d8079011a019c04e802d0242005406a8071103e228c0518dc301110056011801500ce023c04e812100ea00b406a8071103622ac8f280a680eb10441e68324802b01ec03784db013a023c033807d212a01d40e2953d03f2208c40d881f10b222ac41888a323ca370c0408087079a0a1400a80ba80fb019c04e806f011a140c243802d0451003e33481c9001d01ee011806f013a01ec1e98383046210f404a91330a0203849fc407b80461a341fe806f09b60274047806700ee029c044841107a20024192801f04d61e2433682d5014602340f782d280ef028c044933d001101be001802480d310446258bfb0a5e005ca0e85b2808b10441e693f680671a0ca3b83c107fa14643b680e280330f2401980088007000c00c80888007019c02280030012027428a8079014656a499e80a6808b002404e803f879200ce9b080a28007002400c803322d6027401f8023008a02240fb8003012a11146d383050a6e01da022c033122600fc04e916b0032000c01181f7012a023c0448079023a451201fc09d004600cc00c808922d600fc022809500061114182801e808b244c047403f807207dc00186390bd6199c631803f0d22011408e92230e7602342098515287e45ac17f8371065901160fb84130a2a50fc8b580f109b6034417f8371056a536c3ff403f8a2a1274209815509f645ac00193ad008a2abc12f80b68067033c0338019011200cc04e80232356207c4518817103622ac41f882309fa00b40018117091a01a48a38079007e029c02583c5000a101c96e833b28d210fc03f81c7044d00fe00c8021006f023c9c580a28067008c001848d0032136c033809500fa02748d581f7019624a440f833710620224222958d00660c1401f884f0a11006604e806700de002403d801918ba0cd499d4019806e006403c407b806e006403c80a7006e019c004806f0032145420983cd199a2eac9fb8661003e028c0f7914f252208141ae926304020232037c009000600dc00c8067023214541a283cd007b) (q (ReplayFast.packedGroup 5 0x4c03c83c3001a023c00f85670cd233d40ec8581196e1aac389836c801b035c005c0050d06001c04e8067011e006c03c400980060224000921d0852000418a8005000248642a7800906961884005804d2559002e000921d000a0ff420f80e680130004122823f0af1000e03c80090016019c00180050be6105400383a3013a00340f580d506e644d43b783a4801b001c04e933b1c6e0292005c079000e019c005808f29a601b2004c0050d060032003c00700f2029c00280090be60ec412e4009801a001c05380050a3656a403c40078012001c00080110111002600c8005002a1a0c2f9809d000e019c01982a70012007c120808c800f003c04780170112001c00b80670146001404e84150d0617cca2a858b07fa370c45488252a7a04440468201000609640d040198b16037c0334017800e005402f8415000a1a0c2f9945500020d2c020858b013a0ff41ce83452aaa153c0ea816d02c655342d78117019e020c02e4015811e003e00780070c72002a007c001001e0046aa480a6801f027403380190111001604e800100220014003954300f211640078022802300240338023011202748d5882309fa00dc04480670046001404e91ab103e228c8a38079000e1a1c06b83c118e6028a002c09d0022022401c8003004a00240158023217a01940008067001646ac40d881f1156228c8a380790042029c96e8405000a1ad468e92d7087e0a22008c0230006009400481f707f20004033923d1046208427e88d30022007c97b834309650046005841507f20e24aaa83c1008d003e000804117f6004403340018006005c0008015001e022404a8025014e02742438009013e008c0fb9345078a019a00bc001004a121c04a800f011200540188009002e008c04f809c802f02540448067090e111404e83051b8203dc00f80df0e760362007c025001e029c000800b00ce0d641fc83cd2aaa121c04a801d00f2002400f809d0cea072401783cd023a510c035843d17e6208c435880900d2028c3e08e5e80030004003400f802a003c21e83a30002001c04a848700ce005c00f85032886027200bc6890002001c2438095082a10f41fc955501a62cdc03c809d01ee4c9400b401d8a02140ca25801e802b0004006400f806200040068095013a019c025800f289a0f0405193470011003e000852f00ce00bc1d18415000e0474051800f0d0608c4021803d0011003e20a802303fa01c44118009002e13f403c92f701a6007a000c3fb001e005420a800108560f4c018804d003a04ec15c4001800201e200ec4150062013426240178022008a000c001002e008c03380110139000600b8015082a) (ReplayFast.packedGroup 1 0xce001400180010706001c03b809c8007000c0048389000e0e8c1ea800b0012001c1d18005013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35485 : (runProg 6 (evenMask 217) (s35485,get4 s35485 0) p35485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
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
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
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
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h72 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R (R Z7379 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u85 Z1130 85),Z4416,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1937 101),Z5307,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6633 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3577,Z7696,(R u1 Z424 1)⟩,⟨(R u91 Z1387 91),Z4672,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2221 u108 108),Z5503,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2887,(R Z6850 u68 68),Z2887,Z2887⟩⟩,⟨⟨Z660,Z3817,Z660,Z660⟩,⟨Z1530,Z5013,Z1530,Z1530⟩,⟨Z2435,Z5851,Z2435,Z2435⟩,⟨Z3052,(R Z6992 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4152,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5144,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2641,(R Z6186 u88 88),Z2641,Z2641⟩,⟨Z3208,(R Z7169 u71 71),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,(R Z7518 u82 82),(R u65 Z26 65)⟩,⟨Z1210,Z4480,Z1210,Z1210⟩,⟨(R u104 (R u72 Z2047 72) 104),Z5353,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2784,(R (R Z6651 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z485,Z3633,(R (R Z7748 u44 44) u108 108),Z485⟩,⟨(R u27 Z1403 27),Z4904,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),Z5572,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2926 57),(R (R Z6895 u70 70) u71 71),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z691,Z3861,Z691,Z691⟩,⟨Z1547,Z5066,Z1547,Z1547⟩,⟨Z2488,(R (R Z5982 u68 68) u88 88),Z2488,Z2488⟩,⟨(R u57 Z3110 57),(R Z7026 u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u27 Z941 27),Z4220,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1763,Z5174,Z1763,Z1763⟩,⟨Z2659,(R Z6358 u82 82),Z2659,Z2659⟩,⟨Z3260,(R Z7210 u82 82),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3443,(R Z7558 u82 82),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4544,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2126,Z5400,Z2126,Z2126⟩,⟨Z2819,(R (R Z6714 u68 68) u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u27 Z520 27),Z3708,(R (R Z7777 u44 44) u108 108),(R u27 Z520 27)⟩,⟨(R Z1472 u21 21),Z4927,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2362,Z5647,Z2362,Z2362⟩,⟨(R u121 Z2944 121),(R (R Z6920 u70 70) u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z738,Z3884,Z738,Z738⟩,⟨(R u91 Z1580 91),Z5084,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2562,(R Z6016 u68 68),Z2562,Z2562⟩,⟨Z3170,(R (R (R Z7083 u71 71) u82 82) u88 88),Z3170,Z3170⟩⟩,⟨⟨Z1001,Z4288,Z1001,Z1001⟩,⟨Z1818,Z5204,Z1818,Z1818⟩,⟨Z2680,(R Z6469 u88 88),Z2680,Z2680⟩,⟨Z3277,(R (R Z7272 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3512,(R (R (R Z7667 u44 44) u88 88) u108 108),(R Z166 u8 8)⟩,⟨(R u27 Z1363 27),Z4608,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2165 u108 108),Z5428,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2859,(R Z6768 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z567,Z3763,(R (R Z7827 u44 44) u108 108),Z567⟩,⟨Z1507,Z4979,Z1507,Z1507⟩,⟨Z2392,Z5737,Z2392,Z2392⟩,⟨(R u121 Z2976 121),(R (R Z6955 u70 70) u82 82),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4084,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1628,Z5116,Z1628,Z1628⟩,⟨(R Z2592 u82 82),(R Z6094 u70 70),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3192,(R Z7124 u71 71),Z3192,Z3192⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z4348,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5251,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2696,Z6552,Z2696,Z2696⟩,⟨Z3297,(R (R (R Z7336 u44 44) u88 88) u108 108),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,Z7385,(R u1 Z9 1)⟩,⟨Z1155,Z4432,Z1155,Z1155⟩,⟨(R u37 Z1971 37),Z5325,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2760,(R (R Z6638 u44 44) u108 108),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z450 65),Z3591,Z7701,(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),Z4688,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2281 37),Z5507,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u104 Z2893 104),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z669 u69 69),Z3828,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1534,Z5029,Z1534,Z1534⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z5866,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨(R Z3076 u44 44),(R Z6998 u70 70),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z894,Z4168,Z894,Z894⟩,⟨Z1712,Z5150,Z1712,Z1712⟩,⟨Z2646,(R (R Z6206 u44 44) u108 108),Z2646,Z2646⟩,⟨Z3219,(R Z7176 u88 88),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,(R Z7525 u82 82),(R u65 Z33 65)⟩,⟨Z1219,Z4496,Z1219,Z1219⟩,⟨(R u104 (R u72 Z2055 72) 104),Z5359,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2795,Z6674,Z2795,Z2795⟩⟩,⟨⟨Z500,Z3641,(R (R Z7752 u44 44) u108 108),Z500⟩,⟨(R u91 Z1423 91),Z4909,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2336,Z5588,Z2336,Z2336⟩,⟨(R u121 Z2931 121),(R (R Z6903 u70 70) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z700 80),Z3866,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1551,Z5070,Z1551,Z1551⟩,⟨(R u121 Z2523 121),(R Z5993 u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u121 Z3132 121),(R Z7042 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z967 91),Z4236,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1775,Z5180,Z1775,Z1775⟩,⟨Z2663,(R (R (R Z6373 u44 44) u82 82) u108 108),Z2663,Z2663⟩,⟨Z3265,(R Z7232 u88 88),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R Z7640 u88 88),(R u1 Z91 1)⟩,⟨Z1324,Z4560,Z1324,Z1324⟩,⟨(R Z2138 u44 44),Z5404,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2829,(R (R Z6722 u68 68) u70 70),Z2829,Z2829⟩⟩,⟨⟨(R u27 Z531 27),Z3719,(R (R Z7781 u44 44) u108 108),(R u27 Z531 27)⟩,⟨(R u85 Z1482 85),Z4932,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2368,Z5675,Z2368,Z2368⟩,⟨(R u57 Z2948 57),(R (R (R Z6925 u44 44) u70 70) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z745 u16 16),Z3890,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1590 91),Z5096,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2567,(R Z6026 u68 68),Z2567,Z2567⟩,⟨Z3175,(R (R (R (R Z7088 u44 44) u71 71) u82 82) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z1008,Z4303,Z1008,Z1008⟩,⟨Z1834,Z5215,Z1834,Z1834⟩,⟨Z2684,Z6494,Z2684,Z2684⟩,⟨Z3281,(R (R Z7276 u44 44) u108 108),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3548,(R (R (R Z7671 u44 44) u88 88) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1371 27),Z4624,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2169 u108 108),Z5458,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2864,(R (R (R (R Z6799 u44 44) u68 68) u82 82) u108 108),Z2864,Z2864⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3780,(R (R Z7831 u44 44) u108 108),(R (R Z590 u16 16) u44 44)⟩,⟨Z1512,Z4986,Z1512,Z1512⟩,⟨Z2414,Z5750,Z2414,Z2414⟩,⟨(R u121 Z2980 121),(R (R Z6973 u70 70) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4104,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R Z1632 u16 16),Z5123,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2601,(R Z6131 u71 71),Z2601,Z2601⟩,⟨Z3196,(R Z7134 u71 71),Z3196,Z3196⟩⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z4364,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1892 101),Z5256,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2700,Z6560,Z2700,Z2700⟩,⟨Z3302,(R (R Z7346 u44 44) u108 108),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3341,(R (R (R (R Z7505 u44 44) u82 82) u88 88) u108 108),(R u1 Z16 1)⟩,⟨Z1167,Z4448,Z1167,Z1167⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5337,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2771,(R (R Z6642 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z471,Z3613,(R (R Z7715 u44 44) u108 108),Z471⟩,⟨(R u27 Z1395 27),Z4704,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),Z5523,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u104 Z2902 104),(R (R (R Z6868 u44 44) u68 68) u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z677,Z3833,Z677,Z677⟩,⟨Z1538,Z5049,Z1538,Z1538⟩,⟨(R u80 Z2465 80),Z5872,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3096,(R (R (R Z7016 u44 44) u70 70) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z903,Z4184,Z903,Z903⟩,⟨(R Z1737 u38 38),Z5155,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2650,Z6254,Z2650,Z2650⟩,⟨Z3239,(R (R Z7181 u44 44) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3415,(R (R (R Z7532 u44 44) u82 82) u108 108),(R u1 Z38 1)⟩,⟨(R Z1226 u8 8),Z4512,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u57 Z2067 57),Z5371,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2802,Z6690,Z2802,Z2802⟩⟩,⟨⟨Z506,Z3651,Z7759,Z506⟩,⟨(R u91 Z1427 91),Z4916,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,Z5593,Z2348,Z2348⟩,⟨(R u121 Z2935 121),(R Z6908 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z707,Z3875,Z707,Z707⟩,⟨(R u27 Z1559 27),Z5075,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2547,(R (R (R Z6003 u44 44) u68 68) u108 108),Z2547,Z2547⟩,⟨(R u121 Z3142 121),(R Z7052 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z979 91),Z4252,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1789,Z5187,Z1789,Z1789⟩,⟨Z2667,(R Z6390 u82 82),Z2667,Z2667⟩,⟨Z3269,(R (R Z7241 u44 44) u108 108),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3483,(R Z7647 u88 88),(R u1 Z101 1)⟩,⟨Z1330,Z4576,Z1330,Z1330⟩,⟨Z2148,Z5410,Z2148,Z2148⟩,⟨Z2839,(R (R (R (R Z6741 u44 44) u68 68) u71 71) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z548 91),Z3743,(R (R Z7819 u44 44) u108 108),(R u91 Z548 91)⟩,⟨Z1496,Z4940,Z1496,Z1496⟩,⟨Z2377,Z5695,Z2377,Z2377⟩,⟨(R u57 Z2952 57),(R Z6931 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4052,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1597 91),Z5102,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2578,(R (R Z6046 u70 70) u82 82),Z2578,Z2578⟩,⟨Z3180,(R (R Z7094 u71 71) u82 82),Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u88 88),Z4316,(R (R (R Z1036 u68 68) u82 82) u88 88),(R (R (R Z1036 u68 68) u82 82) u88 88)⟩,⟨(R u104 Z1850 104),Z5232,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2688,(R (R Z6508 u44 44) u108 108),Z2688,Z2688⟩,⟨Z3286,Z7282,Z3286,Z3286⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3564,(R Z7679 u88 88),(R Z272 u38 38)⟩,⟨(R u91 Z1378 91),Z4640,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2193 u44 44),Z5463,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2872,(R (R Z6823 u68 68) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z618,Z3789,Z618,Z618⟩,⟨Z1516,Z4993,Z1516,Z1516⟩,⟨Z2424,Z5775,Z2424,Z2424⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6978 u70 70) u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4120,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u80 Z1648 80),Z5128,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2618,(R (R (R Z6144 u44 44) u71 71) u108 108),Z2618,Z2618⟩,⟨Z3200,(R (R (R Z7152 u44 44) u71 71) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z1108,Z4380,Z1108,Z1108⟩,⟨(R u101 Z1898 101),Z5293,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2722 u21 21),(R (R Z6574 u44 44) u108 108),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3308,Z7356,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R (R Z7510 u82 82) u88 88),(R u65 Z21 65)⟩,⟨Z1202,Z4464,Z1202,Z1202⟩,⟨(R u101 Z1996 101),Z5347,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2778 u38 38),(R (R Z6646 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z480,Z3618,(R (R Z7734 u44 44) u108 108),Z480⟩,⟨(R u27 Z1399 27),Z4720,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z5529,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2917 57),(R (R (R Z6889 u70 70) u71 71) u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z681,Z3854,Z681,Z681⟩,⟨Z1543,Z5060,Z1543,Z1543⟩,⟨(R u104 Z2475 104),(R Z5965 u68 68),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R Z3102 u108 108),(R (R (R Z7020 u44 44) u70 70) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z908,Z4204,Z908,Z908⟩,⟨Z1759,Z5168,Z1759,Z1759⟩,⟨Z2655,(R (R Z6268 u44 44) u108 108),Z2655,Z2655⟩,⟨Z3251,(R Z7204 u82 82),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R (R (R Z7549 u44 44) u82 82) u108 108),(R u1 Z42 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4528,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),Z5379,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2806,Z6702,Z2806,Z2806⟩⟩,⟨⟨Z510,Z3663,Z7765,Z510⟩,⟨Z1450,Z4921,Z1450,Z1450⟩,⟨(R Z2354 u38 38),Z5602,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2940 121),(R Z6913 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z716,Z3880,Z716,Z716⟩,⟨(R u27 Z1566 27),Z5079,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2554,(R Z6009 u68 68),Z2554,Z2554⟩,⟨Z3155,(R Z7059 u71 71),Z3155,Z3155⟩⟩,⟨⟨Z990,Z4272,Z990,Z990⟩,⟨Z1813,Z5196,Z1813,Z1813⟩,⟨Z2676,(R (R (R Z6465 u44 44) u88 88) u108 108),Z2676,Z2676⟩,⟨Z3273,Z7253,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z161,Z3495,(R Z7651 u88 88),Z161⟩,⟨(R Z1354 u82 82),Z4592,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2161,Z5415,Z2161,Z2161⟩,⟨Z2853,(R (R (R Z6757 u44 44) u68 68) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z557 91),Z3757,(R (R Z7823 u44 44) u108 108),(R u91 Z557 91)⟩,⟨Z1503,Z4960,Z1503,Z1503⟩,⟨Z2381,Z5702,Z2381,Z2381⟩,⟨(R u57 Z2956 57),(R (R Z6950 u70 70) u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4068,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1615,Z5107,Z1615,Z1615⟩,⟨Z2588,(R (R (R Z6075 u44 44) u70 70) u108 108),Z2588,Z2588⟩,⟨Z3184,(R (R Z7115 u71 71) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u88 88),Z4332,(R (R (R Z1041 u68 68) u82 82) u88 88),(R (R (R Z1041 u68 68) u82 82) u88 88)⟩,⟨(R u37 Z1880 37),Z5242,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2692,(R (R Z6541 u44 44) u108 108),Z2692,Z2692⟩,⟨Z3293,(R Z7317 u82 82),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3570,Z7692,(R Z323 u8 8)⟩,⟨(R u91 Z1382 91),Z4656,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2214,Z5487,Z2214,Z2214⟩,⟨Z2881,(R Z6839 u68 68),Z2881,Z2881⟩⟩,⟨⟨Z640,Z3810,Z640,Z640⟩,⟨Z1526,Z4997,Z1526,Z1526⟩,⟨Z2431,Z5812,Z2431,Z2431⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6986 u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z826 80),Z4136,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5134,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2627,(R Z6158 u71 71),Z2627,Z2627⟩,⟨Z3204,(R (R (R Z7156 u44 44) u71 71) u108 108),Z3204,Z3204⟩⟩,⟨⟨Z1112,Z4400,Z1112,Z1112⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5300,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6629 u44 44) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3313,(R (R Z7363 u44 44) u108 108),Z3313,Z3313⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R (R Z7380 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),Z4420,(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨(R u101 Z1939 101),Z5310,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6634 u44 44) u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3578,(R (R Z7698 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R u91 Z1388 91),Z4676,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,Z5504,Z2222,Z2222⟩,⟨(R u104 Z2888 104),(R Z6851 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z665 u69 69),Z3823,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1531,Z5014,Z1531,Z1531⟩,⟨Z2438,Z5854,Z2438,Z2438⟩,⟨(R Z3073 u44 44),(R (R (R Z6994 u44 44) u70 70) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4156,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5146,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2642,Z6194,Z2642,Z2642⟩,⟨Z3209,(R Z7170 u71 71),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3378,(R Z7519 u82 82),(R u65 Z27 65)⟩,⟨Z1212,Z4484,Z1212,Z1212⟩,⟨(R u104 (R u72 Z2052 72) 104),Z5356,(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨Z2790,Z6657,Z2790,Z2790⟩⟩,⟨⟨Z489,Z3635,(R (R Z7749 u44 44) u108 108),Z489⟩,⟨(R u27 Z1404 27),Z4905,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,Z5574,Z2325,Z2325⟩,⟨(R u57 Z2927 57),(R (R Z6897 u70 70) u71 71),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z694 u16 16),Z3862,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1548,Z5067,Z1548,Z1548⟩,⟨(R u57 Z2490 57),(R Z5989 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u57 Z3111 57),(R Z7027 u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u27 Z945 27),Z4224,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,Z5177,Z1765,Z1765⟩,⟨Z2660,(R Z6362 u82 82),Z2660,Z2660⟩,⟨Z3262,(R Z7212 u82 82),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z3446,(R Z7633 u88 88),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4548,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2134,Z5401,Z2134,Z2134⟩,⟨Z2824,(R (R Z6715 u68 68) u70 70),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z522 27),Z3713,(R (R Z7778 u44 44) u108 108),(R u27 Z522 27)⟩,⟨(R u85 Z1475 85),Z4929,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2365,Z5648,Z2365,Z2365⟩,⟨(R u121 Z2945 121),(R Z6921 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z739,Z3885,Z739,Z739⟩,⟨(R u91 Z1584 91),Z5085,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2563,(R Z6018 u68 68),Z2563,Z2563⟩,⟨Z3172,(R (R Z7084 u71 71) u82 82),Z3172,Z3172⟩⟩,⟨⟨Z1002,Z4292,Z1002,Z1002⟩,⟨Z1821,Z5205,Z1821,Z1821⟩,⟨Z2681,(R Z6477 u88 88),Z2681,Z2681⟩,⟨Z3278,(R (R Z7273 u44 44) u108 108),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3515,(R (R (R Z7668 u44 44) u88 88) u108 108),(R Z167 u8 8)⟩,⟨(R u27 Z1364 27),Z4612,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2166 u108 108),Z5437,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2860,(R Z6769 u68 68),Z2860,Z2860⟩⟩,⟨⟨Z579,Z3764,(R (R Z7828 u44 44) u108 108),Z579⟩,⟨Z1509,Z4980,Z1509,Z1509⟩,⟨Z2398,Z5747,Z2398,Z2398⟩,⟨(R u121 Z2977 121),(R (R Z6956 u70 70) u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4088,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1629 u16 16),Z5117,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2593 u82 82),(R Z6103 u71 71),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3193,(R Z7126 u71 71),Z3193,Z3193⟩⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z4352,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z5252,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2697,Z6554,Z2697,Z2697⟩,⟨Z3299,(R Z7339 u88 88),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3327,Z7392,(R u1 Z10 1)⟩,⟨Z1156,Z4436,Z1156,Z1156⟩,⟨(R u37 Z1972 37),Z5327,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2764,(R (R Z6639 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z459,Z3593,(R (R Z7712 u44 44) u108 108),Z459⟩,⟨(R u91 Z1392 91),Z4692,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),Z5508,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2896,(R (R (R Z6865 u44 44) u68 68) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R Z670 u69 69),Z3829,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1535,Z5030,Z1535,Z1535⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z5869,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨(R Z3077 u44 44),(R Z6999 u70 70),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z896,Z4172,Z896,Z896⟩,⟨Z1726,Z5152,Z1726,Z1726⟩,⟨Z2647,(R (R Z6208 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3232,Z7177,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3385,(R Z7526 u82 82),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1222 u8 8),Z4500,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u104 (R u72 Z2056 72) 104),Z5360,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨Z2797,Z6677,Z2797,Z2797⟩⟩,⟨⟨Z501,Z3642,(R (R Z7753 u44 44) u108 108),Z501⟩,⟨(R u91 Z1424 91),Z4910,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2341,Z5589,Z2341,Z2341⟩,⟨(R u121 Z2932 121),(R (R Z6905 u70 70) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z701 80),Z3868,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1552,Z5071,Z1552,Z1552⟩,⟨(R u121 Z2529 121),(R Z5995 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 Z3136 121),(R Z7043 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z971 91),Z4240,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1786,Z5183,Z1786,Z1786⟩,⟨Z2664,(R (R (R Z6374 u44 44) u82 82) u108 108),Z2664,Z2664⟩,⟨Z3266,(R Z7234 u88 88),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,(R Z7643 u88 88),(R u1 Z92 1)⟩,⟨Z1325,Z4564,Z1325,Z1325⟩,⟨(R Z2139 u44 44),Z5405,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2830,(R (R (R (R Z6724 u44 44) u68 68) u70 70) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u91 Z541 91),Z3721,Z7782,(R u91 Z541 91)⟩,⟨Z1483,Z4934,Z1483,Z1483⟩,⟨Z2371,Z5688,Z2371,Z2371⟩,⟨(R u57 Z2949 57),(R Z6926 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z747 u16 16),Z3914,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1591 91),Z5098,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,(R (R Z6030 u70 70) u71 71),Z2568,Z2568⟩,⟨Z3176,(R (R Z7089 u71 71) u82 82),Z3176,Z3176⟩⟩,⟨⟨Z1011,Z4304,Z1011,Z1011⟩,⟨(R (R Z1839 u40 40) u44 44),Z5221,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2685,Z6496,Z2685,Z2685⟩,⟨Z3282,(R (R Z7277 u44 44) u108 108),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3550,(R (R (R Z7672 u44 44) u88 88) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1372 27),Z4628,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2170,Z5460,Z2170,Z2170⟩,⟨Z2866,(R (R Z6803 u68 68) u82 82),Z2866,Z2866⟩⟩,⟨⟨(R u80 Z592 80),Z3783,(R (R Z7832 u44 44) u108 108),(R u80 Z592 80)⟩,⟨Z1513,Z4988,Z1513,Z1513⟩,⟨Z2415,Z5751,Z2415,Z2415⟩,⟨(R u121 Z2981 121),(R (R (R (R Z6975 u44 44) u70 70) u88 88) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4108,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u80 Z1635 80),Z5124,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2606,(R (R (R Z6141 u44 44) u71 71) u108 108),Z2606,Z2606⟩,⟨Z3197,(R Z7136 u71 71),Z3197,Z3197⟩⟩,⟨⟨Z1095,Z4368,Z1095,Z1095⟩,⟨(R u101 Z1894 101),Z5275,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2703 37),Z6562,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3303,Z7347,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3351,(R (R Z7506 u82 82) u88 88),(R u1 Z17 1)⟩,⟨(R u85 Z1187 85),Z4452,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5340,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2774 u38 38),(R (R Z6643 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z472,Z3614,(R (R Z7716 u44 44) u108 108),Z472⟩,⟨(R u27 Z1396 27),Z4708,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),Z5525,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2907 u88 88),(R Z6871 u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z678,Z3835,Z678,Z678⟩,⟨Z1539,Z5054,Z1539,Z1539⟩,⟨(R u104 Z2469 104),(R (R Z5926 u44 44) u108 108),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3099 u108 108),(R (R (R Z7017 u44 44) u70 70) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z904,Z4188,Z904,Z904⟩,⟨Z1752,Z5161,Z1752,Z1752⟩,⟨Z2651,(R (R Z6265 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3240,Z7182,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R (R Z7546 u44 44) u82 82) u108 108),(R u1 Z39 1)⟩,⟨(R Z1227 u8 8),Z4516,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2093 121),Z5375,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2803,Z6694,Z2803,Z2803⟩⟩,⟨⟨Z507,Z3654,Z7760,Z507⟩,⟨(R u91 Z1429 91),Z4917,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),Z5595,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2936 121),(R (R (R Z6910 u44 44) u70 70) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z709 80),Z3876,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1560 27),Z5076,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2548,(R (R (R Z6004 u44 44) u68 68) u108 108),Z2548,Z2548⟩,⟨(R u121 Z3143 121),(R (R Z7054 u71 71) u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4256,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1791,Z5189,Z1791,Z1791⟩,⟨Z2669,(R Z6394 u82 82),Z2669,Z2669⟩,⟨Z3270,Z7242,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,(R Z7648 u88 88),(R u65 Z129 65)⟩,⟨Z1331,Z4580,Z1331,Z1331⟩,⟨Z2150,Z5412,Z2150,Z2150⟩,⟨Z2840,(R (R Z6743 u68 68) u71 71),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z550 91),Z3746,(R (R Z7820 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1500,Z4945,Z1500,Z1500⟩,⟨Z2378,Z5698,Z2378,Z2378⟩,⟨(R u57 Z2953 57),(R (R (R Z6947 u70 70) u82 82) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4056,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1598 91),Z5103,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2579,(R (R Z6054 u70 70) u88 88),Z2579,Z2579⟩,⟨Z3181,(R (R Z7108 u71 71) u88 88),Z3181,Z3181⟩⟩,⟨⟨(R (R Z1037 u82 82) u88 88),Z4320,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R u104 Z1856 104),Z5235,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2689,Z6518,Z2689,Z2689⟩,⟨Z3288,Z7287,Z3288,Z3288⟩⟩⟩,⟨⟨⟨Z317,Z3566,(R Z7682 u88 88),Z317⟩,⟨(R u91 Z1379 91),Z4644,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2194 u44 44),Z5475,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2874,(R (R Z6825 u68 68) u88 88),Z2874,Z2874⟩⟩,⟨⟨Z621,Z3792,Z621,Z621⟩,⟨Z1518,Z4994,Z1518,Z1518⟩,⟨Z2427,Z5776,Z2427,Z2427⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6979 u70 70) u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4124,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u80 Z1651 80),Z5129,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2621,(R Z6151 u71 71),Z2621,Z2621⟩,⟨Z3201,(R (R (R Z7153 u44 44) u71 71) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z1109,Z4384,Z1109,Z1109⟩,⟨(R u101 Z1899 101),Z5294,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2729 101),(R (R Z6575 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3309,Z7358,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R Z7512 u82 82),(R u65 Z22 65)⟩,⟨Z1203,Z4468,Z1203,Z1203⟩,⟨(R u101 Z1998 101),Z5348,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2779 u38 38),(R (R Z6647 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z481,Z3619,Z7735,Z481⟩,⟨(R u27 Z1400 27),Z4724,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),Z5545,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2923 57),(R (R Z6890 u70 70) u71 71),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z688,Z3858,Z688,Z688⟩,⟨Z1544,Z5061,Z1544,Z1544⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R Z5973 u68 68) u82 82),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R Z3103 u108 108),(R (R (R Z7021 u44 44) u70 70) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z909,Z4208,Z909,Z909⟩,⟨Z1760,Z5170,Z1760,Z1760⟩,⟨Z2656,Z6278,Z2656,Z2656⟩,⟨Z3257,(R Z7205 u82 82),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R (R (R Z7550 u44 44) u82 82) u108 108),(R u1 Z43 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4532,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2112,Z5383,Z2112,Z2112⟩,⟨Z2811,Z6704,Z2811,Z2811⟩⟩,⟨⟨Z511,Z3665,Z7766,Z511⟩,⟨Z1457,Z4923,Z1457,Z1457⟩,⟨(R Z2355 u38 38),Z5630,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2941 121),(R Z6914 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z722 u70 70),Z3881,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u27 Z1570 27),Z5081,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2557,(R Z6011 u68 68),Z2557,Z2557⟩,⟨Z3158,(R (R (R Z7061 u44 44) u71 71) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z995,Z4276,Z995,Z995⟩,⟨Z1814,Z5201,Z1814,Z1814⟩,⟨Z2677,(R (R (R Z6466 u44 44) u88 88) u108 108),Z2677,Z2677⟩,⟨Z3274,Z7254,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3496,(R (R (R Z7653 u44 44) u88 88) u108 108),(R Z162 u8 8)⟩,⟨(R Z1355 u82 82),Z4596,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2162,Z5417,Z2162,Z2162⟩,⟨Z2855,(R Z6758 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z558 91),Z3758,(R (R Z7824 u44 44) u108 108),(R u91 Z558 91)⟩,⟨Z1504,Z4962,Z1504,Z1504⟩,⟨Z2382,Z5705,Z2382,Z2382⟩,⟨(R u121 Z2973 121),(R (R (R (R Z6952 u44 44) u70 70) u82 82) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4072,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1617,Z5110,Z1617,Z1617⟩,⟨(R Z2589 u82 82),(R (R (R Z6076 u44 44) u70 70) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3186,(R (R Z7116 u71 71) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u85 Z1069 85),Z4336,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1881 37),Z5244,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2693,(R (R Z6542 u44 44) u108 108),Z2693,Z2693⟩,⟨Z3294,(R Z7332 u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3572,Z7693,(R Z324 u8 8)⟩,⟨(R u91 Z1383 91),Z4660,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2217 u108 108),Z5493,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2884 u40 40),(R (R (R Z6841 u44 44) u68 68) u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z642,Z3811,Z642,Z642⟩,⟨Z1527,Z4999,Z1527,Z1527⟩,⟨Z2432,Z5844,Z2432,Z2432⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6987 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z830,Z4140,Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5135,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2630,(R Z6162 u71 71),Z2630,Z2630⟩,⟨Z3205,(R (R (R Z7157 u44 44) u71 71) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z1113,Z4404,Z1113,Z1113⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5303,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u101 Z2738 101),(R (R Z6630 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3314,Z7366,Z3314,Z3314⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R (R Z7381 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z1148,Z4424,Z1148,Z1148⟩,⟨(R u37 Z1969 37),Z5321,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2753,(R (R Z6636 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z441 65),Z3579,Z7699,(R u65 Z441 65)⟩,⟨(R u91 Z1389 91),Z4680,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,Z5505,Z2276,Z2276⟩,⟨Z2890,(R Z6855 u68 68),Z2890,Z2890⟩⟩,⟨⟨(R Z666 u69 69),Z3824,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1532,Z5019,Z1532,Z1532⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5857,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3074,(R Z6995 u70 70),Z3074,Z3074⟩⟩,⟨⟨Z885,Z4160,Z885,Z885⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5148,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2644,Z6196,Z2644,Z2644⟩,⟨Z3210,(R Z7172 u71 71),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,(R Z7522 u82 82),(R u65 Z31 65)⟩,⟨Z1214,Z4488,Z1214,Z1214⟩,⟨(R u104 (R u72 Z2053 72) 104),Z5357,(R u104 (R u72 Z2053 72) 104),(R u104 (R u72 Z2053 72) 104)⟩,⟨Z2792,Z6658,Z2792,Z2792⟩⟩,⟨⟨Z497,Z3637,(R (R Z7750 u44 44) u108 108),Z497⟩,⟨(R u91 Z1421 91),Z4907,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,Z5578,Z2329,Z2329⟩,⟨(R u57 Z2929 57),(R (R Z6898 u70 70) u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z695 u16 16),Z3863,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1549,Z5068,Z1549,Z1549⟩,⟨(R u121 Z2516 121),(R Z5990 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u57 Z3112 57),(R Z7028 u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z947 27),Z4228,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1771,Z5178,Z1771,Z1771⟩,⟨Z2661,(R Z6364 u82 82),Z2661,Z2661⟩,⟨Z3263,(R Z7228 u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R (R (R Z7636 u44 44) u88 88) u108 108),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4552,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2135,Z5402,Z2135,Z2135⟩,⟨Z2825,(R (R (R Z6717 u68 68) u70 70) u82 82),Z2825,Z2825⟩⟩,⟨⟨(R u27 Z524 27),Z3715,(R (R Z7779 u44 44) u108 108),(R u27 Z524 27)⟩,⟨Z1476,Z4930,Z1476,Z1476⟩,⟨Z2366,Z5669,Z2366,Z2366⟩,⟨Z2946,(R Z6922 u70 70),Z2946,Z2946⟩⟩,⟨⟨Z740,Z3886,Z740,Z740⟩,⟨(R u91 Z1585 91),Z5086,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2564,(R Z6022 u68 68),Z2564,Z2564⟩,⟨Z3173,(R (R Z7085 u71 71) u82 82),Z3173,Z3173⟩⟩,⟨⟨Z1005,Z4296,Z1005,Z1005⟩,⟨Z1822,Z5206,Z1822,Z1822⟩,⟨Z2682,(R Z6478 u88 88),Z2682,Z2682⟩,⟨Z3279,(R (R Z7274 u44 44) u108 108),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3545,(R (R (R Z7669 u44 44) u88 88) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1365 27),Z4616,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2167 u108 108),Z5439,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2861,(R (R (R Z6772 u44 44) u68 68) u108 108),Z2861,Z2861⟩⟩,⟨⟨(R Z586 u16 16),Z3775,(R (R Z7829 u44 44) u108 108),(R Z586 u16 16)⟩,⟨Z1510,Z4983,Z1510,Z1510⟩,⟨Z2401,Z5748,Z2401,Z2401⟩,⟨(R u121 Z2978 121),(R (R Z6971 u70 70) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4096,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1630 u16 16),Z5119,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2594,(R (R Z6114 u71 71) u82 82),Z2594,Z2594⟩,⟨Z3194,(R (R (R Z7130 u44 44) u71 71) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4356,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z5253,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2698,Z6556,Z2698,Z2698⟩,⟨Z3300,(R Z7340 u88 88),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3337,(R (R Z7501 u82 82) u88 88),(R u1 Z11 1)⟩,⟨Z1157,Z4440,Z1157,Z1157⟩,⟨(R u37 Z1973 37),Z5328,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2766,(R (R Z6640 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨Z462,Z3595,(R (R Z7713 u44 44) u108 108),Z462⟩,⟨(R u91 Z1393 91),Z4696,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),Z5509,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u104 Z2897 104),(R (R (R Z6866 u44 44) u68 68) u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z671,Z3830,Z671,Z671⟩,⟨Z1536,Z5042,Z1536,Z1536⟩,⟨(R u104 Z2463 104),Z5870,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3089,(R (R (R Z7002 u44 44) u70 70) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z898,Z4176,Z898,Z898⟩,⟨(R Z1734 u38 38),Z5153,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2648,(R Z6237 u82 82),Z2648,Z2648⟩,⟨Z3233,Z7178,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,(R Z7528 u82 82),(R u1 Z36 1)⟩,⟨(R Z1224 u8 8),Z4504,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u104 (R u72 Z2057 72) 104),Z5361,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2800,Z6678,Z2800,Z2800⟩⟩,⟨⟨Z504,Z3644,Z7755,Z504⟩,⟨(R u91 Z1425 91),Z4911,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2342,Z5591,Z2342,Z2342⟩,⟨(R u121 Z2933 121),(R Z6906 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z703,Z3873,Z703,Z703⟩,⟨(R u27 Z1554 27),Z5072,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2537,(R (R (R Z6001 u44 44) u68 68) u108 108),Z2537,Z2537⟩,⟨(R u121 Z3137 121),(R (R (R Z7046 u44 44) u71 71) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z973 91),Z4244,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1787,Z5184,Z1787,Z1787⟩,⟨Z2665,(R (R (R Z6375 u44 44) u82 82) u108 108),Z2665,Z2665⟩,⟨Z3267,(R Z7235 u88 88),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3465,(R (R (R Z7645 u44 44) u88 88) u108 108),(R u1 Z99 1)⟩,⟨Z1327,Z4568,Z1327,Z1327⟩,⟨(R Z2140 u44 44),Z5406,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2834,(R (R Z6725 u68 68) u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z544 91),Z3722,Z7791,(R u91 Z544 91)⟩,⟨(R u85 Z1487 85),Z4935,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2374,Z5689,Z2374,Z2374⟩,⟨(R u57 Z2950 57),(R Z6928 u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z748 u16 16),Z3926,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 Z1592 91),Z5099,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2570,(R Z6034 u70 70),Z2570,Z2570⟩,⟨Z3178,(R (R Z7090 u71 71) u82 82),Z3178,Z3178⟩⟩,⟨⟨Z1013,Z4308,Z1013,Z1013⟩,⟨(R u104 Z1845 104),Z5227,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2686,(R (R Z6505 u44 44) u108 108),Z2686,Z2686⟩,⟨Z3283,Z7279,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3551,(R Z7674 u88 88),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1374 27),Z4632,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2181,Z5461,Z2181,Z2181⟩,⟨Z2868,(R (R Z6820 u68 68) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u80 Z603 80),Z3784,Z7843,(R u80 Z603 80)⟩,⟨Z1514,Z4989,Z1514,Z1514⟩,⟨Z2418,Z5752,Z2418,Z2418⟩,⟨(R u121 Z2982 121),(R (R Z6976 u70 70) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4112,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u80 Z1642 80),Z5125,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2613,(R (R (R Z6142 u44 44) u71 71) u108 108),Z2613,Z2613⟩,⟨Z3198,(R (R (R Z7138 u44 44) u71 71) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z1106,Z4372,Z1106,Z1106⟩,⟨(R u101 Z1895 101),Z5290,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2706 37),Z6564,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3305,Z7349,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R (R Z7508 u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u85 Z1189 85),Z4456,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5341,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2776 u38 38),(R (R Z6644 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z475,Z3615,(R (R Z7717 u44 44) u108 108),Z475⟩,⟨(R u27 Z1397 27),Z4712,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),Z5526,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2915 57),(R (R Z6884 u70 70) u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z679,Z3840,Z679,Z679⟩,⟨Z1540,Z5057,Z1540,Z1540⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z5954 u68 68) u70 70),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3100,(R (R (R Z7018 u44 44) u70 70) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z905,Z4192,Z905,Z905⟩,⟨Z1753,Z5165,Z1753,Z1753⟩,⟨Z2652,(R (R Z6266 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3241,Z7184,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,(R (R (R Z7547 u44 44) u82 82) u108 108),(R u1 Z40 1)⟩,⟨Z1254,Z4520,Z1254,Z1254⟩,⟨(R u121 Z2096 121),Z5376,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2804,Z6696,Z2804,Z2804⟩⟩,⟨⟨Z508,Z3656,Z7763,Z508⟩,⟨(R u91 Z1430 91),Z4918,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),Z5596,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2938 121),(R Z6911 u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z710 80),Z3877,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u27 Z1564 27),Z5077,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2552,(R Z6005 u68 68),Z2552,Z2552⟩,⟨(R u121 Z3144 121),(R (R Z7056 u71 71) u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z982 91),Z4264,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,Z5190,Z1799,Z1799⟩,⟨Z2674,(R Z6454 u88 88),Z2674,Z2674⟩,⟨Z3271,(R (R Z7250 u44 44) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R Z7649 u88 88),(R u65 Z130 65)⟩,⟨Z1345,Z4584,Z1345,Z1345⟩,⟨Z2152,Z5413,Z2152,Z2152⟩,⟨Z2841,(R (R Z6750 u68 68) u82 82),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z554 91),Z3749,(R (R Z7821 u44 44) u108 108),(R u91 Z554 91)⟩,⟨Z1501,Z4947,Z1501,Z1501⟩,⟨Z2379,Z5699,Z2379,Z2379⟩,⟨(R u57 Z2954 57),(R (R Z6948 u70 70) u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4060,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1606,Z5104,Z1606,Z1606⟩,⟨Z2581,(R (R (R Z6073 u44 44) u70 70) u108 108),Z2581,Z2581⟩,⟨Z3182,(R (R (R (R Z7111 u44 44) u71 71) u88 88) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u88 88),Z4324,(R (R (R Z1038 u68 68) u82 82) u88 88),(R (R (R Z1038 u68 68) u82 82) u88 88)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5240,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2690,Z6526,Z2690,Z2690⟩,⟨Z3291,(R Z7311 u82 82),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3568,(R (R Z7690 u44 44) u108 108),(R Z321 u8 8)⟩,⟨(R u91 Z1380 91),Z4648,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2195 u44 44),Z5477,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2877,(R Z6829 u68 68),Z2877,Z2877⟩⟩,⟨⟨Z630,Z3799,Z630,Z630⟩,⟨Z1519,Z4995,Z1519,Z1519⟩,⟨Z2429,Z5779,Z2429,Z2429⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6982 u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z822 80),Z4128,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1654 u88 88),Z5131,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2623,(R Z6154 u71 71),Z2623,Z2623⟩,⟨Z3202,(R (R (R Z7154 u44 44) u71 71) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z1110,Z4388,Z1110,Z1110⟩,⟨(R u101 Z1901 101),Z5296,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2732 101),(R (R Z6576 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3311,Z7359,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R Z7513 u82 82),(R u65 Z23 65)⟩,⟨Z1206,Z4472,Z1206,Z1206⟩,⟨(R u104 Z2042 104),Z5349,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2780,(R (R Z6648 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z482,Z3620,Z7737,Z482⟩,⟨(R u27 Z1401 27),Z4728,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z5546,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2924 57),(R (R Z6892 u70 70) u71 71),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z689,Z3859,Z689,Z689⟩,⟨Z1545,Z5063,Z1545,Z1545⟩,⟨(R u80 Z2477 80),(R (R Z5974 u68 68) u82 82),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3105,(R Z7023 u70 70),Z3105,Z3105⟩⟩,⟨⟨Z936,Z4212,Z936,Z936⟩,⟨Z1761,Z5171,Z1761,Z1761⟩,⟨Z2657,(R (R Z6353 u82 82) u88 88),Z2657,Z2657⟩,⟨Z3258,(R (R (R Z7208 u44 44) u82 82) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,(R (R (R Z7551 u44 44) u82 82) u108 108),(R u1 Z44 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4536,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2117,Z5388,Z2117,Z2117⟩,⟨Z2813,Z6710,Z2813,Z2813⟩⟩,⟨⟨Z512,Z3670,Z7767,Z512⟩,⟨(R Z1469 u21 21),Z4924,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2356,Z5636,Z2356,Z2356⟩,⟨(R u121 Z2942 121),(R Z6916 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z724,Z3882,Z724,Z724⟩,⟨(R u27 Z1571 27),Z5082,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2558,(R Z6013 u68 68),Z2558,Z2558⟩,⟨Z3160,(R Z7064 u71 71),Z3160,Z3160⟩⟩,⟨⟨Z999,Z4280,Z999,Z999⟩,⟨Z1815,Z5202,Z1815,Z1815⟩,⟨Z2678,(R (R (R Z6467 u44 44) u88 88) u108 108),Z2678,Z2678⟩,⟨Z3275,(R (R Z7258 u44 44) u108 108),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3508,(R Z7654 u88 88),(R Z163 u8 8)⟩,⟨Z1356,Z4600,Z1356,Z1356⟩,⟨Z2163,Z5421,Z2163,Z2163⟩,⟨Z2856,(R Z6759 u68 68),Z2856,Z2856⟩⟩,⟨⟨Z560,Z3760,(R (R Z7825 u44 44) u108 108),Z560⟩,⟨Z1505,Z4964,Z1505,Z1505⟩,⟨Z2388,Z5734,Z2388,Z2388⟩,⟨(R u121 Z2974 121),(R (R Z6953 u70 70) u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4076,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1621,Z5111,Z1621,Z1621⟩,⟨(R Z2590 u82 82),(R Z6086 u70 70),(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3187,(R Z7118 u71 71),Z3187,Z3187⟩⟩,⟨⟨(R u85 Z1070 85),Z4340,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1883 37),Z5245,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2694,(R (R Z6543 u44 44) u108 108),Z2694,Z2694⟩,⟨Z3295,(R Z7333 u88 88),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3574,Z7694,(R u1 Z411 1)⟩,⟨(R u91 Z1384 91),Z4664,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2219 u108 108),Z5495,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2885 u40 40),(R Z6844 u68 68),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z643,Z3813,Z643,Z643⟩,⟨Z1528,Z5000,Z1528,Z1528⟩,⟨Z2433,Z5847,Z2433,Z2433⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6988 u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4144,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5136,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2632,(R Z6166 u71 71),Z2632,Z2632⟩,⟨Z3206,(R Z7163 u71 71),Z3206,Z3206⟩⟩,⟨⟨Z1114,Z4408,Z1114,Z1114⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5304,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u101 Z2740 101),(R (R Z6631 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3315,(R (R Z7377 u44 44) u108 108),Z3315,Z3315⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3322,(R (R Z7382 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z1154,Z4428,Z1154,Z1154⟩,⟨(R u37 Z1970 37),Z5323,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2758,(R (R Z6637 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z443 65),Z3589,Z7700,(R u65 Z443 65)⟩,⟨(R u91 Z1390 91),Z4684,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),Z5506,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u104 Z2891 104),(R (R (R Z6863 u44 44) u68 68) u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z668 u69 69),Z3827,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1533,Z5021,Z1533,Z1533⟩,⟨(R (R Z2458 u16 16) u44 44),Z5865,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨(R Z3075 u44 44),(R Z6997 u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z892,Z4164,Z892,Z892⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5149,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2645,(R (R Z6205 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3211,(R Z7174 u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R (R (R Z7524 u44 44) u82 82) u108 108),(R u65 Z32 65)⟩,⟨Z1216,Z4492,Z1216,Z1216⟩,⟨(R u104 Z2054 104),Z5358,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2794,Z6666,Z2794,Z2794⟩⟩,⟨⟨Z498,Z3639,(R (R Z7751 u44 44) u108 108),Z498⟩,⟨(R u91 Z1422 91),Z4908,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2332,Z5579,Z2332,Z2332⟩,⟨(R u121 Z2930 121),(R Z6901 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z698 80),Z3864,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1550,Z5069,Z1550,Z1550⟩,⟨(R u121 Z2519 121),(R Z5992 u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u57 Z3118 57),(R Z7037 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z954 27),Z4232,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1773,Z5179,Z1773,Z1773⟩,⟨Z2662,(R Z6365 u82 82),Z2662,Z2662⟩,⟨Z3264,(R (R (R Z7231 u44 44) u88 88) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,(R Z7639 u88 88),(R u1 Z90 1)⟩,⟨Z1307,Z4556,Z1307,Z1307⟩,⟨Z2137,Z5403,Z2137,Z2137⟩,⟨Z2827,(R (R (R Z6719 u68 68) u70 70) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u27 Z529 27),Z3716,(R (R Z7780 u44 44) u108 108),(R u27 Z529 27)⟩,⟨(R u85 Z1481 85),Z4931,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2367,Z5674,Z2367,Z2367⟩,⟨(R u57 Z2947 57),(R Z6923 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z744,Z3887,Z744,Z744⟩,⟨(R u91 Z1586 91),Z5087,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2565,(R Z6025 u68 68),Z2565,Z2565⟩,⟨Z3174,(R (R Z7086 u71 71) u82 82),Z3174,Z3174⟩⟩,⟨⟨Z1006,Z4300,Z1006,Z1006⟩,⟨Z1828,Z5214,Z1828,Z1828⟩,⟨Z2683,(R Z6482 u88 88),Z2683,Z2683⟩,⟨Z3280,(R (R Z7275 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3546,(R (R (R Z7670 u44 44) u88 88) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1368 27),Z4620,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2168,Z5441,Z2168,Z2168⟩,⟨Z2863,(R (R Z6797 u68 68) u82 82),Z2863,Z2863⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3776,(R (R Z7830 u44 44) u108 108),(R (R Z588 u16 16) u44 44)⟩,⟨Z1511,Z4985,Z1511,Z1511⟩,⟨Z2406,Z5749,Z2406,Z2406⟩,⟨(R u121 Z2979 121),(R (R Z6972 u70 70) u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4100,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1631 u16 16),Z5122,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2600,(R (R Z6122 u71 71) u88 88),Z2600,Z2600⟩,⟨Z3195,(R Z7133 u71 71),Z3195,Z3195⟩⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z4360,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1891 101),Z5255,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2699,Z6558,Z2699,Z2699⟩,⟨Z3301,Z7343,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3339,(R (R Z7502 u82 82) u88 88),(R u1 Z15 1)⟩,⟨Z1158,Z4444,Z1158,Z1158⟩,⟨(R u37 Z1974 37),Z5333,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2768,(R (R Z6641 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z463,Z3603,(R (R Z7714 u44 44) u108 108),Z463⟩,⟨Z1394,Z4700,Z1394,Z1394⟩,⟨(R u37 Z2291 37),Z5516,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u104 Z2899 104),(R (R (R Z6867 u44 44) u68 68) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z676,Z3831,Z676,Z676⟩,⟨Z1537,Z5048,Z1537,Z1537⟩,⟨Z2464,Z5871,Z2464,Z2464⟩,⟨Z3091,(R Z7003 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z901,Z4180,Z901,Z901⟩,⟨(R Z1735 u38 38),Z5154,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2649,Z6251,Z2649,Z2649⟩,⟨Z3234,Z7179,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3390,(R Z7529 u82 82),(R u1 Z37 1)⟩,⟨(R Z1225 u8 8),Z4508,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u104 Z2058 104),Z5366,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2801,Z6682,Z2801,Z2801⟩⟩,⟨⟨Z505,Z3645,Z7756,Z505⟩,⟨(R u91 Z1426 91),Z4913,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2345,Z5592,Z2345,Z2345⟩,⟨(R u121 Z2934 121),(R Z6907 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z704,Z3874,Z704,Z704⟩,⟨(R u27 Z1558 27),Z5074,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,(R (R (R Z6002 u44 44) u68 68) u108 108),Z2541,Z2541⟩,⟨(R u121 Z3138 121),(R Z7051 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z977 91),Z4248,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,Z5185,Z1788,Z1788⟩,⟨Z2666,(R (R (R Z6376 u44 44) u82 82) u108 108),Z2666,Z2666⟩,⟨Z3268,Z7238,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3467,(R Z7646 u88 88),(R u1 Z100 1)⟩,⟨Z1329,Z4572,Z1329,Z1329⟩,⟨(R Z2143 u44 44),Z5409,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2837,(R (R Z6727 u68 68) u70 70),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z546 91),Z3724,(R (R Z7818 u44 44) u108 108),(R u91 Z546 91)⟩,⟨(R u85 Z1493 85),Z4939,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2376,Z5693,Z2376,Z2376⟩,⟨(R u57 Z2951 57),(R Z6929 u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z749 u16 16),Z3930,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1596 91),Z5100,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,(R Z6035 u70 70),Z2573,Z2573⟩,⟨Z3179,(R (R Z7092 u71 71) u82 82),Z3179,Z3179⟩⟩,⟨⟨Z1014,Z4312,Z1014,Z1014⟩,⟨Z1847,Z5228,Z1847,Z1847⟩,⟨Z2687,(R (R Z6506 u44 44) u108 108),Z2687,Z2687⟩,⟨Z3284,Z7280,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3563,(R Z7678 u88 88),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1377 27),Z4636,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2188,Z5462,Z2188,Z2188⟩,⟨Z2870,(R (R (R (R Z6822 u44 44) u68 68) u88 88) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3786,Z7849,(R (R Z615 u68 68) u108 108)⟩,⟨Z1515,Z4992,Z1515,Z1515⟩,⟨Z2420,Z5770,Z2420,Z2420⟩,⟨Z2998,(R (R Z6977 u70 70) u88 88),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z819 80),Z4116,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1644 80),Z5127,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2616,(R (R (R Z6143 u44 44) u71 71) u108 108),Z2616,Z2616⟩,⟨Z3199,(R Z7144 u71 71),Z3199,Z3199⟩⟩,⟨⟨Z1107,Z4376,Z1107,Z1107⟩,⟨(R u101 Z1896 101),Z5292,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2708 37),(R (R Z6573 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3306,(R (R Z7355 u44 44) u108 108),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R (R Z7509 u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4460,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u101 Z1995 101),Z5343,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2777 u38 38),(R (R Z6645 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z478,Z3616,Z7727,Z478⟩,⟨(R u27 Z1398 27),Z4716,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),Z5527,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2916 57),(R (R (R Z6887 u70 70) u71 71) u82 82),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z680,Z3841,Z680,Z680⟩,⟨Z1541,Z5059,Z1541,Z1541⟩,⟨(R u80 Z2471 80),(R (R Z5958 u68 68) u71 71),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3101 u108 108),(R (R (R Z7019 u44 44) u70 70) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z906,Z4200,Z906,Z906⟩,⟨Z1754,Z5167,Z1754,Z1754⟩,⟨Z2654,(R (R Z6267 u44 44) u108 108),Z2654,Z2654⟩,⟨Z3245,(R (R Z7203 u82 82) u88 88),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,(R (R (R Z7548 u44 44) u82 82) u108 108),(R u1 Z41 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4524,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2102 121),Z5378,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2805,Z6698,Z2805,Z2805⟩⟩,⟨⟨Z509,Z3661,Z7764,Z509⟩,⟨Z1447,Z4919,Z1447,Z1447⟩,⟨(R Z2353 u38 38),Z5599,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2939 121),(R Z6912 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z713 80),Z3879,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1565 27),Z5078,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2553,(R Z6007 u68 68),Z2553,Z2553⟩,⟨(R u121 Z3150 121),(R Z7057 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z989,Z4268,Z989,Z989⟩,⟨Z1812,Z5195,Z1812,Z1812⟩,⟨Z2675,(R Z6456 u88 88),Z2675,Z2675⟩,⟨Z3272,Z7251,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3491,(R Z7650 u88 88),(R (R Z139 u68 68) u71 71)⟩,⟨Z1352,Z4588,Z1352,Z1352⟩,⟨Z2160,Z5414,Z2160,Z2160⟩,⟨Z2850,(R Z6753 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z555 91),Z3756,(R (R Z7822 u44 44) u108 108),(R u91 Z555 91)⟩,⟨Z1502,Z4949,Z1502,Z1502⟩,⟨Z2380,Z5700,Z2380,Z2380⟩,⟨(R u57 Z2955 57),(R (R Z6949 u70 70) u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4064,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1608,Z5105,Z1608,Z1608⟩,⟨Z2584,(R (R (R Z6074 u44 44) u70 70) u108 108),Z2584,Z2584⟩,⟨Z3183,(R (R Z7114 u71 71) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4328,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u37 Z1879 37),Z5241,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2691,Z6536,Z2691,Z2691⟩,⟨Z3292,(R (R (R Z7313 u44 44) u82 82) u108 108),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3569,Z7691,(R Z322 u8 8)⟩,⟨(R u91 Z1381 91),Z4652,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2207,Z5481,Z2207,Z2207⟩,⟨(R Z2880 u40 40),(R (R (R Z6832 u44 44) u68 68) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z634,Z3803,Z634,Z634⟩,⟨Z1520,Z4996,Z1520,Z1520⟩,⟨Z2430,Z5783,Z2430,Z2430⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6985 u44 44) u70 70) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4132,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1659,Z5133,Z1659,Z1659⟩,⟨Z2626,(R Z6155 u71 71),Z2626,Z2626⟩,⟨Z3203,(R (R (R Z7155 u44 44) u71 71) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z1111,Z4396,Z1111,Z1111⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5298,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 Z2734 101),Z6594,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3312,Z7360,Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R (R (R Z7515 u44 44) u82 82) u108 108),(R u65 Z25 65)⟩,⟨Z1208,Z4476,Z1208,Z1208⟩,⟨(R u104 (R u72 Z2044 72) 104),Z5350,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2781,(R (R Z6650 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨Z484,Z3632,Z7738,Z484⟩,⟨(R u27 Z1402 27),Z4732,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),Z5548,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2925 57),(R (R (R (R Z6894 u44 44) u70 70) u71 71) u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z690,Z3860,Z690,Z690⟩,⟨Z1546,Z5065,Z1546,Z1546⟩,⟨(R u104 (R u80 Z2481 80) 104),(R (R Z5981 u68 68) u88 88),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R u57 Z3106 57),(R Z7024 u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z938 27),Z4216,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1762,Z5173,Z1762,Z1762⟩,⟨Z2658,(R (R Z6354 u82 82) u88 88),Z2658,Z2658⟩,⟨Z3259,(R Z7209 u82 82),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3441,(R Z7554 u82 82),(R u1 Z45 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4540,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2122,Z5398,Z2122,Z2122⟩,⟨Z2815,(R (R (R Z6713 u68 68) u70 70) u71 71),Z2815,Z2815⟩⟩,⟨⟨(R u27 Z518 27),Z3707,(R (R Z7776 u44 44) u108 108),(R u27 Z518 27)⟩,⟨Z1470,Z4925,Z1470,Z1470⟩,⟨Z2361,Z5644,Z2361,Z2361⟩,⟨(R u121 Z2943 121),(R (R Z6918 u70 70) u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z735,Z3883,Z735,Z735⟩,⟨(R u27 Z1572 27),Z5083,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2560,(R Z6014 u68 68),Z2560,Z2560⟩,⟨Z3166,(R Z7067 u71 71),Z3166,Z3166⟩⟩,⟨⟨Z1000,Z4284,Z1000,Z1000⟩,⟨Z1817,Z5203,Z1817,Z1817⟩,⟨Z2679,(R (R (R Z6468 u44 44) u88 88) u108 108),Z2679,Z2679⟩,⟨Z3276,Z7259,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3510,(R Z7656 u88 88),(R Z164 u8 8)⟩,⟨(R Z1357 u82 82),Z4604,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R Z2164 u108 108),Z5426,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2858,(R Z6760 u68 68),Z2858,Z2858⟩⟩,⟨⟨Z565,Z3762,(R (R Z7826 u44 44) u108 108),Z565⟩,⟨Z1506,Z4967,Z1506,Z1506⟩,⟨Z2389,Z5735,Z2389,Z2389⟩,⟨(R u121 Z2975 121),(R (R Z6954 u70 70) u82 82),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4080,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1627 u16 16),Z5115,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2591 u82 82),(R Z6090 u70 70),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3188,(R (R (R Z7121 u44 44) u71 71) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u85 Z1073 85),Z4344,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1885 37),Z5248,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2695,(R (R Z6544 u44 44) u108 108),Z2695,Z2695⟩,⟨Z3296,(R Z7334 u88 88),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3575,Z7695,(R u1 Z417 1)⟩,⟨(R u91 Z1385 91),Z4668,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2220 u108 108),Z5499,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2886,(R (R (R Z6849 u44 44) u68 68) u108 108),Z2886,Z2886⟩⟩,⟨⟨Z647,Z3816,Z647,Z647⟩,⟨Z1529,Z5003,Z1529,Z1529⟩,⟨Z2434,Z5849,Z2434,Z2434⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6989 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z852 u21 21),Z4148,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5139,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2639,(R Z6167 u71 71),Z2639,Z2639⟩,⟨Z3207,(R Z7167 u71 71),Z3207,Z3207⟩⟩,⟨⟨Z1115,Z4412,Z1115,Z1115⟩,⟨(R u101 Z1936 101),Z5305,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6632 u44 44) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3316,(R (R Z7378 u44 44) u108 108),Z3316,Z3316⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35485 ok35485)
