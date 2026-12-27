import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s16919 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372081032898448162936) (lf 57349) (lf 57349)) (lf 1482805) (lf 141302345490641) (lf 3473717)) (node (node (lf 14027071625) (lf 9445669791436188024844) (lf 14027071625) (lf 14027071625)) (lf 68723839311925) (lf 7449976939) (lf 7084252369413516525592)) (node (node (lf 88521357615255) (lf 127557308317776) (lf 88521357615255) (lf 88521357615255)) (lf 1459212463387459588) (lf 8121131061) (lf 9298113862040845713436)) (node (node (lf 6641602578041397330052) (lf 140752253354076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 122609976631495) (lf 70927023841401) (lf 1008916279774150708))) (node (node (node (lf 2483101701) (lf 114358336749576) (lf 2483101701) (lf 2483101701)) (lf 1515671) (lf 57731139018789) (lf 3293509)) (node (node (lf 14429659287) (lf 107761669537806) (lf 14429659287) (lf 14429659287)) (lf 139101174472885) (lf 16980484325) (lf 8855446045267516456984)) (node (node (lf 8191210140077751713934) (lf 8560280126788628873242) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 128106595147913) (lf 2039929) (lf 8264898036627138740254)) (node (node (lf 8486285992611741450374) (lf 9445777908613570691140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1549291054145634328) (lf 70926621089857) (lf 8855446067257749012544))) (node (node (node (lf 10134610055) (lf 103363488743436) (lf 10134610055) (lf 10134610055)) (lf 16711622837) (lf 13208364209916567371814) (lf 3227993)) (node (node (lf 101165808427144) (lf 120957017227296) (lf 101165808427144) (lf 101165808427144)) (lf 12953575599) (lf 131957436235950) (lf 8264916049926136627228)) (node (node (lf 10805813401) (lf 8560136014899087638560) (lf 10805813401) (lf 10805813401)) (lf 1941645) (lf 139654890217658) (lf 8855473075661373751336)) (node (lf 1044936279962468488) (lf 1135030266232471708) (lf 3318163) (lf 1135030264822464608))) (node (node (node (lf 1206988891270258692) (lf 90169349013516) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 137451705696443) (lf 62129454243881) (lf 3482023)) (node (node (lf 51131384569883) (lf 1949806) (lf 51131384569883) (lf 51131384569883)) (lf 11806492703664571351072) (lf 141303419363537) (lf 9297996768450533867548)) (node (node (lf 55528894308389) (lf 127556503011396) (lf 55528894308389) (lf 55528894308389)) (lf 184725470445649) (lf 139104127525053) (lf 1080973873275338796)) (node (lf 130304812884133) (lf 70925010329693) (lf 3260687) (lf 9150593984532266614870)))) (node (node (node (node (lf 286727) (lf 78074452492296) (lf 286727) (lf 286727)) (lf 134702591025317) (lf 1153045214564942032) (lf 3522871)) (node (node (lf 114359947870344) (lf 8560289126291302236172) (lf 114359947870344) (lf 114359947870344)) (lf 33538661785629) (lf 68727060930667) (lf 900814493674995736)) (node (node (lf 88521357582479) (lf 140752253354076) (lf 88521357582479) (lf 88521357582479)) (lf 1026937276696404100) (lf 7852564533) (lf 9298167905236374257692)) (node (node (lf 8412526040113556504708) (lf 129757942218856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 118211594469526) (lf 70927023808625) (lf 9298167918430513791028))) (node (node (node (lf 4630814725) (lf 8191345235418162102280) (lf 4630814725) (lf 4630814725)) (lf 104465954029718) (lf 128108474425509) (lf 3342663)) (node (node (lf 14429708439) (lf 122055320911886) (lf 14429708439) (lf 14429708439)) (lf 7084401006900703232156) (lf 1957999) (lf 900812294920142876)) (node (node (lf 53328528793629) (lf 9445777885523826507802) (lf 53328528793629) (lf 53328528793629)) (lf 876623) (lf 136905641238713) (lf 8264952085320225423400)) (node (node (lf 89464347826474012186542088) (lf 8560289163674697580624) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6241869851) (lf 141304359002337) (lf 9150666030031676768320))) (node (node (node (lf 13356032135) (lf 120955675049996) (lf 13356032135) (lf 13356032135)) (lf 12416524441) (lf 131407277777063) (lf 3342685)) (node (node (lf 102815008792731) (lf 107763145932836) (lf 102815008792731) (lf 102815008792731)) (lf 12819325087) (lf 1974385) (lf 8264925057125391384604)) (node (node (lf 12953329817) (lf 9445732852826087604256) (lf 12953329817) (lf 12953329817)) (lf 5436465167) (lf 70926889361469) (lf 7084360466799689891884)) (node (lf 1342130966965370924) (lf 105785658228184424664121374) (lf 3211529) (lf 1144039663100477540))) (node (node (node (lf 1216014783430770703) (lf 120955675049996) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1548349) (lf 66527500738601) (lf 3473785)) (node (node (lf 51131384569869) (lf 122058407919676) (lf 51131384569869) (lf 51131384569869)) (lf 141300197728441) (lf 1153054011731804368) (lf 9150449837458353291292)) (node (node (lf 99517145063587) (lf 120959567364166) (lf 99517145063587) (lf 99517145063587)) (lf 15101206729) (lf 9445872510601273245884) (lf 9298276000423524368428)) (node (lf 1433647) (lf 6510338081) (lf 3277083) (lf 9298240000213807661152)))) (node (node (node (node (lf 1106053) (lf 107761266884616) (lf 1106053) (lf 1106053)) (lf 134153036562613) (lf 6913040483) (lf 3408193)) (node (node (lf 14161207443) (lf 90169483231246) (lf 14161207443) (lf 14161207443)) (lf 106115557187741) (lf 13429788193594314408036) (lf 1008916277895102488)) (node (node (lf 122608365609119) (lf 107762474844186) (lf 122608365609119) (lf 122608365609119)) (lf 127008023044231) (lf 16712114357) (lf 9150611967044938924060)) (node (node (lf 6912598055) (lf 8560280145480326545468) (lf 6912598055) (lf 6912598055)) (lf 8120967255) (lf 70927023743041) (lf 8265096210403906191418))) (node (node (node (lf 13221798021) (lf 78074720927756) (lf 13221798021) (lf 13221798021)) (lf 4362543145) (lf 134705812644005) (lf 3342667)) (node (node (lf 31338296188937) (lf 87971265249306) (lf 31338296188937) (lf 31338296188937)) (lf 9298023808193998979228) (lf 110620845065368920025317422) (lf 8486258964412544385052)) (node (node (lf 53330676293661) (lf 108862389141536) (lf 53330676293661) (lf 53330676293661)) (lf 1810641) (lf 140754200461496) (lf 1080973873006903336)) (node (node (lf 128104447402121) (lf 9445732885811436437596) (lf 128104447402121) (lf 128104447402121)) (lf 68725987057693) (lf 141304224751809) (lf 9372062987713613070400))) (node (node (node (lf 11342651529) (lf 7674539165976971395084) (lf 11342651529) (lf 11342651529)) (lf 1531963) (lf 131407143297191) (lf 3514795)) (node (node (lf 102265185861787) (lf 1540156) (lf 102265185861787) (lf 102265185861787)) (lf 17114325151) (lf 62129856913489) (lf 8264952078723155656732)) (node (node (lf 8265006124671624773784) (lf 122056797306916) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 6375989263) (lf 141304224768237) (lf 9297996777246626889772)) (node (lf 7315234853) (lf 139653010940118) (lf 3195149) (lf 1144050658216755320))) (node (node (node (lf 10805698701) (lf 130851279847436) (lf 10805698701) (lf 10805698701)) (lf 68723839311931) (lf 132506789404841) (lf 3391869)) (node (node (lf 990879889489084556) (lf 120959433146436) (lf 990879889489084556) (lf 990879889489084556)) (lf 1153027620231151800) (lf 2007267) (lf 1026930676673052700)) (node (node (lf 99517413531813) (lf 120960238452816) (lf 99517413531813) (lf 99517413531813)) (lf 1744981) (lf 141304358887647) (lf 1144024268192858158)) (node (lf 61026049777679) (lf 8657838173) (lf 3375401) (lf 9372081019704308629600)))) (node (node (node (node (lf 1335431) (lf 84671522357256) (lf 1335431) (lf 1335431)) (lf 516135) (lf 126459139874978) (lf 3178821)) (node (node (lf 5838725143) (lf 120955809267726) (lf 5838725143) (lf 5838725143)) (lf 139100906021037) (lf 16175177957) (lf 9150539907251877609496)) (node (node (lf 122606218043535) (lf 129752707727386) (lf 122606218043535) (lf 122606218043535)) (lf 126458200121478) (lf 16443547861) (lf 9298239962830412316700)) (node (node (lf 15503532199) (lf 8191345268403510935620) (lf 15503532199) (lf 15503532199)) (lf 6510256153) (lf 70926889590849) (lf 1135017070146060352))) (node (node (node (lf 9597689991) (lf 84671790792716) (lf 9597689991) (lf 9597689991)) (lf 8120639529) (lf 9003074085041039229092) (lf 3260753)) (node (node (lf 87971199107208) (lf 120956614574106) (lf 87971199107208) (lf 87971199107208)) (lf 4362592287) (lf 132507192058031) (lf 6862963500321660567580)) (node (node (lf 10805829785) (lf 127554087092256) (lf 10805829785) (lf 10805829785)) (lf 1941701) (lf 8389615675) (lf 9298167911833444024360)) (node (lf 128105521160329) (lf 12839492374438441811996) (lf 9482770506746634698944) (lf 1144031966519083094))) (node (node (node (lf 1155085) (lf 87970325725196) (lf 1155085) (lf 1155085)) (lf 138001528627387) (lf 62129454243941) (lf 3195245)) (node (node (lf 18143888236557) (lf 1802332) (lf 18143888236557) (lf 18143888236557)) (lf 11806492703664705601592) (lf 70926084153425) (lf 7084387479601361141788)) (node (node (lf 124255955353763) (lf 108864805060676) (lf 124255955353763) (lf 124255955353763)) (lf 184724396580942) (lf 141304224719037) (lf 9298023798844391161900)) (node (lf 59927477723173) (lf 139652943757470) (lf 3326221) (lf 8486511196778003169364))) (node (node (node (lf 14027071631) (lf 9445615748240659480588) (lf 14027071631) (lf 14027071631)) (lf 33539064438813) (lf 9150666052579048063176) (lf 1080958476085649452)) (node (node (lf 18144022454287) (lf 130855037943876) (lf 18144022454287) (lf 18144022454287)) (lf 565315) (lf 1859795) (lf 1144024266984898588)) (node (node (lf 125905424130181) (lf 122060555403356) (lf 125905424130181) (lf 125905424130181)) (lf 134154714497220) (lf 140203773386943) (lf 9297996781644673400884)) (node (lf 104465350049934) (lf 8657838161) (lf 3195179) (lf 9150666050922397696102))))) (node (node (node (node (node (lf 286725) (lf 76974940848136) (lf 286725) (lf 286725)) (lf 11363716799950966136868) (lf 123710025113761) (lf 3522869)) (node (node (lf 87970460827784) (lf 8191345237617185357836) (lf 87970460827784) (lf 87970460827784)) (lf 35738221912093) (lf 893035) (lf 900805697581842456)) (node (node (lf 88521357615247) (lf 140751448047696) (lf 88521357615247) (lf 88521357615247)) (lf 1459221259480481796) (lf 8389566565) (lf 8412724189696705167388)) (node (node (lf 8412526040113757855906) (lf 127558247841886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 118211661586583) (lf 70927023841393) (lf 1080973873812209716))) (node (node (node (lf 4630585349) (lf 120955406614536) (lf 4630585349) (lf 4630585349)) (lf 1564839) (lf 59930162274341) (lf 3342661)) (node (node (lf 10671546515) (lf 108861181181966) (lf 10671546515) (lf 10671546515)) (lf 103915996946589) (lf 15906676909) (lf 9150593950447406153752)) (node (node (lf 1318945) (lf 9445723842328297963546) (lf 1318945) (lf 1318945)) (lf 128106595131529) (lf 8658034793) (lf 1144024267119116318)) (node (node (lf 31338833158153) (lf 8191345275000580702288) (lf 31338833158153) (lf 31338833158153)) (lf 12691900407449786155032) (lf 70926620958785) (lf 9150593972437638709312))) (node (node (node (lf 11208351879) (lf 107761535320076) (lf 11208351879) (lf 11208351879)) (lf 12953526441) (lf 131407277777123) (lf 3277145)) (node (node (lf 50031738724379) (lf 127554087092256) (lf 50031738724379) (lf 50031738724379)) (lf 12953575583) (lf 139654084812974) (lf 8855211860285916020764)) (node (node (lf 123705863938201) (lf 8191345248612301635616) (lf 123705863938201) (lf 123705863938201)) (lf 5436465223) (lf 2072701) (lf 9150620980841263448104)) (node (lf 1044936279962452104) (lf 53332690001951) (lf 3547567) (lf 1144037464077221984))) (node (node (node (lf 1171471) (lf 107761535320076) (lf 1171471) (lf 1171471)) (lf 1126004373065261210) (lf 66527500754985) (lf 3252619)) (node (node (lf 33537319477261) (lf 2097280) (lf 33537319477261) (lf 33537319477261)) (lf 106115691421857) (lf 132507057856721) (lf 900825489059872796)) (node (node (lf 55528894341157) (lf 129755526299716) (lf 55528894341157) (lf 55528894341157)) (lf 1712329) (lf 9445872513900345131228) (lf 1135017068803883052)) (node (lf 129753983254668) (lf 53332690051105) (lf 3293455) (lf 8855473106447699329120)))) (node (node (node (node (lf 548871) (lf 84671522357256) (lf 548871) (lf 548871)) (lf 134702859460773) (lf 1013431976714698912) (lf 3506491)) (node (node (lf 114359947853960) (lf 9445732841830971326476) (lf 114359947853960) (lf 114359947853960)) (lf 68723570810925) (lf 68726792478821) (lf 900818891721572376)) (node (node (lf 122606352326807) (lf 140752387571806) (lf 122606352326807) (lf 122606352326807)) (lf 12027664488512300269574) (lf 16980582645) (lf 9371954881531346681884)) (node (node (lf 8412526040113757855876) (lf 130857453863016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6510272597) (lf 70927023808609) (lf 8265006138411358617658))) (node (node (node (lf 9463472261) (lf 9445723832432693313544) (lf 9463472261) (lf 9463472261)) (lf 1515577) (lf 130307497681061) (lf 3162443)) (node (node (lf 14429642887) (lf 127552879132686) (lf 14429642887) (lf 14429642887)) (lf 9298023808194401697964) (lf 62129856897071) (lf 7822176177757792567324)) (node (node (lf 35736342749209) (lf 90170691190816) (lf 35736342749209) (lf 35736342749209)) (lf 876635) (lf 141303956185273) (lf 8265006128515753967656)) (node (node (lf 10920940896786378424328) (lf 9445732879214366670928) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 6376087579) (lf 141304359002305) (lf 9298239982621621616704))) (node (node (node (lf 1122313) (lf 127552744914956) (lf 1122313) (lf 1122313)) (lf 16711622825) (lf 128108608413863) (lf 3162463)) (node (node (lf 102814874558611) (lf 120957285662756) (lf 102814874558611) (lf 102814874558611)) (lf 17114325179) (lf 62129856946281) (lf 6862999529118679597084)) (node (node (lf 15100813465) (lf 107763145932836) (lf 15100813465) (lf 15100813465)) (lf 6375989319) (lf 68726792364093) (lf 8264952087519248678956)) (node (lf 1342130966965354530) (lf 105785658228184424395685918) (lf 3227913) (lf 1144040762612105318))) (node (node (node (lf 11745353871) (lf 122055186694156) (lf 11745353871) (lf 11745353871)) (lf 35738222026805) (lf 66528037642281) (lf 3539321)) (node (node (lf 103914654638235) (lf 127555966140476) (lf 103914654638235) (lf 103914654638235)) (lf 141300197728417) (lf 1153054011597586640) (lf 9298023790048298139676)) (node (node (lf 125905424130211) (lf 122059079008326) (lf 125905424130211) (lf 125905424130211)) (lf 14430150867) (lf 2089087) (lf 9372062976718496792620)) (node (lf 3154436111) (lf 70925010329681) (lf 3440927) (lf 9372026976508780085344)))) (node (node (node (node (lf 1204357) (lf 114358336749576) (lf 1204357) (lf 1204357)) (lf 134152768102564) (lf 7181492323) (lf 3440961)) (node (node (lf 14161240211) (lf 1163278) (lf 14161240211) (lf 14161240211)) (lf 103916399665325) (lf 13429734148749317144620) (lf 1144024266716463128)) (node (node (lf 87421577519247) (lf 120956614574106) (lf 87421577519247) (lf 87421577519247)) (lf 126458200129735) (lf 16980549861) (lf 8855473069064303984668)) (node (node (lf 11342766243) (lf 8117504248913009967172) (lf 11342766243) (lf 11342766243)) (lf 6510272537) (lf 70927023611969) (lf 9298167921729048674362))) (node (node (node (lf 1006706695) (lf 6051171644292049518604) (lf 1006706695) (lf 1006706695)) (lf 4362543129) (lf 128108474179749) (lf 3178833)) (node (node (lf 2214797321) (lf 1261594) (lf 2214797321) (lf 2214797321)) (lf 1564735) (lf 110621361578709332567638062) (lf 8855193845887406506012)) (node (node (lf 10805829789) (lf 114359947362336) (lf 10805829789) (lf 10805829789)) (lf 1941713) (lf 136905574121656) (lf 1117002670025932840)) (node (node (lf 101716168319113) (lf 9445777921807710224476) (lf 101716168319113) (lf 101716168319113)) (lf 12839492374438441861204) (lf 9482770506747171700960) (lf 9372081002112122585152))) (node (node (node (lf 13490135177) (lf 8191048000041778364428) (lf 13490135177) (lf 13490135177)) (lf 4094124059) (lf 1071984270166999206) (lf 3457381)) (node (node (lf 102265051635858) (lf 1605700) (lf 102265051635858) (lf 102265051635858)) (lf 9371810785588751483038) (lf 70926084202577) (lf 8855247889082935050268)) (node (node (lf 303139) (lf 129753378816036) (lf 303139) (lf 303139)) (lf 7449731087) (lf 141304224768189) (lf 900825490133614636)) (node (lf 4094009357) (lf 123160269340830) (lf 3244301) (lf 1144052857240010876))) (node (node (node (lf 14026924173) (lf 7231970430594467725324) (lf 14026924173) (lf 14026924173)) (lf 33539064504365) (lf 136904835915945) (lf 3416479)) (node (node (lf 990895282651873420) (lf 122058944790596) (lf 990895282651873420) (lf 990895282651873420)) (lf 1153027620231151776) (lf 2007251) (lf 1080973872201596956)) (node (node (lf 95119098552453) (lf 127557308317776) (lf 95119098552453) (lf 95119098552453)) (lf 6241820741) (lf 141304358887615) (lf 8265096203806836424750)) (node (lf 61027123585039) (lf 6510321697) (lf 3457321) (lf 8855473108646722584676)))) (node (node (node (node (lf 1335443) (lf 9445426594857286320136) (lf 1335443) (lf 1335443)) (lf 1396149973103722518) (lf 1876069) (lf 3195205)) (node (node (lf 10268893331) (lf 129751902421006) (lf 10268893331) (lf 10268893331)) (lf 139100906021021) (lf 16980517101) (lf 8265105198911463276568)) (node (node (lf 122608365592719) (lf 130852219371546) (lf 122608365592719) (lf 122608365592719)) (lf 128106595147973) (lf 16443547829) (lf 9298275991627431346204)) (node (node (lf 15503515811) (lf 8560280149878373056580) (lf 15503515811) (lf 15503515811)) (lf 8120868889) (lf 70926889525345) (lf 1144024269400817728))) (node (node (node (lf 10134560903) (lf 87970325725196) (lf 10134560903) (lf 10134560903)) (lf 12953526453) (lf 9003056068993060733092) (lf 3293521)) (node (node (lf 101165808427158) (lf 140747824168986) (lf 101165808427158) (lf 101165808427158)) (lf 4228341791) (lf 140203907735727) (lf 7084324429206577840156)) (node (node (lf 12953329823) (lf 130852622024736) (lf 12953329823) (lf 12953329823)) (lf 1613965) (lf 17114833147) (lf 8486529186987256873000)) (node (lf 828755251310133384) (lf 15101305045) (lf 9482770504547611443392) (lf 1026943873765376096))) (node (node (node (lf 147336437276676) (lf 6936696424625011425292) (lf 147336437276676) (lf 147336437276676)) (lf 138001394393243) (lf 66527500755045) (lf 3309933)) (node (node (lf 51129505521691) (lf 1818718) (lf 51129505521691) (lf 51129505521691)) (lf 96718788228421268288241696) (lf 132507192107241) (lf 900822190524940316)) (node (node (lf 1351717) (lf 114362363281476) (lf 1351717) (lf 1351717)) (lf 184725470322766) (lf 141304224653501) (lf 9371810775139363586092)) (node (lf 59926403915789) (lf 1843297) (lf 3162383) (lf 8855446078252865290324))) (node (node (node (lf 10805682313) (lf 8117504218126684389388) (lf 10805682313) (lf 10805682313)) (lf 68723570860077) (lf 9150666052579048063144) (lf 131954818023491)) (node (node (lf 52229017165839) (lf 140750642741316) (lf 52229017165839) (lf 52229017165839)) (lf 581699) (lf 137455329886418) (lf 8265096193911231774748)) (node (node (lf 99517413499013) (lf 127558113624156) (lf 99517413499013) (lf 99517413499013)) (lf 134155184283844) (lf 1153061709118554302) (lf 8265006135112823734324)) (node (lf 130854635823270) (lf 6510223393) (lf 3309867) (lf 9298276037806919712880))))) (node (node (node (node (node (lf 548869) (lf 9445363544462503018504) (lf 548869) (lf 548869)) (lf 1387172460931514421) (lf 141302345490593) (lf 3359031)) (node (node (lf 114358739894408) (lf 8560280119092047478796) (lf 114358739894408) (lf 114358739894408)) (lf 68723839311917) (lf 909419) (lf 8264843990133075312664)) (node (node (lf 105014166282395) (lf 127558113624156) (lf 105014166282395) (lf 105014166282395)) (lf 14295834821) (lf 8389566549) (lf 8855446047466539712540)) (node (node (lf 8412490009117514285188) (lf 129757271130206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 122609976533143) (lf 70927023841377) (lf 1144024268595511348))) (node (node (node (lf 2483134469) (lf 122054918258696) (lf 2483134469) (lf 2483134469)) (lf 1564823) (lf 107598678076773038304280612) (lf 3162439)) (node (node (lf 14429642899) (lf 114358739402766) (lf 14429642899) (lf 14429642899)) (lf 139100905971885) (lf 16980484269) (lf 7822131141761518780444)) (node (node (lf 18144022470681) (lf 8560289133987883630618) (lf 18144022470681) (lf 18144022470681)) (lf 1044949476249731208) (lf 13872528070710125199416) (lf 8486511167091189219358)) (node (node (lf 57727112224777) (lf 8560280156475442823248) (lf 57727112224777) (lf 57727112224777)) (lf 6376104027) (lf 70926084087873) (lf 9298167925027583557696))) (node (node (node (lf 13355835527) (lf 108861046964236) (lf 13355835527) (lf 13355835527)) (lf 12953526425) (lf 128108608643271) (lf 3195229)) (node (node (lf 10404368998033204142098) (lf 129753110380576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 17114341567) (lf 1144046262788341934) (lf 9297933718055750565916)) (node (node (lf 12953329821) (lf 8560280130087163756576) (lf 12953329821) (lf 12953329821)) (lf 6376005711) (lf 70926889492573) (lf 9150666016837537234984)) (node (lf 1342104577880981538) (lf 105785658228184424664186958) (lf 3383707) (lf 1080989268317175908))) (node (node (node (lf 1216014782356905990) (lf 108861046964236) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 137451571470490) (lf 66528037642341) (lf 3408249)) (node (node (lf 51129505521677) (lf 114361826410556) (lf 51129505521677) (lf 51129505521677)) (lf 141300197744801) (lf 1085498367919587536) (lf 7822284264148849655836)) (node (node (lf 88255274378863047984037892) (lf 130855037943876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1843409) (lf 9445872513900345000124) (lf 1144024268058640428)) (node (lf 129754989961356) (lf 6510338129) (lf 3326223) (lf 9298194964217533874272)))) (node (node (node (node (lf 286739) (lf 90169080578056) (lf 286739) (lf 286739)) (lf 103366442524836) (lf 9445746397716005126304) (lf 3350935)) (node (node (lf 1204243) (lf 9445777877827245113356) (lf 1204243) (lf 1204243)) (lf 68723570745373) (lf 68726792478765) (lf 8265006119719660945432)) (node (node (lf 105014166282383) (lf 140753058660456) (lf 105014166282383) (lf 105014166282383)) (lf 12027736546106338197510) (lf 16712114405) (lf 8486529180390187106332)) (node (node (lf 3154452519) (lf 130857722298476) (lf 3154452519) (lf 3154452519)) (lf 8120885333) (lf 70927023808577) (lf 9298023806540972556346))) (node (node (node (lf 11074084997) (lf 9445732839631948070920) (lf 11074084997) (lf 11074084997)) (lf 4362543157) (lf 130307766132901) (lf 3195211)) (node (node (lf 7895918115861830975622) (lf 129751902421006) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9298023808194401632412) (lf 61030076833839) (lf 8264898035527627112476)) (node (node (lf 53328528793625) (lf 103364830920736) (lf 53328528793625) (lf 53328528793625)) (lf 1486246157188972610) (lf 140754200461544) (lf 1008916278968844328)) (node (node (lf 92919941079177) (lf 9445777915210640457808) (lf 92919941079177) (lf 92919941079177)) (lf 1810525) (lf 141304358904001) (lf 9372026958916594040896))) (node (node (node (lf 1188963496369373188) (lf 140746884644876) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 16711622809) (lf 131407143526599) (lf 3318163)) (node (node (lf 837756402579759250) (lf 127554355527716) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819226783) (lf 70926084202605) (lf 7084360458003596869660)) (node (node (lf 123708011454617) (lf 108862657576996) (lf 123708011454617) (lf 123708011454617)) (lf 5302181903) (lf 114852675792889672658419772) (lf 9297969755648862617644)) (node (lf 1417261) (lf 140202833862871) (lf 3326217) (lf 1117024662405972080))) (node (node (node (lf 95668115988614) (lf 127552744914956) (lf 95668115988614) (lf 95668115988614)) (lf 35738222026797) (lf 132506789404901) (lf 3187075)) (node (node (lf 103914386186381) (lf 129754989428796) (lf 103914386186381) (lf 103914386186381)) (lf 141300197695649) (lf 1007715) (lf 9371810766343270563868)) (node (node (lf 99517413499043) (lf 127556637229126) (lf 99517413499043) (lf 99517413499043)) (lf 14430134419) (lf 70927023726687) (lf 9372080991117006307372)) (node (lf 4228243471) (lf 53332689952801) (lf 3490079) (lf 9298276029010826690656)))) (node (node (node (node (lf 1335429) (lf 120955406614536) (lf 1335429) (lf 1335429)) (lf 516153) (lf 15504023779) (lf 3522881)) (node (node (lf 115459056910483) (lf 103363622961166) (lf 115459056910483) (lf 115459056910483)) (lf 103916399665309) (lf 13429788193594314407980) (lf 7896161310237346398232)) (node (node (lf 105014032031887) (lf 122056126218266) (lf 105014032031887) (lf 105014032031887)) (lf 117661167575174) (lf 16980549845) (lf 9150620974244193681436)) (node (node (lf 11745435815) (lf 8191291225207982391364) (lf 11745435815) (lf 11745435815)) (lf 8120885273) (lf 70926889590897) (lf 1008916280579457088))) (node (node (node (lf 4764803079) (lf 78074720927756) (lf 4764803079) (lf 4764803079)) (lf 8120705081) (lf 134706081079461) (lf 3211601)) (node (node (lf 88520954929289) (lf 103364428267546) (lf 88520954929289) (lf 88520954929289)) (lf 4362592315) (lf 110621361578709332299202606) (lf 9150341751067296202780)) (node (node (lf 106113677910173) (lf 120957017227296) (lf 106113677910173) (lf 106113677910173)) (lf 1712269) (lf 140754200363192) (lf 1144024267790204968)) (node (lf 128105521160357) (lf 12839366271999406669852) (lf 9482770506747171700928) (lf 1008922878186094676))) (node (node (node (lf 13490266249) (lf 8559982881516640485388) (lf 13490266249) (lf 13490266249)) (lf 11585104751533025091610) (lf 1044962122311188646) (lf 3359079)) (node (node (lf 102265185853586) (lf 1622086) (lf 102265185853586) (lf 102265185853586)) (lf 1581121) (lf 62129722695761) (lf 9150395794262824747036)) (node (node (lf 11208532131) (lf 130852890460196) (lf 11208532131) (lf 11208532131)) (lf 1712209) (lf 139105067180221) (lf 8265006130714777223212)) (node (lf 7315365933) (lf 139653010940062) (lf 3260685) (lf 8265105231896812109908))) (node (node (node (lf 10805698697) (lf 8117414146134136815628) (lf 10805698697) (lf 10805698697)) (lf 33539064504349) (lf 128108608430249) (lf 3539325)) (node (node (lf 990895282853224588) (lf 127556503011396) (lf 990895282853224588) (lf 990895282853224588)) (lf 1153027620231119008) (lf 2056419) (lf 1117002669220626460)) (node (node (lf 99517145063557) (lf 129756331606096) (lf 99517145063557) (lf 99517145063557)) (lf 120960574963908) (lf 141304358756543) (lf 7084387492795500675124)) (node (lf 131403384938639) (lf 70925010313297) (lf 3522857) (lf 9150621013826612281444)))) (node (node (node (node (lf 89070240841860) (lf 90169080578056) (lf 89070240841860) (lf 89070240841860)) (lf 1564857) (lf 59930430971973) (lf 3227973)) (node (node (lf 10671562903) (lf 87970459942926) (lf 10671562903) (lf 10671562903)) (lf 106115557138605) (lf 139104396091565) (lf 9150548914451132366872)) (node (node (lf 7010483411371519295630) (lf 8117504225823265783834) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 110514274869385) (lf 16443416757) (lf 9372062967922403770396)) (node (node (lf 15503581351) (lf 9445723865418042146884) (lf 15503581351) (lf 15503581351)) (lf 8120967193) (lf 70926889525313) (lf 8265096213702441074752))) (node (node (node (lf 11208302727) (lf 90169349013516) (lf 11208302727) (lf 11208302727)) (lf 12416622761) (lf 9003074083391570215076) (lf 3342673)) (node (node (lf 101165338640520) (lf 1310752) (lf 101165338640520) (lf 101165338640520)) (lf 4228243487) (lf 140203773452463) (lf 900814493943431196)) (node (node (lf 15100813471) (lf 140748226822176) (lf 15100813471) (lf 15100813471)) (lf 1941725) (lf 16980598971) (lf 8855464068462118993960)) (node (lf 1044936279962468516) (lf 139103322218653) (lf 9482761497348356702400) (lf 1080987069293920352))) (node (node (node (lf 147337511018500) (lf 7674566187574735667212) (lf 147337511018500) (lf 147337511018500)) (lf 138001528610971) (lf 57731273498665) (lf 3285391)) (node (node (lf 33537051025421) (lf 1900648) (lf 33537051025421) (lf 33537051025421)) (lf 11806492703664705601568) (lf 141303419363565) (lf 7822257242551085383708)) (node (node (lf 29140078370853) (lf 120959433146436) (lf 29140078370853) (lf 29140078370853)) (lf 1513271053890756686) (lf 141304224522429) (lf 954873083708735532)) (node (lf 59927477723149) (lf 6510338141) (lf 3211535) (lf 9150593983432754987092))) (node (node (node (lf 14026907785) (lf 8191291194421656813580) (lf 14026907785) (lf 14026907785)) (lf 35738221977645) (lf 8855486620552901755048) (lf 1080987063388209219)) (node (node (lf 52228882915343) (lf 120959567364166) (lf 52228882915343) (lf 52228882915343)) (lf 1613893) (lf 8389599349) (lf 8412670146501176623132)) (node (node (lf 125906229502117) (lf 129757136912476) (lf 125906229502117) (lf 125906229502117)) (lf 1761367) (lf 1153061709118423230) (lf 9298023803242437673012)) (node (lf 130853629116558) (lf 70925010214945) (lf 3391797) (lf 9372063014101892137072))))) (node (node (node (node (node (lf 155655) (lf 78074452492296) (lf 155655) (lf 155655)) (lf 103916265447589) (lf 141302345474209) (lf 3424567)) (node (node (lf 114359947870348) (lf 9445723834631716569100) (lf 114359947870348) (lf 114359947870348)) (lf 68723839311901) (lf 1941613) (lf 8264898033328603856920)) (node (node (lf 122606352326811) (lf 129757136912476) (lf 122606352326811) (lf 122606352326811)) (lf 125908377215173) (lf 8389566517) (lf 9150593952646429409308)) (node (node (lf 8412526037914533249156) (lf 130856782774366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 122060220809366) (lf 70927023841345) (lf 8486511179185817124916))) (node (node (node (lf 4630618117) (lf 127552476479496) (lf 4630618117) (lf 4630618117)) (lf 1368215) (lf 128108474425541) (lf 3227975)) (node (node (lf 10671546503) (lf 120955809267726) (lf 10671546503) (lf 10671546503)) (lf 139100905971869) (lf 1135039063399366828) (lf 9150296715071022415900)) (node (node (lf 35736342749213) (lf 9445732849527552720922) (lf 35736342749213) (lf 35736342749213)) (lf 745551) (lf 141303956283625) (lf 8855446048566051340318)) (node (node (lf 10920940896786378440740) (lf 9445723872015111913552) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 8255152219) (lf 141304359002361) (lf 9371954901322555981888))) (node (node (node (lf 13355901063) (lf 114358605185036) (lf 13355901063) (lf 13355901063)) (lf 16711688377) (lf 131407277777095) (lf 3277149)) (node (node (lf 10404369013426366930962) (lf 1343524) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819325103) (lf 139654017630382) (lf 9371720694350722990108)) (node (node (lf 15100813469) (lf 9445723845626832846880) (lf 15100813469) (lf 15100813469)) (lf 7449747535) (lf 70926889492541) (lf 6862999537914772619308)) (node (lf 1342130966160048162) (lf 105784551419033653416149022) (lf 3178761) (lf 1117018065336205412))) (node (node (node (lf 1216014783430647814) (lf 114358605185036) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 137451705688218) (lf 62129454227497) (lf 3449251)) (node (node (lf 51131384602653) (lf 120958896275516) (lf 51131384602653) (lf 51131384602653)) (lf 106115557171361) (lf 1153054011731837136) (lf 8265006121918684200988)) (node (node (lf 95119098552483) (lf 114362497499206) (lf 95119098552483) (lf 95119098552483)) (lf 1974481) (lf 9445872513899808129212) (lf 9298167914032467279916)) (node (lf 1062952877763625100) (lf 8657838175) (lf 3162395) (lf 9150666047623862812768)))) (node (node (node (node (lf 548883) (lf 1114120) (lf 548883) (lf 548883)) (lf 1098981675520925860) (lf 1153045214430625952) (lf 3375425)) (node (node (lf 10403111059) (lf 84671925010446) (lf 10403111059) (lf 10403111059)) (lf 106115557187765) (lf 68726792429613) (lf 954873082366558232)) (node (node (lf 122606352326799) (lf 8560009910810986151962) (lf 122606352326799) (lf 122606352326799)) (lf 127008023060679) (lf 16712114389) (lf 8855464061865049227292)) (node (node (lf 6912548903) (lf 8560172059089269456956) (lf 6912548903) (lf 6912548903)) (lf 5839167513) (lf 70927023743073) (lf 1144024268998164538))) (node (node (node (lf 13221568645) (lf 9445777875628221857800) (lf 13221568645) (lf 13221568645)) (lf 8120639541) (lf 134705812644037) (lf 3244363)) (node (node (lf 1253401) (lf 130851414065166) (lf 1253401) (lf 1253401)) (lf 9298010295745849426076) (lf 110621361578709332567834702) (lf 8412471988117571960860)) (node (node (lf 53330676293663) (lf 107762877497376) (lf 53330676293663) (lf 53330676293663)) (lf 1712325) (lf 1153058410180968632) (lf 1026930677478359080)) (node (node (lf 128104447402149) (lf 8560289170271767347292) (lf 128104447402149) (lf 128104447402149)) (lf 53332555816989) (lf 141304224751841) (lf 9298276011418640646208))) (node (node (node (lf 1188972292462395396) (lf 84671790792716) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 9150449853405299277976) (lf 127008828350631) (lf 3342687)) (node (node (lf 86871888846994) (lf 129753378816036) (lf 86871888846994) (lf 86871888846994)) (lf 17114325167) (lf 62129856946257) (lf 900818891990007836)) (node (node (lf 15101075617) (lf 120957285662756) (lf 15101075617) (lf 15101075617)) (lf 7449862223) (lf 114852675792889672658288700) (lf 7084387488397454164012)) (node (lf 3020201997) (lf 140202699579551) (lf 3178765) (lf 1144046260170244208))) (node (node (node (lf 9597722761) (lf 129751768203276) (lf 9597722761) (lf 9597722761)) (lf 35738222026781) (lf 136905372803303) (lf 3219847)) (node (node (lf 121508719763613) (lf 140750105870396) (lf 121508719763613) (lf 121508719763613)) (lf 869299194305118368) (lf 2056437) (lf 1008916278163537948)) (node (node (lf 125906229436579) (lf 129755660517446) (lf 125906229436579) (lf 125906229436579)) (lf 117661972979858) (lf 141304358985967) (lf 954873083842953262)) (node (lf 7449468943) (lf 6510321745) (lf 3309861) (lf 9372063005305799114848)))) (node (node (node (node (lf 1204359) (lf 129751499767816) (lf 1204359) (lf 1204359)) (lf 466983) (lf 15504007331) (lf 3547567)) (node (node (lf 2080579607) (lf 107761669537806) (lf 2080579607) (lf 2080579607)) (lf 103916399599773) (lf 13429788193594314358828) (lf 8265096191712208519192)) (node (node (lf 122606218076303) (lf 127553684439066) (lf 122606218076303) (lf 122606218076303)) (lf 126457260597382) (lf 16980549813) (lf 9150666010240467468316)) (node (node (lf 11342766215) (lf 8560226106682844512324) (lf 11342766215) (lf 11342766215)) (lf 8120967253) (lf 70926889590881) (lf 1080973874617516096))) (node (node (node (lf 4764852231) (lf 7231763265011608305676) (lf 4764852231) (lf 4764852231)) (lf 3825541145) (lf 130307497435301) (lf 3244369)) (node (node (lf 101715631349897) (lf 107762474844186) (lf 101715631349897) (lf 101715631349897)) (lf 4362592303) (lf 140203907735783) (lf 6641602571436743295004)) (node (node (lf 123705863954589) (lf 122056528871456) (lf 123705863954589) (lf 123705863954589)) (lf 1810629) (lf 8523849851) (lf 8855446054063609479208)) (node (lf 128104447385737) (lf 12839492374438441861148) (lf 9482770506747171569856) (lf 1144030867007455316))) (node (node (node (lf 7379454317793297612932) (lf 9445426597056309575692) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 105016045559963) (lf 1908841) (lf 3539303)) (node (node (lf 1286173) (lf 1704016) (lf 1286173) (lf 1286173)) (lf 11806208975238779568160) (lf 70926084186193) (lf 9297969746852769595420)) (node (node (lf 15235063971) (lf 7231970443788607258660) (lf 15235063971) (lf 15235063971)) (lf 1513271053890756686) (lf 141304224719085) (lf 9150449846254446313516)) (node (lf 7315234829) (lf 1144037465621446814) (lf 3293453) (lf 9150548947436481200212))) (node (node (node (lf 14026924169) (lf 7674728317161321299980) (lf 14026924169) (lf 14026924169)) (lf 68723570860085) (lf 136904835899561) (lf 3383707)) (node (node (lf 1302559) (lf 129755526299716) (lf 1302559) (lf 1302559)) (lf 1153027620096901280) (lf 2056403) (lf 1135017067730141212)) (node (node (lf 125906229469349) (lf 130855843250256) (lf 125906229469349) (lf 125906229469349)) (lf 134155184283858) (lf 140204578824415) (lf 8264979113515059462196)) (node (lf 131404458745999) (lf 53332555735073) (lf 3162411) (lf 9150666049822886068324)))) (node (node (node (node (lf 872488965) (lf 107761266884616) (lf 872488965) (lf 872488965)) (lf 1515687) (lf 59930430971941) (lf 3260741)) (node (node (lf 10268893319) (lf 90169483231246) (lf 10268893319) (lf 10268893319)) (lf 106115557138589) (lf 16175177901) (lf 8486511163792654336024)) (node (node (lf 8191210140627843104918) (lf 8191345245313766752282) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128107132035271) (lf 9298276040562678857908) (lf 9372080982320913285148)) (node (node (lf 15503515783) (lf 8560289157077627813956) (lf 15503515783) (lf 15503515783)) (lf 1549304248956272724) (lf 70926621089889) (lf 8486511185782886891584))) (node (node (node (lf 13355786375) (lf 1146892) (lf 13355786375) (lf 13355786375)) (lf 12416622745) (lf 1892455) (lf 3211609)) (node (node (lf 828750302635278472) (lf 103364830920736) (lf 828750302635278472) (lf 828750302635278472)) (lf 12953575611) (lf 139654084813030) (lf 7822194192156302082076)) (node (node (lf 123708011454623) (lf 8117414157129253093408) (lf 123708011454623) (lf 123708011454623)) (lf 1810573) (lf 17114816699) (lf 9150611973642008690728)) (node (lf 1044928033423917192) (lf 139103053717661) (lf 3252619) (lf 1117015866312949856))) (node (node (node (lf 147337511141389) (lf 8560009903114404757516) (lf 147337511141389) (lf 147337511141389)) (lf 104466222637210) (lf 66528037642343) (lf 3309935)) (node (node (lf 51129237069837) (lf 1933420) (lf 51129237069837) (lf 51129237069837)) (lf 11806492703664705568800) (lf 132507192074449) (lf 8264979100320919928860)) (node (node (lf 55528357437477) (lf 122058944790596) (lf 55528357437477) (lf 55528357437477)) (lf 1513271053890756686) (lf 139104664527037) (lf 1008916279237279788)) (node (lf 103915460010125) (lf 53332690051153) (lf 3244303) (lf 9298167936022699835476))) (node (node (node (lf 14027071629) (lf 8560226075896518934540) (lf 14027071629) (lf 14027071629)) (lf 35738221977629) (lf 9150666052578913616040) (lf 5829873772398985314328)) (node (node (lf 86441664369572614550798358) (lf 120960238452816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1459221260487139394) (lf 8121131109) (lf 9150539909450900865052)) (node (node (lf 125906229436549) (lf 130856648556636) (lf 125906229436549) (lf 125906229436549)) (lf 6376054855) (lf 2105473) (lf 954873084245606452)) (node (lf 130854635823246) (lf 141302345490653) (lf 3424565) (lf 9372081028500401651824))))))
set_option maxRecDepth 524288 in
private def p16919 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x270605b89c0953f0e140564a9d88420c0a54dc15f06052a6629187dc8bd317040e340a78ae20f42051c0a3014e00722f0c5e90bc2019254bc153038d10f627c843c8627111c1894a9593ca0c52214c15708512a4e233804e8747148405783a2952307bc0e34a8f86e60c02546c15500392a2e24a832b076d29fe2b885b89483179c1d480c5001e181a4e4c0330099271e00f805a9373009c18049b586fe199a4d3c4470981110e0198064885310a422184188d2b00cc0334673808a01b2338c05306290eae29f82cb04c103f607e83ab000f001c032466f888e0c5a336c045134d199e01b830a8cc700cc2e789c300cd00260338009038d19861be830a8cbf007c545465d86860d6a329c2f914fd00f617c803c8c2f0e7434a430185f20c0217fc2f905fd0c0e17c8302861b0bec186430b85f60c2a306c2b5136917d630b85f48437199c10d45e58c1a1792315c66f0c55192e33086528c8719cc33846418cba190a317c6630c81189e33186268c0f19b4303462d8cda192a196c62f065918ae316832c8c0f18ac196421b8c0e086a326c34d138d183e1b68a408b5b16b44e445c98a1226e223bc4770c1d16fe30d85c8885f193432f4427884e10bc27d44b38ada12ca01ec02703b6108c2df403b807600f41144a8b94a60134475c23711d5195632a81a695130e3c02645cd8c1a17322ecc5d90c1a18f41ad4a878a960eda0c5c03511fd060e0da8228802b062c00a8182923f044c11441b9837208a2304c21b0c2e18222e8c66f0ba1191e323865d0c3d214e48f888301c2214a48fc0dd01d2247a542c54b09292a0e2b981f709852a06164826291ff02cc0264847908e03a447f4651803206122f6c6510bd929fe013841d0b7d29f61f983b494f7191431a46598cb219bc31a4a438bb2183431e8a4294f30dcc50e4a77844a0bba53ac5b90b66091c1774a73832a07ea538c24d045129be0878a51880a2942536c57907a929ae2b884c294d314f41304a67848a0bba532c3e1076d298e12182f094c318342ec46458cde191252fc06d0072022a1ffc57107fe0f5252ec3fd06c1296e1fc836094b31764306863d06c1295e00f805c94930ca45244a55893e126c15845298a5213ea529c01f009d17a632e85e894a315c41ea4559805e015a2a9c5530ab213ea527c03f063a0c5a526c693073a1f42525c19d03f529264d5805c948f0b941768228935726f424a494387de0fec4a149a7888e0c6c18b49a387ce268c1f283ef1361268e1f389a707ba26aa1f3c3e707f20fc44d14a4583320c5a208c18f0821290e1fb83608cb7193432d403180620c22520c0a5070d18161658604947f092c0e04a3d847e08422edc5db0cda171a51dc85901be24d2090c221043a0482318c631065928e617c802706b20c0451bc61b0c6928d60138a3380ba0d64518c5d90c1a18f2517c2c904bd172e33185ca945b03a44894a2b8cde1962514c9f70409273612689cc944f0b142d682f4944b03944894a23849614ba1d5c3ab01fa0312510c14505e5186e337861a86f3143c1bc4a1f8bce173a50ec2f91433009c50c805a94370be402e8a198602285e2ec860d0c45285631386630bbd284e325866d0c65185630a86170ce917fe33385fe94230b340fc48b781be22da507c61105ad283612589f494170b3c26049c984860b1417848eb834e086c4e485f08c0703a447545c38b86180a504c2a10476281e28b82108be719842f94a05893a159a501c23b042128062fe866489eb13d42b148b5916a037c47349ff8a2e15924fec5c30c292516490888501b225124fdc2bf04bd27e628882410a5d27de30885fd8ce617f2302c53f0af917162e28605043527d6285852e93e7039445849f1815a08a24f7c0df01b223024f6c53f09f527ae0e781d110dd1d1629f87448cef254c0eb88608cab195433b85f083ff075c241849483fb07f411181fe849309244f4c0a1017906860aa81a086f30dac1bc4569820a040411445678ad213bc2b349e78a7a09924f2c0a113c70dac1c3460f8a1a1a6216fc2df0436272430747fd8336105c22942f789de13dc1bb40c186e6226205cc0c1044202e2179c2f7043a0bca3fdc24b0a1e14ca3f5c7a70fd616843f747a98f521fec2c387fc93c30b142be49df8492070230ec6630c391a8e12181c104460bc234ec2470a6918fe30d866f0c7d0dee125853486eb0dd4279837a8387028c0cc41bf837e087c0e14699849614ca1c6c38d0d321a741c586a293bb093429a469b849a14ca1c6c6950d360e3434b469587220e5c34a49db833a105422949d98a1a14b21e7c0a9079e0b441c384f70af917de33685f693af0be420e8023060516fe02e85d30b7e187418149d5883a124a2eac5d513a7197432349d185f2108c01483028bf700840d2804e8b8317042fd45ef8c4219342f745f98cde17e24dfc9bf0bf1273e01a804e939b142c29841bb849606ea4e5c24505e918963368624939319dc30249c7806e019a4e2c5cf138719b42ed49c1816a08a22f3c66d0bcd26fe33785dc937b196c32685d68ff3107c2494199833208a23a2c2cb04cd05e60b5817900391d0e15c812f05bd116622c87f908ce1d0a22cc45908ba1d1223ac19908ea0c3c22a49bb828203d24dcc22d02c609f410149b781420e1a4dac22d04d60b62208c4110881059e0b381730039) (q (ReplayFast.packedGroup 6 0x9c58e430b95120c2a5c8c34507be0d625c7c3710c2d2d061a28b4094f3039453c4b8d80462c725b9c347099e0d6a1a5c2fb074a0d2c3034ab9806a2ae231cc3b5068a274c31c4adb834a00845b9416582ca0c0a558c349160128061d28ada8777135432e429985322ac2182c3bb060a0dd2107c20f140219d2546c04915192ae61a58ab8887710ec19c84389717028405d454f8a72153a5c4c285091e15325c3c4ff08d2149611c8524941f17f45074615831a069a16dc23509fa09c429c82db0c2a1532107c5010405072628b820e838b142c29640c7858e130a006c5f70bce07240e2832b001a031a50fca3706b903161d480c5143e017a337c31f0cdd090628882410a652e1628e8a029707143c34d4b818aea04441ea4b7f81ca017a5bec02d040e06cc0c04b7b840e06d40c04b7987ee0d725b8c03516e2197225ac23f041905660ac801c895f011431d84b5085e0cac2574b7794f60eda328c0110ca11ff600c87fd062d2af60108abc96eb00fc18b4b73869200cc1ad8b7195f6013a5b7c08f0202033a5b6c23d04192dae0d681550301031606f80c496d3175402f4b67886a10ac27d44b58c7618cc217862d07920f1407b837d00da0c640f4843f09692d9609e806c96c70f7c1af4b61805e0c224d5c54b090226aa4e7c0230c6a18cc31b861b0c4a172c4e7830296bf0d1c267835c8ccf0d343334b0587f602cc5824a1b8e66286a5aec185002a055c10584fa95d726d401b8aeb0c512d6e1d480db01892d6607383e3074a2a1a249c35d0cb2124a5abc02306012cc61fc83588ccf18944e180370cce01941be8b308b7f00cc2df430d806a0c32323c3010c8e0eca5aac42d094d276e23689da96a70e04049836e96a3187417f4b4f8ab6129a597cb2f00bd2b160238ac481fb03f42e74b4d89b20d825a5c0dd01f918e631c83589693011418a40bf844a087405f4b0580660d24582804c968f00445644ac181a62b040674b4587f60d625a1c01b030d2d061f68358967f0d343334b3d86920d623a4c38707191d1e141828904f21dd235dc74704ea1adc13586ba84eb1d1c13782750e9123b60eb88ec96770d143a8c3e506b11d3e22384c103f201141c383188e8f1ae43a3827f0e9d1d3607782ac813f027c3ac874d04d61d4204fc09f0e9e09dc3a4409f84e20a043a3409b813e026c00e4b3980460132572c02700b92ade1a48066878303bc2ae83c081fb179c4e1835101f9286e20e83028fc3009c55b47d7806e2c4a3eac0a50039084e28e82128f8f0d2403447c587ca0d7e1a2835e8e6728dc1ad4731946e0bfa33ac50115c9170e2e186748e27118c3894617804e286a1cac033009d0e4e06e805e871f011c18b438d871a0e5430b8393071e1f7230bc7d707321f821cac39b0c2e0e543ea472f8e5e1cc43e284690f991cc6233846b0f8d1cbe398873308ca1cba59bc481068e181a59ac63516012cce07b837d07952cc607b83d2965f17541da4b2d874a0d143154a7d8752036c53e4b2b806e0c32594c3ef06b126ae4d58060964f041c1e94b258602191c1da4b2394620d72590c48303952c7e01a830a963b0fbc1b98359163728dc1804b1981be009c02d4453833a114a4dec011003206223fdc321007e19ba23bc4770ff60c2234cc5bb0b72142c34c4505804a107c4de42058a0a08cc1408204962f0ae416d42a7854e28f258ac51714792c4e1a4835b0c7a019a588c53b0af929961d28a64961f00940ed805c89a30d1c268835a8c4f189c32e4b0d81ca2bdc580435787ea134c1ab4b0b87f62c1447f4b0981ca016a583c34307f6062e0c58b0595f60d62061c5f90ba2120c0eb862b00be0174061800303952c0e2e88b030c6a0d62581c0350b9e174c31285cb009a0e4c18544438692110c1ac463d8bca18f2221c6331386110a580c3f706b12bf626a8afc95ff18cc1ab4afd80422af432e8afb8b9a18f24e7c9cf06192be653480d48c4f189c31b4af79462016a4dec493137a017257aca3100b92bce1d4862a95e3043c1ea49cf88ba273a577c01700ad2ba60118a8e8bdf146c57441658bde0592576c4830c0d193e01b834d00c90dfe1f480fb06a200dc1bf83c70c9e2bae2f28ac295d305f41074ae7890618aa0e3c483038d2afe0698abf019d2a863238aa095cb08bc2924ae383de1932570c22703f52b7e29f82cb0af519262f2864895bb0e2c1854a7d86e629f220bc19b082e056231fc0bb00ad06e6180863f074106c60d881b895b70d3c3034a17942e018256cc2c704c12b5e0fb806d05a2131a50cc0e514312b560fa81f70451046608c8ad3823608a2568c36d07112a861f18aa0959f0e041b74acd82de0072565c041008608a248fc115123d17861d480f90bc2031250cc2fb14312b2600c8186958f0e0c1b74ac5809208a2561c35101f60192560c2c904c12afe1648a68957b06944e74abb83ae194a55bca1700b511f6223847c9503144455b4a1986e6286229ec53d1501285e50b83029523073c5484ab986fe0c2a548c48502a62a424d3c4db134d2ade1208530956b006c0c24a538482084250ac30d142a19322dfc01f034a2a742df8a529567040c0364ab1858e29a2557c55709f500262eb85cf0b82270c0044aad847a0842555c5cf00c12aa6099806c954f169c2b24aa586a607bc34a4aa38a3a28f2550c3a50769) (ReplayFast.packedGroup 6 0x247654b83291239303e06a80cf01d609824d8c3f71361303637387090b0e1c2a5adcb2300b9001e07c800716b5302e14880d48fb71f742ca87da94cb0d0c1ac48e781ca239a416c01b019d20ae14086ce905320b441483eb105515a62b480ce80c3009c07480610a922992581c34316052b760138adc9637121458d4b458f7a16743ca48ff8c6a2d12303c3210629173631185cd11fd0ebe1d78606981303ec3274c07849a02ea320c43f0c81301616284c287170e2c59f4b1b804e2c6a601c267055512ae32684ab16552f1e069809309f5068602181a0923b0fec51a465d81d2037448e4547978e197224ac54709292ffe310842f0c762dca5fdc3510c0d2fde2a2849497e303dc068451b8a3628f22b1c5130ac5133656283850631124624084cd0921180e301890487670e941d94be781d2242223ec31f08f92b7602e8349006e173c51a86170c4a2b7224ac4cd09292f96187838c87ff0d2457a404d86a600cc2e785d31386172c032806707fe01324eac48313a92c6e1a98aff83de0026004805c95570dc44d5cb1b06b5197e53483ab0b71176607489aa898b15cc26243ff812e0af40f8865e801b094c06e800d155502f610f80bc861700d418540a791be029c0eb8aff11ae029c013861700ba2d5c2ec83730ba2236c47088d90c6a0ffc47184d714b52bfe05388d703ae2bfa5e0ca6112592bfe02c8aff1782009c32985d911c223743fd880e95ff22f457f88d495ef036457b45d9899e17625f1c195147d2d5e1a283e514692ce60d9819895ff0fec1a18a3495a717cc0d3498185d603ac0a8470f88d21c3a310c3470c4124f60138a1a926311c4272492d83ae01720f2c1e50ec11f16087806c8cab12ec25e847a8c43120425840a7814e01c441f4529899e2382245cbf717211046267834715fd0ffe08783fe873f08a40c1852908f50c361b983ef05f21f1431a848b165902c616082f0814f235c5ed8be7014e2f1446f80a7067e22f440780b10c6a186c57488d881632c041ad84cf12fd029e45e88df101e029c058804500460bf419f830d068a25e41fb8bf117f50c3601182f9179a0d642418635061a2cb446c430d963a25e2058c96b016224dc3a8848305f218d4596833f126902c64b584a9061a2d140118a1b0c6a186c4e880b112990c364b584a902b62d144b58023143602c446a41b9968225e2058c0230c6a186c18186370b9618cc3128035061a2ce40278411031e02c432a40a7901e237c1cf80a7117a011401182fd17f60df419f83fb125a188430e85c10c6e0d8426484d509ae24c405981b906e625ec4c084470ae213140f48bd09263008c5f2894e925b27445ab8373129d19060f484c4814f1904498892b0686274430c861d0c4a18dc58f837d068619741ac84d707b6029c49e46418c82274430e863718062d12320c18b12990e7e407802311be0bf45ff804502362f8c5fd837d070a0cfc49a8ae906e60fbc30f864113a60e7c29083ef06e62c7418083270992135426b83b3127224f42a1854b030615c42da892d05d22b4a5f1c04500460bf45fd837d067e0fec0598be303712ffe4078bff1179300e1a188d498032c744b44bff831623525fec37312f92fee18a8319088e0c920c5c3fb00460d0c0c54bf988a20c62180c37307de0c025fbc6350c362ba25fac02317e70d0c58e4acf959e13ea5f8c37d17cb02cc5f24bef87de0d825f6c5c1152d125624084949517039c545448b8656186c32282ff09160eca5f5c5770a812fa600d818897cf2f6c0454ad395aa01b40d08ad295c308945704be586e606e25f1c37311b12f86140820e97bf17e40e34bdd811e00724b5c343068a25aa106c171047a0a8c1064bdb80de20fa5ecc02916392f5e0d981ad04512f565a0886a97a70274114473393a20d0c3994bd18906074454b4a37946e27424c5c4d5099e262a5e7c4d511b92f361f6894297970b1c0fd4acd8036060208dc11b148307dc33943b58752036c1da4183835e060a4f9cb79148218ca224c08f01a9068622481a0886310c427d49ef93de27cc45c4ab582fe2b322eac013156901862ea80609793045c036801701a9230608180d0917f230407488be905b0f7c1fa882c95eb2bd41ad494987be0fd44a441658842054c0b24bc78686273e01a89ce978b0d1c47049b187da0ff44d84bc386e6185a5e0c04b01150d7e1f6835e86030c0451b8360977f0d1458e4bbd8c6a2d8a5ddc34715112ee6591805a976f0c9418b45d980ba0d1c2ec4bb5840e00525d9c0a904512ec615580c905612ebe2ad8b1089670d3c259434b869618ca5c4c303146e2e420b2c02902c926ae0ee89aa8bc3036c2f04aeb8a062e22062c0df01890b6e2cc82da8e8f0d3457542758e8e09d25d6c343160114160ed850486af0d1c1ab422f804623fa107c22f041d2e062028b80936b0d344da439383ba0e4a5d5c02915392a7e0238a9e96d700b45b54b2b869a2caa1e0c4070781145e0838a508823117420842cf82360b3c0364213847e084a153c517054d2ea61ad8ba7946e0c0a5d2c34907f228e259ec3fb16790f1e1d283c69417282c25f4ba3804e2e861a48b1c9437135450d4b9f886600c25cec4d506b52ce601a8b3897370d0c18640cd81d6095c08280cc973309342984a3196f228c45bf4b978c6a2e4a5cacb6f04512e4e1a48b289513))) (q (q (ReplayFast.packedGroup 6 0xe323acc1e1094d1d5e1a48b5a8b331f9c3f485990f4118e625b85b68c170bac53f45ed8ba218d459d45e38fde1fc42cc87a68bbf177c3ac85810ead177e2c685870ed10aee3b6875b0b321daa111c223043a070212ac2bb04aa03fc2f6860a8a0b008458343fd87fa0fd449f41c787be0e9431c400989020d240eb81ef0012000c0008afb038d1216240850488bb2a942f1842f0bbe007c019848503de0d4c22e8a9309610f261e481e90ad6130a532c03f0642015a1edc6190c3a199c31b83db14c91c761c083188b272adc38e85930e0d2ade2c685a30e152a6e0198a9b0bbe2ada024c04908a20c5a542c3ef1465026e04d80ba83ab120c0ea8a848a0b132c2824b4d87ea2d32592c02701be0ea45924b998aaa13ea5a0c40b081e2a4626e8a6a8b4f169c5884a53848e14ba3eac2cd17a51ece28382810405143e2878b988a23144452940ab81561f52318c48106a618c20b2c1cf02c917762c48c2f0f6511760118aa50bba177c30d85cb08ba0c0a4dfc045176d198e54889bf154914963318a5688bb11741ca41a989fa06a42c085f50cd6149257fc0c317392bee4df8ab692870fe447145c5857a025c2e24307860e0dd2354c6f50d5211ac3794715926e250c49a471383ae218a382c7150e0e1c4c38247158e2a1c6c2cd87168e2b167c38a494585820bd2487c8691073073c4a740db93de036c4244185805a061206dc83b01b620e2484c0a7010d217e1a48afa90ab029c4b14185835a061239dc9450e762154072890e8e77251406d80df10bd1c3648480df10991ac601383008b2f0344610445b88b61cec388445b8b2e1abc22d86b08b2f118c234870c835308e40c681a88b0b165c2c2871c92870f8c1ef893292831c1c38184690d5922d61f2894290a7234407480e1109d1fde42988e88feb23bc47483eb11c900360e9800c8b17162c38f471980922fe238ac5970e311c4e2ca8712830b05540c246dd916a1fd442046bf86a6120457f427b8d7e1b7413d87008e271c6c2cf870884a7243c42f894104a6074c35c445f8e2a1c4c358845f0d651c4e23587128e2b1ad438b84610e291fd645a883901c2212239ecbe710991cee38a845d0d69116639d84590fee1cf43fa4197803e28ca0c9c197032519863308b26962f00945194b0b80522e823f9cba100022b0a2f0c3f7076f039409440f9897219ca007c34901f21784032800f0bba270c31983b687870d2430c861d1386189431b864f167e0f0c1ac42df82e20b7a0c9c193003904a61b9812916391d063c4826b0f491cfe12385328e7b118439f473b8e761fcc39e845b0e811fce23484630fe51cee235845f08ca1cea003c349000d27ae327863d14c9002e0058b0a8ef3000450d4411966e10420fbc1f700d90b862348161162d0b7e11e81c885bb08c40c782de851308f4114421585c2085416e427984f209cc14582890dc109e613c86cb051a1de213cc27b04f21b5a3bac28b04f61dd233bc9eb0ced1ffe136828504fa1de23d6c58f0f5316243d487ff0f592b0e5a0863d158530b6561863d06bd2f3602287c5011523b6017831d007e015a36cc1d311d916262b585888467163461641af84661b620d0c1af034111f626f847c9293048c5e6442b87ee252216dc2b505b5055e215815695a302945684a45958a2912257c34f095d2a4e2e5861d15260c0a5a2cb450f812e5e25b83d0965f0fcc5974b03803e2c0c4e3438b8c4a0e2a50ac0370ae2130c25f81e9087e2852310c4cf0c412a562e88b9688330c7401f81b70866156454a8b6082af055c2268418986b17ac07f4afb86b62bec4e44c33803e2bd254dc0230b96187454d8394887313e421c4c31941607e24edc4b913b52bfe0eb8afe93c70e3c4f148f18a461f3245bc8b711e130466088842985f1ffc3d488018ffe20022c4c5890f521ffc61745898b1216442c187ae9003167440047ff8b4216343ff4c2f8b1216043d547ff8b321ffa616c5810b161e92615c5890b221d5a614c4c7098215c42754c27814e0212612c0f501a1308e08b83d494ff101453f45cd95d2008c01985cc97c3037c4e34039807201b25c5c46b0ce92c5e2cc8be08db304ac58b46bb829a09145c542758d7609d436c86cb04da1b3236cc27d04e61b625efcbdf0da1163e611858f0f4616443f7458f8b1e16943d84c238b42167c2c487a697bf09cc14486de817b089c05e4bdd97be1772482c1d71635230e461890501ca212a564c02d1592015a01dc02d030a08f45eb803b17b930861b680a50129189e3138b9a8187174449680050185307e26a802503b614141948af4983b011418b469586921a5260dc53108f52cf61aa808494f70d5404343b586e60ed2340c355011504b653d8b0082530c9c5924125825204b409286e682531a340948680800f001c3198ab0876f19141a483f701b60ea45bc862b09120eda2f3c6331679001e4e185e7000d30660e98b1a982f1bac13b86d882b301145a483170c1e112c0ac49f381b627ca1dcc0e7077115d62de85b90a5615d4114449583ba12525cec63517392ef65968bbc97ef045c0364659822e0f4a1abc3570cb22fda60ac117019d12462a28490942708e40d343b98a960ee2249c1d10906107c26a84928797284c1e54c1383a6073c4ab48ff8ba223fa608c373109128b61588bb101e122d645a80dd1459) (ReplayFast.packedGroup 6 0x1bc45084238846144a0f6c35503da252a1dcc373077107b60538890832322f42a6833b120e232c2a784c909ae133c0e8848312fe06440f68747133107b64ce857103da179a0c8c03703222b0c4bc454f8e6625722a6c50100de2262280c50101130d5403180888a3315c45c981ed0c651416604864916b1140645e85010a0a146445e8343101a2cd42fc834305f6054c0e8848317a22c845798b2d03d2094440388191792209228cc8bd102e141628288c68a2b004c5774513975a00a45d3450d8672210a284c06f114114064a788bd0a0a2052220c4410a01140e41e85051005140619c88d2895b0ce44ae444191b20d0c5ec88c6885701bc44841ff8c6a28ac0ff441386862a121d3c3ef162d0af6261806b07a909562b8840a848b302c06742378856251a10dc09116cd07ce1b982fe83e313543fc41ed8bee189454b86411655068e571863d16e50266241834305f60d6431a86330bf22b9c59689c30c4a072c1d3864f167e026412a419187b6274207fc04f03d90086010834305f618d431989c30c4a0914326864f17362c7c5b881f1095a07cc04c81a30c56280411b404f804200d41a182fb0c6a18cc31b89c30c4a172c326864f17362c7c0278191057a02640d1821b0c1217ac32b8441082618ac59683a901fd08de10d83a91869069e313819116e2217c11b81a6872b04643d341ed86862ca20f5c0e9150d04be2a88aae80cb00cc1a486330c6e270c2e5806700ca0e544e481ed03d6025c475412789b22972092c125025e04ac093868482b33074222815889ff257c05388a889fb23641b988d289db297c043419f88e6288a0cdc19b033e0072266c4cd01b22892266ca3b116112d631c85bc89570c745a4448f930606944a84463850209ba0eec2eb0b79038e07181dd00bd113e143862088770654260442791861f844254425844229da20ac05503810efe4728a35108109be283826f0b861532102c9f704090ef650785c8876314ec2858aa6873b074c4684397814e22ba0a6c14d13950e46053886286ef133c438432d804e285a181c1ef11490b86110822703810b7e01f831485b30a143ba42b78b220ada16bc02706050b2e12689e8834307d40d042018a160802026c01f00990b061a68a14857f088426642b78992200215ac0a701110abe15f823b051e0bc2153c29707550a960a5840e854707444a5429d8582301214cc71311ed0a4e45b8842850f25940f788a084df08b43d9426b828a0aba124cc1310c509164e186250955069e2e285f1034d05ee4e28a5682db05b40bd801c847f00fc303423989ae134c4c64235982e09ac14086e083f7052c0fd811107aa0f4c1658c21028203420fdc339002e02dc0178081138208d40a0813902920f4c5688c2106da0c5c024844b01a2113c272853f13da15ec0fd8309170614542de41fb83f6144c2de423582720f52118c37506dd0866075810701a108561078ac08427008c5c4420f81262d9a106c1010891080e5ef86c0831b09d4468413189b2238a073c18d0262038c0738848840316c452941fb8a1a109c29941c986360c4a0afc15f091e140c2348b870cd219943258643084a13b4575418f8292299a0c6c8bf1075058649a83ef126504c609888e70ed221d2098c8bf10b503265a8832c817f091416087d5045202841ec409d9452085204dc7d10f3608d404e8785013619a42f98161047e03243b280bf04d217bc3e481310fa60a1c13886f90f1e28f410684b509de1cd40ad84690c2a2b643b84131847e09a42f787c9046a0a9c0fd81c90df21cd40ad826f08d2142205fc0c90eca02743c281610fa21f0c09882a5154602fa098c0c90eca1f4404e878501361994321879b0f86168c3e985b709fa23bc14982a30f1e1be41d8854e819305843e8809d0f0a026c33589fd0f361f0c2d18235031a04c42db88ef01921be414a878f056a0b62098c18d054e04c20c6c28505061f4c15386f882c329343e1409b8f86063c3cd87c30b460e5c3db823f0426058439a8b870f9205bc0bf839101361ee409c823082c30e440b087b8813b1f443e1809d017f0e5c3db409d8fa21f0c3cd85a3013a0e443dc839d0d26063405f873502c3014412440bf8fa219d422b8501040208d405f8b8b08c61f243e787cb0a3210544ed877102c2184c2ff820302b610ea04ec7d10f361f0c0c685a30cd627f404e81318df203260988214813b19ac4fe87d1073a1a4c0c685a3046a05843a1821505b218343b8872302460acc3c7809d019201ac08e418d84fe0a0437c87d3072e1edc1c883bf0a2a06320fdc2a505bd06ae0b88b6c831f0e74349416388ca058c107418d86ee0dac3dc4161856e0b620aec46b02ba083a05fc7850fa2058410c80be82c309a405fc7d108d21e140b0820f0b421f3c0c787cb047213fc10186010be618543b884b9033a17f43088a1303560634025812301661a4c05f81fa84330b843e9816108d208e413f826b04fa1be43c7876505321dc430a85f50cd62e1c2bf85a30b421f0c3e783bd1409085e11d829d05dd06360c68771042e086417082d70fa609ac13e878f05321d92284c6150f1e0a643b8423187aa27920c7c231031e0584284820315a618023f7cac506311e9e565806c8edb05244e5476b897e0674261476981ce210235bc4db097d177e13b86b68577177c15d475b8c1e)) (q (ReplayFast.packedGroup 6 0x18dc0dc8b0917a9153e19e854f0a250ede1fb8029076d153e04c802912d225ac58e45138042092419e80750a26045c19c8a5f0a9b07a44ae886301ca00940e7805b161a175c1948bec8a27008419c833d12be257428988628a8f073c58b4021804209261a082488a33009c2f04513804a0d14586432d87563092124c08700f60922030c9a5135a01844d4424991ae0cf444982490a26141428c832c81fb245c4c180df01fa2c6228cc7fb174625ec013894f0692108454e8ba90c3a04c431b8493167625e21d3c71904510cb6289833912ba0cb40e7894a865b0e9c4a542498a2614143fd83390a9a0924196854684931fec124802706922e8c41c8ae50ba6174430e86350a3226444908b57166226bc4d98a9103d2003228cc027153a253a124c2490a31153628285130a8e15343fd832d914e0cb428488cc865b0cb40e78890865b224419688948a9b0d243fd854d174620e457285d10c6a153c59889b28a9f009c09883fe8a9b145c5d18839069228d41f289788a8f144c19c8249114214664ae8a9500ba017c01280e912ad144e19c886310c220d458588688a13073c5e14505813223521d3c349074d140e1f28756837b23b40de8221070d140604c886483db18d432281ec865b03a419640a3814608a2196c421065913661758408892713742ad860a888307845da442b95f2129a214c0e110a1108e2b785b288270444536440187c222021edc3ab09850f0e0728b2e877708d437489f90d9904560898115030a247c5eb8bb4877314ec2d48564875f16a458843439862130217dc6b30d5e119435a41f38ae210041ea409991ae001e00381f3009f0cdc46c400785f60d0c0038099003e013c1dc81d7090624b451983af0b9d026604c880e87732c0c00343b3839a2e3a1c5c961014e22aa04cc1f3066e0e2c027800711b2037c07480e5117a01d444981d707de0264209438b871607cc19b804f11b20ecc5c9438b8716013c0038343117a23fc1c843b3800e18d42e8839183ae017a0f9c8d303e6013c00381d715b907ce46981f3009f237c19e833911b2234c0278006856b0ce446f42a38b261b9a0d1c06306aa068a143c5610eb1094626e84be832307840c841f1883a0dcc39841ed87be0eca0efc0eb04b603420e8c0131685069e26c8a5a8133000c04c41a38246021a0c8c4dd169d03fe4e089f0809f009c5f940358aa216d2010c0751179001e003883e801f018c0424007867e236415180070676016401088bd001e0eec31a861b031614241dd86330c4a270c26a8457090e0d540318c090fae2cac0f4843f050e30a44af402180f6001e1a08007067623dc5fa8816800f0cec15a833b000e1354407854711a5001e19d8021000e01c412881a3068600dc02781e902b6203c46980350906132426b80ff11c629ac46d404f80ce2c4c4e184cf09ae18cc47188e11722013a076c3a507be2ddc5b1404f8a2e236a010c8d906760084076804f032201ec45e806f06862c0431a861b175622820c8c04f0686064403888bd160218d431b861b0b962eac55e8810832306441c8404f88560d0c44f8071117a2c04027880c8323121c0f981a681db008402c81ed001d008602c8021117a003c076833b03a2253c0c8895c83a30d0c58086350c3607445d5834112c507461a088ce81db0164010800f117a135419d80ed0a9e232a076c3f70686124c463404f939e2322010c2a300420eec31a8a2b03e201ec0e8402183be0a8c02788d90246231c076802116e503b6091806301d9013e0ef88d90952013a0d1c1a311c107c657e88c683a3207424181d103e10ed642a88ac800f001c19d88d2871701d444941ed80e2224a027c12306862ca402788c6800f23640f688bd06862c0400386350c8a0fdc1c5806f076a223a1c5c05903da003c45e83431602273c31a864514fa202a003c00711650d2e27e89aa83e7121c1aa80a7112507b646c8bf503bf01ec40741a79296207c57e896283232eac1e18bab07b625e20c5c41d03e503fe1a58b90806b008c01a834306b62c4c4d581a70c660e2c4f540ed81fe22ba044c0b3101d003e0c8818b107e236445e82a303da23740448b930676234c31989c30c9e03dc31a864507ee00dc00780ed07722342076c1b70852077c45980ed01a2033c12d8422886312f42da4423812610c42ea41ed867607b415182b5890e234c1aa82b487230d0444d42a38682237a128c89717ea201a0c5c18b11b222f44708bad0c66270c5718892831720fc0c5833b090e0d540e5c0a711a5062e0c583410395062e03788bd0316203a0f1c33d014d06460c8883e83970cec47b4191867e11040c881cb00c629ea0e5c441032221b422081911062140c1c88323117a14041fb82a3088206441a18355160218d42fc842310c219dc0f1815309062f443af81cb03d2102c1288bc888470d0c580863505f6213c1d48ae6872314041518441032222f41c88833084620da1c8c355088206441c84503917a11040c885028a0311040c88868854711044378191867606420f6c06f1125064646f88bd032214041a181ed118e2c2c28982a311a207642a684c909ae133c28288f303b2120c47c851911f515362a583f716f218d43228a2b15150a8e07682a302a62e4c31a86330bf2270c590864f04a22fc2289c8bd03da00dc0078910825b04b45ac41ed83da) (ReplayFast.packedGroup 6 0x16843d240618fea162403043bb8a22061c38286dd020623041578150873314442de85b3028a04ec1d5859702a505ce0228147029e04f45b28173030e0a2c1d584bd01a2308418c418791de1cf417d890c82e701145b285190b69037619c8085008a022c0b980dd144204cc0a38aa9030e2f8c47185190f5907de2ce859b0b2a1e8a0c3c04503ee03cc19c802103a2035460783ab09de12fc2968186846b1e043bf83990d15061e1458153061e1cbc48640dd82e60ce40108085011603740c3813b0d4619cc0e881e90162033c12386dd05f61c142914187810a022c091848702a2040c36e8a2f095a148447188d1046a0eec369859d0dad03760b984a700420214022808b0246121c0a7813d16ca07dc0c3816717c6163c12f8c2101ba0c6425e828a8b1f0ce446083ab051623bc39e83250dee20ac371418783a2163a0b9c021010a01140458a8302e603cc0a28133028e2aa42de865f17c6074406a4173811602145378a830672129c01085910b260b840b98187087628fc2de45938042021419c8a83011629bc2c885930276074406786dd04be0c942d186f70db609dc36745a3864a239447483e50ddd164e0428a830116054432f81030dba162a2c8c0850116053c09e83251692183c2c7c0cf0dba097c2c5c8d104e308d436586d704e21b32214c085027229021e7c085008a0f2e06f8aa8851b00fc14641a98d5a1c24383870b128206a4364428d896e0f3c18c4283851a0a0c3cc426d8b1609b421483cb0fed162e47288e907970d841a283ca8503268c140457b846615ea2c2c5850b161c6a2c4c3eb07ea25e22c3ca9f081108ce2f182330fda161c3d1439b8f3a1e8c1cd868c8af709f447742a3854623922b0c97b10da2f0c4b04035806a2abc2da43f987f20fbc4d9454f807e0d0c18780fe85030a043a087928503153c14082770f15153e3bb82710ef5153612e81a48a9305b425345478f7e1ed41cd8690830f087c0aa80e1030d148e00688ee8a3312f44df400d925220bc4d0888d00460032289c76b03f2130a030c87f00c2265a286c5bd0ade2aba0e3c1c710fe28744cb41c78a1a28744cf81c71335143644481c7110903f64bd886d12c203f4455442988522392284c26d11a1140611484cd864a0122070c2e101c20702247c2e50162301206ec8ef01ba123a168c2cd0af20f12166c2d1059a130a21dca6305da291c070c1990875037606e80e1110d037607480dd124512b62de870511de123e11a86d50d9a1b5c16d86ca87c3264c24789950a920f843b344298cba10a443d42ff8fc20bfc43d887d15422172200c87b080221f2247c1d310ed09e613c86c50bbe1ae2235c571080a16ea233c27511de0c94228c6f30dc6168437a44218b1e1fac3f3858d0f410386070885685f70bec210846b0e1d108638b84670e2109b636f86c104da1b9a151c8e911de0fac15143c9803612845f58ace878b12fc18783d8876f19fc352839b0d4d0ade39e82b6872b0a1438042738492027c16c877d04e61e32194c3290fc223ea194c88b10f2221c1098804856f1bdc35e82850dc50a2e2c485dd0f520adc2ca87b084fb0e54145878904fa1e9216ac32905aa220c3f0899885170a2c142877a872b1d2c3b382810ea90ca61f583df133a1f8444342d587ea242a130c6cf05161bda128cabf094d092616a87ff013d08de37d870707361a12113cbb3158a0c520f6c9b1046d078e07380f50e09073e2ed8066837f238c291897a837307b45c841a58756031c130417b89ba2a0c53a4165822215e41eb4153864a0c52094c11b08a212e41ca40df897226fa010c341004103661a18227070e1c6202ec0451566022a010c8d7067a231c010805d104620fc06c834500ba00941f2890f1465036641f805d0a0a036401980df15b617ec2e389c30d2a07a44bc8a910261037e256897b134e07a406f40d981b2069441f805d02ca12b206cc0210a0a20fc02e80d912f2017428289430ae20944223897a81b3036409488a681b326bc06c89a680bb008402e808481bf1a5454d817a80bb01741ef83450a8e20fa02ec83f0a0a008402e80df104e19b4284881e81bf0fbc282883f0042037c094c0d91799037e282883f00ba03640108673134e022c09e8133020606fc247892501be1ab202ec83f0a0a008409483ef104a2f340f481cf004a01742eb85c1152e0ca4519412987de069441f84570a0a00840df808b025203660f4802501b104a60228bcd15522acc5b286ad01be245206cc153039e295c51980d90bad049e1be83c481b30ca42f440298692270c31683c90f8d008646b824900de0084124886100ea0cf419c892b129e14644a54021849201bc0dc81e30052008409387fb004a0edc210891701b20fec094833d12f50ede09187e1067a1332093c0290042078c0dc83390ff6258401283b7067a0ce44ae8b090ba218d409388e30a9a2a421dbc33912be244457b8b3a8053078c3fd81b9076e143419e88690052048c1fb85011756187c4e98a7d109d140639d8128876f092403a885883c706e41248099076e144c28081e3117a00a44b484cd0ac1144e04c833912b10ede03a82488373092403a833d0042144c0dc811714be07a441f83b7121e2b942eb85c1123906e6289802900420cf42a781b90ff621b42f0897a8ac30fdc09441b980522a74311861d14c2)))) (q (q (q (ReplayFast.packedGroup 6 0x67c0438121076208042d784c314220542090c5510042069401f8315035a155c2bf815702ce13ec1c18a4704ea04820cfc1b3022613ec1c18198824b01842bf808f0042055c1118a6901621b74252833901c208f4121827504960c94090c6cf0de61af437881630de9023e030849b00c204840e2812100420184047802d067200fc02b8375024a281c4ff821f043a14ec26184bf03f20c3c03a840f07190496010833900c204a436e81ab002904860108061011e04a42ab819f0a22281c504821f043a049403a846b024207e40a883b909850496010808f067200fc016805700c204a436e819f0a220bec503821d044228242ab81570aa213ec4f38375010e12942ea825306de043c0928381023e0eda0cfc021021a0182094c4a50baa0942086c4a5002902c62ab8551034a2f1a047c0610042022c042811314d2230436e8339094a00542888a0905f6023c4ff853b098607a4291884b073a1b0c61586c6811f0bec23584fd038d01860108061007e023c26e80b101ea03cc5108133028e04340d9805516ea12e425b849f07aa067c29a8128833f00b40b4803b003a032c1694129934615ea086c021021a144406f410d81e61374010849f0baa03541d583d501f3268c11988e28163023c26e8061007e0084016804b02b603e4288810d0dba074402b812905e6053c09d823b05e202c416284c7033e06a20e8c03f005a05a402a831518420072094c6dd06720dd4468812909fa0e5437241ab839a04a61ba84fd0ac21bf437f84690d55043607c808f09ba043415782f2821b03e4288808f09ba018408681ab00aa2dd425b81290576074414188d083a3074446882850e36163438f41d18dda1bac2c086e882530adc477410d81f2144404784dd00c200fc010802d00ae043409481d102a2039c27684bb04d90746146823304da268c08380e682531374010840f027a033c24f85d4821b23bc486873d08b612dc187810d12820f444d1410d881e102409e83d881f3023c26e8061007e008407c81290dba04340a7813b03a201542d689fb062a30840b383d504f21fd437741d18042037c047419f93460c3c1eb410d82521b7403080f90042023c26e803f021a06cc02a81ad16ea0c5425c84b7184207440a8858717ae0b4c13284ef033e238c0b388d104c20aea0e8c13d145e089c138811111de1fd4606412980c203e4010808f021a06cc02a81ad025205c60828226825300b424f882d031103e60108061011e137417980e7010e03e408681b300aa2dd425c84b7025213b42068a2f04e2239447783fd181903e60438021021a06cc02a81ad123e03e45ba410d8042037e24f8014811f018401f8021005a0ce425380df021a01d410480f3144204cc0a38343011e14440b8805703a207dc4d183d3061e11641fc83f1134907461ba890d17ca1162047c0f3011e00fc0e8805517ae0c541ccca6d0c1d0d662cf85a50f5d0d0e54680d507560694261825d03f1082608680df0042129c0e68061007e00b419c82090a2215240b8805706861b7417d85608687144404982e5055f04ec15780d085cb2dbc172815101a210241d583c485cb0dd409e81070e910826030810d00ea0084253803f04ee0d6401084a700c200b401f810d00ea09dc06386dd01be073419c805703a22a341a1830f0b16053c09d83d31346082213bc02d16de085c0e88bd7059a15340684217819e034c5468a1107b5043606f84a700c2008407380f5010e0434288817105f6243420781e2821b044c1798021021a05ee063858a82270b3452040df8042018408980f501e6051409981470b7a16e42888573075615bc607820d01bd044e01084a700c200fc089817b05ca053c09d82ed14a2085c2888549170a1d6a10bc13b00ea00fc10b827706b3059c02a8c21062909de01f802d00ae0744546854e842f2dbc067843b03a105ee0898021094e0734030802d007e0ce40738087084a2a0c1778bd7042e091c02b810d05f6043c063817b0ae2082445a890084131c2436886df04ee0d62089c021094e018419c811300ea29fc104851102e216d42de83ab027a034436e82fb01f90826030811314fe008425381cd0672082436e80c704e2239447483e506b1031e1d580c704bd0d6647288e9068a0d6431a85d100be0efc439420994fe2dbc10485b90ae60eac5eb81d101a508265b7813d01a2033c30781a503a21c6412e81b30451044e253803f004200b40738087022614440b885bd021e015a089ca830afe0084253815b090e043412f827111ca044c087817b0ae222d438486e70da21b7c29c8462822700fc5648b491842059a087c40b168215c403583c4821b04341d584c3097e01ac06781d1011e2ce2086c0d101a6044c06fcbd703a1018619c808b010a018426e804501be043c1e5810c821f08ec09d80b10ce50436288808b010a01840b984dd02a203dc087810d02061b74517849f11c609b42be820909de2ab2136c5851819082647184c9008a15ac25b831908b60df4136858912e5037e045808500c201141e5808b010a01840b982090276037c339420982a2040c36e8a2f0b1505ce0228b6502db12e460e80dd86720c92030c021010a01140458157094e0ce40e680dd0a2205b40b8817307320eec0798a211552023c065809315aa082427d854117d612f422c890d00c207de2cc81f70fda) (ReplayFast.packedGroup 6 0x24c30280df028e16f2049c5b5012502564a4871480a30d040458021001a078400984a7086a0ce4134805105c60b9c175852f012a181413540958ed608a404a813f029a161a04ac325158a0c541ba89a313d208d439687c30ebe1efc3de87c10b060572028c00d0042078415880eb055601443a281470b710146006802106820ce4028409385160292028c1e10562051c0f082b101ae129c20d805080c31e543e08781168a09ba028c9a313b207dc052400d8682003201ac1ed120500360068499006a008400684350e7e00840068061086a00d4501829d031e014403a813b01261b740a78145012a128c250809f04f21c144774095804200340308035053a063c0288435140601d409d82ed012a06b420a80aa812b00fc016805709462dac009854e812700b425180ab00aa04d2028c035053a063c010800d086a280c030803f005a10dc20d815701ea0bcc21282ef010e128c0d982470302015c183805104be0f24205811f0ce6024c2d58be5097d024e07a80e704f216cc25e845f084e263a028c021010e02c410a810f084500d6030800d00a2031c24c802102ee00fc016851b00ae0c1c21a82110442144401a80f3028e2ad42508093041e032c5f58748806b00840bb803f005a146c02b8307086a084410e822102fa144421b8ab5006a048436e809509ee159413180dc8243008421b809305c900d60108437043a08840ab80350dba025427b82630942037646884fd04f500d6049820f0ade00d2063c00d093200340288511026204a2028c00d09320184010800d086a049406e89bb0d360144029814b027201240a484a3002612844e080cf14da031c09041498b7615cc4e040dd80c2049403a803f004200b400680dd01e604cc0a384a3026a01540bc8315073202aa09ac01306850376010803f094604d40d9805502f22dd418a80ab06da03746108b6704ba034209ac021005a004c25082170dba05ea092c0610042003421a80e701ea021c089812501561a6c02886a9120204c420783f90ddd04c625080de824b003409289d90253103c25081e311c5049600684a100c200341838055010e044c01080f501ce00b421a815709460604087865f0a1209cc1e488b511c902ae01f802d00ae0c540b580ab17ad048614088d081bf16f412a85b480c3003424c80df02420182056c383015904860a2808a814b0ca4481409f8756144a030c12101be035c010800d086e106c0458085028e011455481f501e6128404f8511156a0184065820f17d62344052890303ee0f843f08400814b0b540fb8328813f0034042802101be03cc2508113008a022c554814702660484468827d013e0eac32f83d51345027e13e81f501aa0834124809f00262b5416c824b014a1eac1ac88e28027004c566410d8446090c07040df8242008400684370116021402280df024a043455a412580420034090808b010a037c36e80c7024a12840a78021086a10dc13c812911de294c3824129829e29bc2d1412580420034090808b010a037c063818c81bf10d408188c109422dbc06783ab01be004c00d81290a22280c09241298302092c1218125851616d4471412189460032086cc2102a5037e0d2853f04ba1dac11440dd859a070a052ca3f00c316f42d9813507561124523405d8092089a006c02100ba0034052805100c2127458a801480c30174030800d014a00fc0298315054a2dd425b802100a2037409c80b701be084427983d5136d037602e8061001a029402989dd054a2dd425b89bb01ce0bcc13688e2814b022c042813902da19ca006c06100ba26ec01080a5001a014402981290dba273406e81490249037602e800d00a2008405289bb02521b740308053139a0bcc092400d814a018402e89bb011602142148149027229a433981e903ea277c46089dd0dba0bec06e833911a2114400640a580c201744dd8339014a00fc028805300920c54152810d027202dc03a89c113ba29b4397860f0ad203f2086c05313760bcc07389dd0249029619c806100ba26ec0458085029604e433981f513be277419281870e5e071c382406180ba008426e80a500c2155c51e812100a20432090c0610042022c04281390ce607d44ef810c80c31374090803f00a62dd40248315014201840474121811602140a58139008a19cc2dc85bd097a0b2c18c40b189ba00840ab80b0814b063c0a48a83010d023e2dc85bd0ae629c2030c0a109ba052c35d8c0708622d0202ec0610936023c07980f502660184010805d005a01d405284a50366281c0c4801b0685029601080f3014a281c252821d0baa10aa02ec08f01ea04cc07980610042021402e811303ea29a409082e105121294215801317d1048601084a50baa0352052c10d0041023e030849b011e01840108121141a067c0d98055014a021c098848f05e104c601081b3140e06ac4688131108d071e301884a826304c446e41ab804206cc5038a0d094a09dc4f3827508a223ba052c03f00aa0c545ba80210366281c0d68075022606645d982f301ce29a41c280a50b0e268c588816704060a8a0cfc061011e0484506808b010a088c3518a69033e1b74252833901c208f4233419f844629a4460413182621e0c13f8796824b114437986f10dea11944864121811e018401081570aae1544092803f036601540d68a0716ea0c5405886dd1842)) (q (ReplayFast.packedGroup 6 0x48c19c848700c21814047c375073613f43ef87dd05b61e42030c03f004200b40c28053134610242ea804b02b6032c263809f061e06a409980fe80af103405d838c80a700fc02489c100ad004e010843500a2003424c84a100a6004c0308b41081e15c43b5808f0a66037c14e80bf01560f1408c8a10811f014c02880130042003424c84a100c2103c2b881e10442087410382e901be093405583c5021e0292030c43503c2055c24989d900b6053c0308177028e0ac2030c03f005a051c0a5813d05620ab402b83c5156a27b416883cd01220e9a02dc1b3040e0b9c05b824e802701440298021001a016c009806080d70e14048823080c312641a08021010e0af42bb8b6707021c6408c83d280270084006805100a6016c2508499068210d419c81e102ae08740d98b7d040e004c030808700d60af42bb826706ea0f22035c1170489018615882ab06ea28b407883d516a627b202dc4930826016c4ec857716ce0e0438c83d31382028c0858bd704520b9c1274053801a014c03084d9081501860108435011e0144299849900a60a7401684a10672018417a85b3018e15bc0354061804210d4047800d0a66126402984a106720bac4d182eb00c1023e0298339001a091c17482e713461034250849900c3238c1ba84fd0fb61f7a029c02100a200b42508499086a0ce4029853300c210242da80c70ade15cc035c375003605545b38ac704510186010843500a614cc24c84a10b7a268c0fb88e280a71284010800d03c2081c1588053028e102a029c02100a2003425081e1040e0ac406b82ab036608ac10e821f044212641a0841b067209a4029857f0b72023c29f826701d62ec404980870ce60dd425e806109fa0bfc4ad4061916a01ac04b40538042014400681e10942081c15581b3093209a40ad84870c0a268c4ec824f00a6018204bc7a10e4e1cdc35087e30572025c09582dc8127106c21388f480d701ac04984610e721c8439486870a0e04ac04e40938d3e1f643c387e50e4a08140d7406b8e5611843cf406180c2026c29b87c080a3008400680b10322024c035810d00a101ae010800d01620644049811d00a3103c0108157001a0784058834100a2024c035811f02e6021208fc4a70abe2e62035c1e107021c640e0806a823b008400680b10322024c2078021001a081c08e8a55028e024a08ec0b1004200340f08207137a0ce40288157094e157c2aa84fb0702054a058c021086e024c02884990942047414e811f0162048208fc00d01260b9c174840e823b126401084a1086e024c028811d0162047c090cac502a5047e166857907b102c60108437079a0e0405884c316ce0b1c5f5411d8682022c00684a10042078410382b10556126421a8437012601440ab849301d6050c09b89d9064a093c1ba811d07b20c544f6801706dd04761e68c21097e0c440bc410d84861102073c0f1055902965d8811c81270d04045834100a2024c052808481630e1428040ad93f20dec00a40a595e212ec5e64093804200340498051067207840ab84a70abe155427d83810e320f4c0b2810b0452081c4de815281270d04049808a8147081c0b7817f0145024e010800d00a2016c2bc857716ce0e0438c83d3021608a4173800d0042014402d85790aee2d9c1c0871907a6042c1148207164e12840f08c0280b712643b583d509862bc4508403587ce00d2028c021001a078402885550942126c2ad805b0542278400a876b0486070202dc00d00a2156c24d834100b62c44089808480b70144006855b0812016a035c5d50ca20dbc182831480b70d04045800d00a2126c2ad805b13ea268c21088e280b701442508021001a078410389bd09361dac22089df0ab628340ab8341097e130c19c8269010a01ac0a880d713461084052805b08ea054a02dc7810f7e1d7c0b187bc80a30ce4010800d03c2014426e84990126081c02d80ad096e0b144f080e70fde13dc1708386815b0144010800d0126016c14784dd040e082c24c834103c2055c05885410baa194427d808b05c61db4042813b0ce602b456a405b80a21374049800d0042081c24c83390682078402d84b70c0a0ab40738175044607043f78193184203ac04540e78ca22eda02dc05109ba102402d40e1819a2e5202dc3410116008400681e100a2137404989f9040e02c406584990baa132419c8341079e0214073809f00b60382073c103019d038638186ad0dce1b04383815f0e1103761648a4081970f9c119409380a2126419c8021001a078400a8093048613340e040938682024c04540b184460b840e08199032a131a049c00d004207841588051093226f419c83410796021202dc9031052024c31a85d100b6271c011887881270d6c1a2890a80b7174402d884c80a30ce4010800d03c2129c028820702de05fc049828f053e0a74562801d0162031c17a8153184204ec06840b18ed6150410d82288127008400681e1094e01440bf816f040e106c19c8341012602c4063c56f0ae62d9c562801d01220db41d340b1801a00840f083410672129c20d8051040e024c30289f9055a035c204841b014a268c0fb40938ed6130c0458093048216d2049c9f90516024c06b870d055a240c163822916de0a4c45c881b0426249a04fc70d11750146010800d03c2129c20d833906820144086822301c20ac4155824b01ae) (ReplayFast.packedGroup 6 0x73430b88d28157307c4a640a9806a027c46c831d01521fec29483a516c618cc470867b166d02a618e8093015602a45e780c3868a2d8c31a80c3116502ae4c584830cf62ef2054c0eb007e0c7418a860f019a2dbc016403591a600d446c403191b6032c018833711a5027e00388d48063234401880d9068a025404f8859025a21a204fc34511a2075c04f80d1032e208a04fc8d1000e03444b4893501c6174431a835f16be13540694031813e0374054886910c6037c1ef83a511a2001c43280850cda00c405540df87be0e94468800710ca10643fd80ab90c2079c1bb887103b202aa054c09f01be075c46880d10152208a06fc0dd013e075c22b88d1000e03444ae896901a6106403a84cf129e229c012850281bb027c41f834511a2075c068895d12f61354619882311a203444bd84d5000e25a40eb831d03c9027e43381d711a225c41d283dd013d036e26585d8815b0d1426a80ac8197236c06d80cb107d036e46d8c27014e229443381d715ca173c06d865312e61fec482897681b718944da896681b323444b8886712660e940eb83e3013d035e3fd886c81a3075c06840d392f61fec4bf40d1874a0f7c04f40cb83ae2d5a063c67d082100b60168bd700a502fe5a585cf072502ee55583c0816306dc53240ad8ef230b2055c679082102a62f68a56814b00145de40a3800e2112049c31d007e00bc04940a186d60b7a04fc0e9013d024e18a8a4f0c1e066c050836b01262d82050c9b70379027e5b481ea813b101c2ae81dc812713cc21c409188160fa43de4031863610cc018809301222d2204dc03f064611cc18b4099869224f204bc9e516c1024e18d844713c60722048c43300620dac1c38221044a042457087a6811f290c5bf406b88320562030ca5916fd016e0a7828a80af01142b6834507d618cc02b84af0c5a07a421f867316660c6202bc04509a60fac1a7856d0c7618cc257842f0c5a10fc25983190656049a02ac00712b1014600688e080772e844bf4035804e2efa010c59d11c5006e199800c802b121c33b400d81322354010800d002a111c35b853b09b6282c216815700360afc2b8818308f62a042858b470e3a13ea00dc4db088e282c35b842d134e055c58883af0b4e16ac32a850d036a060c1c187ee802b003426d8021085a111c35b8a0b06821fec0ab8015057e15c42bb818308f62a045a3831907020e7c0d08084802b003426d8021085a2d5422386b714160d043fd8157002a15bc0428447008a068418c860f02ce11ec295852704520e0c27d4015888e282c2be84f709de03642238a0b008a068418c874f0c1e08840b38c1a80270f944af400d867a008400680510026064400d8015081e00d408682f5058a0b0c1ea4035804206442078157006a15e4047803b09f60e041e8403b83c2082c2af82ab05920f5201ac0210322103c01a81b303c2061419c815704520e1415f803b0abe155403584fa80772e5c2534035804207840c284410baa0d0401f8087023604641148a9f070a19c200ac021001a004c01d8341021a064400d8035081a01440258945002a018416184ec802b04340c881e102b600542ea89f914120a3c14f8341094e034c51380db035100ee00680130036014402d803b00aa2dd402b849b02260d0404340578042078425384b9004207841a0808709da045406e80e680770084006805b00260874112803b0322006c028833901220dd402b4091804200b410e8225007e18fc01f830f06822b5c043405b801a004c00d805100b6018601081e1007e2f5c0d9815700aa2dd418a805d0706047c25c834109d9016e010800d03c201440098185007e1104114805b014219c202dc02100a20ce4009800d03c20dd40c28441045200ec0c8801b081a0e340098021001a078400a803b0322006c01a840d00a200b40ab80a90706047c5ae8555068213b425d80cb0a82243414a825b01b6250201dc021001a078400981910159006e0108051001a078400981910672055c00d8375015a016c01d80610af2044404784fb07020f62047c55504b22faa030c1e1030a00fc4e0822902160e1454f831500aa175200dc01b00c200840288013001a078419c818503660b8c0c889a308121a744e0841506ea151a00dc021001a004c0c88409003500ee105855f0a3d006e010800d00a2004c030801b0322268c047401b83c203ac00d81690076095c08280d0803703ac01681e103120aa400d8257019e04045eb408f8042004c006819111c60184010805103a20144010800d03c2004c01f8061012206cc091826902ae01545ba83150126157c2aa84fb07062914159808e8127129c25b823281230084030800d002606441bd408f8f761e043ca822d077a1d7a030c02100a201d400681e100f6004c0c28191067200542ea89f90812268c1ba806105c60a3c14f89c101a608dc04f837501fa13f454c40618042004c00681e10baa1104028818500c203ac07040618042014419c8013001a0dd40c881e1002a27e410585d500ea01ec0ab8061011e155424d84fb14160dbc187872f01f9023e0108339002600340c889a30812078400a89f90246121c0488605055a05040474091881227e407c406180420144009800d00ea07840c281f900c2126c5d784c280c30144010800d03c2004c03a818503f227040c889a3081200544fc844100f6))) (q (q (ReplayFast.packedGroup 6 0x11418c860f019d015600688de80a70fdc0b0403b86762cf201ac3550992135c002402d86aa132411c80048053198c46340258692026a005c34507be0f1a004c8d7001200b404f400980aa0024012806911ae00240058025006a13240068053066e141403a80290076237c02e88a7122625ec1a48afe80bb030c46d403b863a00fc18a860f005e01ac01d4053804a00d4004800b001a014c46b800712da02ac4b74053949e113425b831d007e0c54175802f012610141c083d50aa6104c02e84b50496014a01dc0cd00a500d603a8505005a00ec01a402d804a0ce43fd802c806b0094004803500d30ce427240358012002c012850500f62344264800d149e12dc46b803500520214034883e810b0c7401f83150c1e012403588ed016e05042b4406991a201a4453897d122602fc4bc40698db22344429805f0bae174432d863516c607544c2402d804a0c74017800909ca139c01688ed016a293c2368069061208fc5c089e480d706cc18e803f062a183c024802f02e205e418480a105ee0e1c1128c0e806b293c01f831d062a01243fd807b005e024c0f384050a2e0e141ea80f31702291c0298289006a09d429e84b480770cdc012402d88e2293a014c31d007e0c541c28b810059009603a88d300f6009419e803a804b20fc01d88d700d600a4004809f0ff6139c1e083b3004900ee41f88d70012132401d86b1114d00ee01388d700760022035c83f010a01ac0068009004e2344264809c810b219c03588a511a2003460c897680d7235c41f80090992009c03588ad0db20ffa035c0270992075c1ff8892805300a402ac07b107d00a646988d70052224c004833d004e00ee2648349069500a6035802911ae002400584c9012200ec0eb83b48077009c26483490176132401d402992e622ac1a48029067a0152014c97300121324014898880d701ac4688027001213240428099001a02760e983ff15ea026e1a388ae81331b64048c02707fe194c1da408580d623440138009099222ac0e983fe80d725cc45288d1001213240e98b1b15ca25dc2eb800d0cb627544ba403b804e0d2404c8bfd13550096203832101de0f04175855d047e2dd41b5874d056211bc222851d13da16da00ac00711f9002e275800d09d1002600a8339002a0cf403d883f11ae00540048075001a002c469800900ea235c35888a709fa2e92005c4d30015005646f807b00760cdc004857f11ae250c26b803b002a009400380850a8a06fc4b4831d00d61ef2042c8d7001215fc4a184d7007600540128091063a02140e284d711e22372042c31d007e1fa40a580848123001c26b886512da07fc0d3408591da00d42bf840900b60f3418a406b8f9a052c01a88ec804b0c8c0db8433173e11fc540850f1591005603d803b066e002446b857f00d6250c012886900ea20d41a4886109ae0d7431a8a2b002a151426b8357092e21c420f80d6804b235c004857f1286231c03a84d703b600943ab88a70a8a00940ed8b0f14922c8a035c8d70146235c04e88d7001215fc4a184d703b600943ab800700ea228a01ac02f006900ee03d88df11a620fc05388d71126002426b8029804e075c1ff400980f60022009c2eb11a1002647180090672235c004800d002601d4014803b107e0cf4005834700aa134431a861b09fa26e4469405592c22a244bd400b80162592014c007114621944ac8349004e0cf4014403b880a0152004c8df11ae004c41f88e3013e00fc004803b063a0c541c28a4f170201a43fe802f11c22374242806b118d002603a8893010a00244704085813e01d43fd889311a6026446e406b803a2f5c0fd851480d3112c0d889c111d90196083898080ab0c8411f8b75070a0e04222844b148e04bc2ba403b880a0c7401d80490826270201dc7fb0ae200fc202831d11da0c540248699070a291a01ac09b08ed004e03d80050672004c41f4029800e3002009c005067a235c002800d006a261c4af8bbb12f1002e013803b115d001646f80130676234c46d801300ca001446b88bd0a0a029c19f88a7001602b4069897b099e0c84048400b87da0212002c0650026236c01480a712b60d1449783a500de207c594863315da0014005402991b6019402a83ad08160e9403483df00d602a445080a512ca03ec1ef83a5172600a431940a98fe60c3426784d5072e0e2c3fd848b101101ae054892e80d324cc4ad88a50b9a208407d835106e60be41d2806912ee1fec4b9841d0906032202ac06b014e01544ad406b874a01ac45e800712b21fcc451406b9266259c1bf88a480d3229431885e5060601a2032c0130676236c009806b11a6235c065880f11ae029c1a28751068a008c50d86350c36274419f8065114d032e46980a985f20c341b98b91037218d42448b2c813b001c4a6406b80f6004e009806b01150216453882301f6110a035c8db11ae004c0428087013e0cdc18e802f00d60c745e7840b01220f9449a83a5013a24e43fd893b014b133c063409d89aa1ef2042c1cb010d00c607283ed068a28c45dc80ed091a0292009c83f0062236c46b8345013a02140538337103e004c065409d8062235c46d8345013a02a4411409d87be0d1404e880e8197007c14c8a3281530f9404ec01f03ae28ca018c8db11ae00c4471883f01520cdc175855d013a0f0404f837101de0de411f82410562) (ReplayFast.packedGroup 6 0xa4314802f11b5009e007883f00960014018803312a616fc0138988806700c401182f9007a2544198894f06e62ba45e183dd074a1864323848d17f500c646f83310052188c4eb8ae905ae25ec4bc841b09be0c7c337844706a211f40eb8035008e11e429281b509e6060c0f484c50a6100a60118bc0804f0c7c013803509e610f2013c31f0092111c26f847d037611e2007c00f101d0086013800112de25f4471834d006e0dcc54783f10c322c9431286611231003e0008081000b0014025800e800b0014000c001117900763b1875300421d82000c01f0036000200ac57906ce0d9416683d48003005419f88d90052000400e883e805300a42e6880e80532364003801500fa005419d881f016600e2012c4e10581005641f800191be001c01680150662000453c8abb12f500060008a1911b1000600087fb11a900060008024803f0004470401580b2018c041400180760054000833d11b1005600a801f0062001a00fc01f05fa0eb41ba837303de12a403181fd0052021c1f9877306d21dba000c001000e0054018c07d101d007e4698007003e01f419c8001907e000446f401f901e005600a8031003d00560198353002900ee01488bc806700cc469403987e602e427e83750007000c34b40338676007e02580630052020a001c3690d1d00061a981ef0d7e075c0018001003d00ae34183690d0900a6014802d00562ba430c89c3154900a646c802b0246002c014815b0066001c01c845709c610b40268287073a295a01cc02b0246002c016845d11b900ae015880e8067237c0168123120a002a018c059001500b64698009865e001a002c009000900a60168028805f2ae446a402d805e020445e4029801600a4407402b8102002200ec07d000d00560f78033039e08ba009c07f000d002e45e800700fe20fa002c0051025001e46b8005800e007400a803107f6002c01c83470009002e0058bdb0026224a012ca7912fd001651c800509f9004e0038341002500761aa8050802b0cf40034013834600c2003c8df000e00e4016835500b22422003c03106aa00740098007014e0fec00a8053013e224c005823f06fa00ac01280b1015e013c558402580160d5405387fb004a00ec463401588ae002c00a80d3114e00fc19084cf062e10fc0f78bfe80a7002c009835500120074484800780a6001c005800500de218a003c00b07de00140038959007e1fec190831712ca10fc5af863b085e113a029c00512b9004e1aa8039014e007402980550026237202ac01d11b1014e1aa800b001224d4029889d1272062c1a484d5143d004e1fb84d50025013e31b862f06e60e8201dca371601007619f801c80730014469401d805a0014431835512110016002835500aa013c005809f000a1fec0188bcf003a075c047403186aa002c017c009117900760058bdb00160d54004801c800b0cdc04f802d000a0ad2016c00b06aa002200ec33b010d001619d8a7b090e002c18e835500de307421f801d005a019401d809506ba001402d802f130e25fc018893a805f002c1aa809506ba18d42e88b0f090e00142bf840d0c7610bc515848100ae125425880c7126e25e44a888d103d20ea45bf84910ce624540e6841b02290076005806f00720c9c1a3887112fe24ec0eb800b00de21c41fd80e5063a307401f802f00be0f0c03085d706e2262c2e08b9f003900e603388d9099e1204005831d183a10fc037803f00a62d7c31a863b0ba210bc25881e900722fdc07b806913de0e42034c85913e6213a033c00b00de21c44bf893b03ae002c037887107f612ac1be831d183a00fc0178a3116fe13244c585d70ba61704317801d063a00bc0db8433173e02c423f8371074500764aa841717a200740f4808d00722fdc07b80c5123500ee005831d183a12ac01f835509ca24c423680970ab100d62238313071e0e1a009c1f106c100361678a4a8017203c006833f06aa002c613833d001b004c005802306aa00340538035126a2c14453403586aa029c0118ba11125003646c800b00460d54006803a80272364009800b006a008c17e80671639004e0058035004601a45c68355014e0bf41938349076a03041f783010c8e132426b85430a96238c0098a7e80d30d54053802300d100d601a8355001a002c011807100d3009458e406786aa0d241a284fe80cb0d1c1a28986806b23641aa8035001a002c011803b978a2c7201ac00b06aa309a005c8d3066e002c46c401f97ba019a005c80f013e234c01d833b0d0201c4005866d06aa003401a88dd003e29bc471401f803e2d3201ac00b06aa003401a801f8c6a174441f801f125a237a01acbef172200d44c2405b90e2015c435400b86760d54045805b06362d241be8c1d087e011419c88e1068e002c3e281e900d22ca2005c8e1001607a403280698c7610bc31088de801719cc07b80650c6618b400588da80cb00b45f74053875a0d54029405b8676016c340405d816622f202dc07100d60d5415a848709ca01141d681031566017446e807511a208640ef80691796087c05e819d00ca238c56f8535184611642b1805a80eb20fc470801f01b50176081804515660d5424384e513160eb4002857f07ea151403a856701d6017422984f109e901d62bf84090fd101ae46e88e109a218d42e888b317c220fa034c22314e50196202806480bb)) (q (ReplayFast.packedGroup 4 0x2cc0038025065e0dd4608800f0005002e1f983e91105001619880068003002441f802300b2007c46c800101e2001440780e507e6007c02580b3017200aa000c00100160d946118363022e00440228673001a3072008c3650022000400f832f06620dd419a8333022e19645688c1501aa03d414b802706c613f43ae4011800201dc00f80b901120cc419783750029002e000801f000e01dc19880110026002c19780b906ea022400ac4fd06c61a3a009c00100260d8c60e4013800212f41b28c228017000400f801b001601640098ad1182a001c19880f5004e045c06a829700ee0d8c05c880f00ba1a22009c001000e0d9432c40118002045c0368017182a001c0398041008600640088bc90ce60cc4009801b003e0d941b38363002a130c260865900421e9c153838905220a6c27c845516f619dc00e4027918a075c42c4025800201dc4074023803e22f2010c117065a308a00fc00100f2001a009c11703e5003e02580b8801301cc000400580ee0006449801f003600140098000800b002446980050002009c201800f107e00bc011896f066200940104023805e0cc401480010806008c311862915d226e44b4834d0cce171c185402f91be00f419888c70052188c4eb8ae905ae25ec20d866f08fa011c00a8182804f003c41f802711be) (ReplayFast.packedGroup 1 0x380050002008c016800900160014001400b804629e400288d88007048c0058007004a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16919 : (runProg 6 (evenMask 217) (s16919,get4 s16919 0) p16919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h85 h88 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R (R (R (R Z6185 u10 10) u24 24) u74 74) u88 88)
  have u89 := (R (R (R (R Z6186 u10 10) u24 24) u74 74) u88 88)
  have u59 := (R (R (R (R Z6187 u10 10) u24 24) u74 74) u88 88)
  have u123 := (R (R (R (R Z6188 u10 10) u24 24) u74 74) u88 88)
  have u21 := (R (R (R (R (R Z7215 u10 10) u24 24) u74 74) u85 85) u88 88)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s16919 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5872,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1307,Z2469,Z3568⟩,⟨⟨(R u72 Z397 72),Z7015,(R u72 Z397 72),(R u72 Z397 72)⟩,Z1513,(R u37 Z2703 37),Z4910⟩,⟨⟨Z751,(R (R Z7268 u10 10) u74 74),Z751,Z751⟩,(R (R Z1734 u36 36) u38 38),(R u57 Z2950 57),Z5163⟩,⟨⟨Z930,(R (R Z7677 u24 24) u88 88),Z930,Z930⟩,Z2207,Z3265,(R Z5610 u36 36)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6821 u24 24) u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z1381 91),Z2557,Z3639⟩,⟨⟨(R u91 Z548 91),(R (R Z7108 u24 24) u88 88),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1539,(R u102 Z2796 102),Z5038⟩,⟨⟨Z776,Z7384,Z776,Z776⟩,Z1854,Z3052,Z5201⟩,⟨⟨Z985,Z7765,Z985,Z985⟩,(R u44 (R Z2245 u36 36) 44),Z3282,Z5734⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6906 u10 10) u74 74),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1424 91),(R Z2616 u59 59),Z3727⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z7196 u10 10) u74 74),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R u91 Z1584 91),(R (R Z2855 u103 103) u117 117),Z5095⟩,⟨⟨(R u72 Z814 72),Z7440,(R u72 Z814 72),(R u72 Z814 72)⟩,(R u102 (R u101 Z1941 101) 102),(R (R Z3155 u109 109) u117 117),Z5408⟩,⟨(R Z1040 u88 88),(R Z2378 u109 109),Z3326,(R Z5772 u36 36)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z6947 u24 24) u88 88),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R (R Z1495 u85 85) u89 89),Z2654,Z3830⟩,⟨⟨Z681,(R (R (R (R Z7236 u10 10) u24 24) u74 74) u88 88),Z681,Z681⟩,(R Z1632 u24 24),Z2893,Z5136⟩,⟨⟨Z898,(R (R Z7648 u24 24) u88 88),Z898,Z898⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3204,(R Z5469 u36 36)⟩,⟨Z1139,Z2438,Z3386,Z5820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6736 u24 24) u88 88),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1348,(R Z2482 u108 108),Z3579⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z7027,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,Z1517,Z2755,(R Z4956 u36 36)⟩,⟨⟨Z755,(R (R Z7282 u10 10) u74 74),Z755,Z755⟩,(R Z1762 u97 97),(R u57 Z2955 57),Z5176⟩,⟨⟨Z934,(R (R Z7682 u24 24) u88 88),Z934,Z934⟩,(R (R Z2220 u108 108) u123 123),Z3269,Z5636⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6869,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2571,Z3651⟩,⟨⟨(R u91 Z557 91),(R (R Z7113 u24 24) u88 88),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1547,Z2806,(R Z5078 u36 36)⟩,⟨⟨Z781,Z7394,Z781,Z781⟩,(R u37 Z1880 37),Z3093,Z5345⟩,⟨⟨Z1013,Z7808,Z1013,Z1013⟩,(R u37 Z2285 37),Z3293,Z5747⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6911 u10 10) u74 74),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1428 91),Z2627,Z3749⟩,⟨⟨Z647,(R (R Z7205 u10 10) u74 74),Z647,Z647⟩,(R u91 Z1591 91),Z2859,Z5108⟩,⟨⟨(R u72 Z820 72),Z7482,(R u72 Z820 72),(R u72 Z820 72)⟩,(R u37 Z1962 37),Z3174,Z5432⟩,⟨(R u21 (R Z1066 u5 5) 21),Z2406,Z3352,(R Z5778 u36 36)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z6976 u24 24) u88 88),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1500,Z2662,Z3862⟩,⟨⟨Z691,(R (R Z7243 u10 10) u74 74),Z691,Z691⟩,Z1645,(R Z2910 u88 88),Z5145⟩,⟨⟨Z911,(R (R Z7654 u24 24) u88 88),Z911,Z911⟩,(R u72 Z2055 72),Z3210,Z5506⟩,⟨Z1148,(R u44 Z2442 44),Z3446,Z5848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6754 u10 10) u74 74),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1356 u74 74) u89 89),(R u57 Z2490 57),Z3615⟩,⟨⟨(R u65 Z447 65),(R (R Z7039 u10 10) u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1529,(R Z2774 u38 38),(R Z5014 u36 36)⟩,⟨⟨Z760,(R (R Z7333 u24 24) u88 88),Z760,Z760⟩,Z1811,(R u121 Z2976 121),Z5180⟩,⟨⟨(R u27 Z954 27),Z7719,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u44 Z2229 44),Z3273,Z5673⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6884 u10 10) u74 74),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z1399 27),Z2582,Z3670⟩,⟨⟨Z582,(R (R Z7173 u10 10) u74 74),Z582,Z582⟩,Z1552,Z2829,Z5083⟩,⟨⟨Z793,(R (R Z7425 u24 24) u88 88),Z793,Z793⟩,(R u102 (R u101 Z1933 101) 102),(R (R Z3101 u108 108) u123 123),(R Z5378 u36 36)⟩,⟨⟨Z1025,Z7836,Z1025,Z1025⟩,Z2345,Z3303,Z5751⟩⟩,⟨⟨⟨(R u72 Z184 72),Z6924,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1447,Z2639,Z3763⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R (R Z7227 u10 10) u24 24) u74 74) u88 88),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u91 Z1598 91),Z2865,Z5120⟩,⟨⟨Z826,(R (R Z7507 u24 24) u88 88),Z826,Z826⟩,(R u37 Z1973 37),Z3186,Z5452⟩,⟨(R u21 Z1102 21),(R (R Z2429 u103 103) u109 109),Z3373,(R Z5787 u36 36)⟩⟩,⟨⟨⟨(R u72 Z381 72),(R (R Z6980 u24 24) u88 88),(R u72 Z381 72),(R u72 Z381 72)⟩,Z1504,Z2680,Z3874⟩,⟨⟨(R Z719 u74 74),(R (R Z7251 u10 10) u74 74),(R Z719 u74 74),(R Z719 u74 74)⟩,(R Z1654 u88 88),(R u121 Z2932 121),(R Z5151 u36 36)⟩,⟨⟨Z920,(R (R Z7661 u24 24) u88 88),Z920,Z920⟩,Z2117,Z3245,(R Z5550 u36 36)⟩,⟨Z1167,(R u44 Z2447 44),Z3508,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6767 u24 24) u88 88),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1371 27),(R (R Z2537 u97 97) u117 117),Z3632⟩,⟨⟨(R u27 Z531 27),(R (R Z7047 u10 10) u74 74),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1535,(R u102 Z2791 102),Z5026⟩,⟨⟨Z768,(R (R Z7340 u24 24) u88 88),Z768,Z768⟩,(R (R Z1817 u97 97) u103 103),(R u121 Z2980 121),Z5188⟩,⟨⟨(R u91 Z971 91),Z7754,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2236 44),Z3277,(R Z5715 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6901 u10 10) u74 74),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z1403 27),Z2589,Z3692⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z7182 u10 10) u74 74),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R u27 Z1559 27),Z2839,Z5090⟩,⟨⟨(R u72 Z808 72),(R (R Z7430 u24 24) u88 88),(R u72 Z808 72),(R u72 Z808 72)⟩,(R u102 (R u101 Z1937 101) 102),(R u57 Z3112 57),Z5401⟩,⟨Z1035,(R Z2355 u38 38),Z3314,(R Z5767 u36 36)⟩⟩,⟨⟨⟨Z247,(R (R Z6934 u24 24) u88 88),Z247,Z247⟩,Z1477,Z2648,Z3811⟩,⟨⟨Z673,(R (R (R (R Z7232 u10 10) u24 24) u74 74) u88 88),Z673,Z673⟩,(R Z1628 u24 24),Z2876,Z5127⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z7643 u24 24) u88 88),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3197,Z5462⟩,⟨Z1113,(R (R Z2434 u103 103) u109 109),Z3380,Z5797⟩⟩,⟨⟨⟨(R u72 Z388 72),Z7000,(R u72 Z388 72),(R u72 Z388 72)⟩,Z1508,Z2694,Z4355⟩,⟨⟨Z726,(R (R Z7255 u10 10) u74 74),Z726,Z726⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2942 121),(R Z5156 u36 36)⟩,⟨⟨Z925,(R (R Z7673 u24 24) u88 88),Z925,Z925⟩,(R (R Z2167 u74 74) u108 108),Z3257,Z5596⟩,⟨(R (R Z1195 u85 85) u88 88),(R u44 Z2452 44),Z3519,Z5863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6719 u24 24) u88 88),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1329 u25 25),Z2470,Z3570⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z7022,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,Z1514,(R u37 (R u21 Z2710 21) 37),(R Z4911 u36 36)⟩,⟨⟨Z752,(R (R Z7271 u10 10) u74 74),Z752,Z752⟩,(R (R Z1735 u36 36) u38 38),(R u57 Z2951 57),Z5172⟩,⟨⟨Z931,(R (R Z7678 u24 24) u88 88),Z931,Z931⟩,Z2211,Z3266,(R Z5613 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6823 u24 24) u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1387 91),Z2560,Z3641⟩,⟨⟨(R u91 Z550 91),(R (R Z7109 u24 24) u88 88),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1543,(R u102 Z2798 102),Z5039⟩,⟨⟨Z777,Z7387,Z777,Z777⟩,Z1860,(R u44 Z3069 44),(R Z5276 u36 36)⟩,⟨⟨Z1003,Z7803,Z1003,Z1003⟩,(R u44 Z2246 44),Z3283,Z5735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6907 u10 10) u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1425 91),Z2621,Z3729⟩,⟨⟨Z628,(R (R Z7198 u10 10) u74 74),Z628,Z628⟩,(R u91 Z1585 91),(R (R Z2856 u103 103) u117 117),Z5098⟩,⟨⟨Z816,Z7474,Z816,Z816⟩,(R u37 Z1959 37),Z3158,Z5409⟩,⟨(R Z1041 u88 88),Z2389,Z3339,(R Z5773 u36 36)⟩⟩,⟨⟨⟨Z300,(R (R Z6972 u24 24) u88 88),Z300,Z300⟩,(R Z1496 u89 89),Z2656,Z3854⟩,⟨⟨Z685,(R (R (R (R Z7237 u10 10) u24 24) u74 74) u88 88),Z685,Z685⟩,Z1635,Z2897,(R Z5138 u36 36)⟩,⟨⟨Z901,(R (R Z7649 u24 24) u88 88),Z901,Z901⟩,(R u102 (R u72 Z2050 72) 102),Z3205,(R Z5471 u36 36)⟩,⟨(R (R Z1144 u85 85) u88 88),Z2439,Z3388,Z5843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6748 u10 10) u74 74),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1351,(R Z2483 u108 108),Z3595⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z7030,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,Z1518,Z2758,(R Z4981 u36 36)⟩,⟨⟨Z757,(R (R Z7286 u10 10) u74 74),Z757,Z757⟩,(R Z1787 u36 36),(R u121 Z2973 121),Z5177⟩,⟨⟨Z935,(R (R Z7683 u24 24) u88 88),Z935,Z935⟩,(R u44 Z2224 44),Z3270,Z5656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6873,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1394,Z2574,Z3661⟩,⟨⟨(R u91 Z558 91),(R (R Z7114 u24 24) u88 88),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1548,Z2813,Z5079⟩,⟨⟨Z783,(R (R Z7399 u24 24) u88 88),Z783,Z783⟩,(R u37 Z1885 37),Z3096,Z5366⟩,⟨⟨(R Z1015 u24 24),Z7811,(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u37 Z2291 37),Z3294,Z5748⟩⟩,⟨⟨⟨Z141,(R (R Z6913 u10 10) u74 74),Z141,Z141⟩,(R u91 Z1429 91),Z2630,Z3750⟩,⟨⟨Z650,(R (R Z7209 u10 10) u74 74),Z650,Z650⟩,(R u91 Z1592 91),Z2860,Z5115⟩,⟨⟨(R u72 Z821 72),(R (R Z7502 u24 24) u88 88),(R u72 Z821 72),(R u72 Z821 72)⟩,(R u37 Z1969 37),Z3178,Z5436⟩,⟨(R u21 (R Z1067 u5 5) 21),Z2407,Z3353,(R Z5782 u36 36)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R Z6977 u24 24) u88 88),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1501,Z2665,Z3864⟩,⟨⟨Z700,(R (R Z7244 u10 10) u74 74),Z700,Z700⟩,Z1648,(R Z2911 u88 88),Z5146⟩,⟨⟨Z913,(R (R Z7655 u24 24) u88 88),Z913,Z913⟩,(R u121 Z2093 121),Z3211,Z5507⟩,⟨(R u21 Z1160 21),Z2443,Z3463,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6756 u10 10) u74 74),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1357 u74 74) u89 89),(R u57 Z2499 57),Z3616⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z7041 u10 10) u24 24) u74 74) u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1531,(R Z2776 u38 38),(R Z5020 u36 36)⟩,⟨⟨Z761,(R (R Z7337 u24 24) u88 88),Z761,Z761⟩,(R (R Z1812 u97 97) u103 103),(R u121 Z2977 121),Z5183⟩,⟨⟨(R u91 Z964 91),Z7742,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u44 Z2230 44),Z3274,Z5691⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6887,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u27 Z1400 27),Z2583,Z3689⟩,⟨⟨(R u44 Z583 44),(R (R (R (R Z7176 u10 10) u24 24) u74 74) u88 88),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1553,Z2830,Z5084⟩,⟨⟨(R u72 Z805 72),(R (R Z7426 u24 24) u88 88),(R u72 Z805 72),(R u72 Z805 72)⟩,(R u102 (R u101 Z1934 101) 102),(R (R Z3102 u108 108) u123 123),(R Z5379 u36 36)⟩,⟨⟨Z1029,Z7839,Z1029,Z1029⟩,(R Z2350 u38 38),Z3311,Z5752⟩⟩,⟨⟨⟨(R u72 Z185 72),Z6927,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u21 Z1455 21),(R Z2642 u123 123),Z3780⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R (R Z7228 u10 10) u24 24) u74 74) u88 88),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1603,Z2867,Z5123⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7509 u24 24) u88 88),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 Z1974 37),Z3188,(R Z5454 u36 36)⟩,⟨(R u21 Z1103 21),(R (R Z2430 u103 103) u109 109),Z3375,(R Z5788 u36 36)⟩⟩,⟨⟨⟨(R u72 Z383 72),Z6982,(R u72 Z383 72),(R u72 Z383 72)⟩,Z1505,Z2682,Z3875⟩,⟨⟨(R Z722 u74 74),(R (R Z7252 u10 10) u74 74),(R Z722 u74 74),(R Z722 u74 74)⟩,(R Z1656 u88 88),(R u121 Z2933 121),(R Z5153 u36 36)⟩,⟨⟨Z921,(R (R Z7663 u24 24) u88 88),Z921,Z921⟩,(R u44 Z2128 44),Z3246,Z5552⟩,⟨Z1168,(R u44 Z2448 44),Z3512,Z5853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6778,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2541,Z3633⟩,⟨⟨(R u91 Z541 91),(R (R Z7050 u10 10) u74 74),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1536,(R u102 Z2793 102),Z5029⟩,⟨⟨Z770,(R (R Z7341 u24 24) u88 88),Z770,Z770⟩,Z1847,(R u121 Z2981 121),Z5190⟩,⟨⟨(R u91 Z977 91),Z7755,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2239 44),Z3278,(R Z5716 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6902 u10 10) u74 74),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1421 91),Z2591,Z3694⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z7187 u10 10) u74 74),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R u27 Z1565 27),Z2841,Z5091⟩,⟨⟨(R u72 Z811 72),(R (R Z7432 u24 24) u88 88),(R u72 Z811 72),(R u72 Z811 72)⟩,(R u102 (R u101 Z1938 101) 102),(R u121 Z3132 121),Z5403⟩,⟨(R Z1036 u88 88),(R u102 Z2366 102),Z3315,(R Z5768 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6935,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1483,Z2649,Z3816⟩,⟨⟨Z675,(R (R (R (R Z7233 u10 10) u24 24) u74 74) u88 88),Z675,Z675⟩,Z1629,Z2886,(R Z5128 u36 36)⟩,⟨⟨Z883,(R (R Z7644 u24 24) u88 88),Z883,Z883⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3199,Z5463⟩,⟨Z1114,Z2435,Z3382,Z5798⟩⟩,⟨⟨⟨(R u72 Z390 72),Z7010,(R u72 Z390 72),(R u72 Z390 72)⟩,Z1509,Z2695,(R Z4575 u36 36)⟩,⟨⟨Z733,(R (R Z7256 u10 10) u74 74),Z733,Z733⟩,(R u37 (R u1 Z1672 1) 37),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z5158⟩,⟨⟨Z926,(R (R Z7674 u24 24) u88 88),Z926,Z926⟩,(R (R Z2169 u74 74) u108 108),(R Z3259 u123 123),Z5601⟩,⟨(R (R Z1196 u85 85) u88 88),(R u44 Z2453 44),Z3524,Z5869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6730,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1330 u10 10) u25 25),Z2471,Z3572⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z7023,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,Z1515,(R u37 (R u21 Z2716 21) 37),Z4914⟩,⟨⟨Z753,(R (R Z7279 u10 10) u74 74),Z753,Z753⟩,(R u102 Z1749 102),(R u57 Z2952 57),Z5174⟩,⟨⟨Z932,(R (R Z7679 u24 24) u88 88),Z932,Z932⟩,Z2214,Z3267,(R Z5616 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6824 u24 24) u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1388 91),Z2563,Z3642⟩,⟨⟨(R u91 Z554 91),(R (R Z7110 u24 24) u88 88),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1544,(R u102 Z2799 102),Z5064⟩,⟨⟨Z778,Z7388,Z778,Z778⟩,(R Z1870 u108 108),(R Z3074 u59 59),Z5293⟩,⟨⟨Z1005,Z7804,Z1005,Z1005⟩,(R u37 Z2278 37),Z3284,Z5736⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6908 u10 10) u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1426 91),Z2623,Z3743⟩,⟨⟨(R Z640 u5 5),(R (R Z7199 u10 10) u74 74),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u91 Z1586 91),(R Z2857 u103 103),Z5100⟩,⟨⟨(R u72 Z817 72),Z7475,(R u72 Z817 72),(R u72 Z817 72)⟩,(R u37 Z1960 37),Z3172,Z5412⟩,⟨(R u21 (R Z1063 u5 5) 21),Z2403,Z3341,(R Z5775 u36 36)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6973 u24 24) u88 88),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R (R Z1498 u85 85) u89 89),Z2658,Z3859⟩,⟨⟨Z686,(R (R Z7240 u10 10) u74 74),Z686,Z686⟩,Z1642,(R Z2908 u88 88),Z5139⟩,⟨⟨Z906,(R (R Z7650 u24 24) u88 88),Z906,Z906⟩,(R u102 (R u72 Z2052 72) 102),Z3207,(R Z5472 u36 36)⟩,⟨(R (R Z1145 u85 85) u88 88),(R u44 Z2440 44),Z3390,Z5845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6750 u10 10) u74 74),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1354 u74 74) u89 89),Z2485,Z3613⟩,⟨⟨Z406,Z7033,Z406,Z406⟩,Z1520,Z2762,Z5005⟩,⟨⟨Z758,(R (R Z7289 u10 10) u74 74),Z758,Z758⟩,(R Z1788 u36 36),(R u121 Z2974 121),Z5178⟩,⟨⟨(R u27 Z941 27),(R (R Z7685 u24 24) u88 88),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u44 Z2226 44),Z3271,Z5661⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6877,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z1395 27),Z2580,Z3663⟩,⟨⟨Z560,(R (R Z7115 u24 24) u88 88),Z560,Z560⟩,Z1550,Z2819,Z5081⟩,⟨⟨Z784,(R (R Z7423 u24 24) u88 88),Z784,Z784⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z3099 u108 108) u123 123),(R Z5375 u36 36)⟩,⟨⟨Z1018,Z7814,Z1018,Z1018⟩,Z2329,Z3299,Z5749⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z6916 u10 10) u74 74),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u91 Z1430 91),Z2632,Z3756⟩,⟨⟨(R Z665 u69 69),(R (R Z7211 u10 10) u74 74),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u91 Z1596 91),Z2861,Z5116⟩,⟨⟨Z822,(R (R Z7503 u24 24) u88 88),Z822,Z822⟩,(R u37 Z1971 37),Z3180,Z5441⟩,⟨Z1095,Z2414,Z3359,(R Z5783 u36 36)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6978 u24 24) u88 88),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1502,Z2674,Z3866⟩,⟨⟨Z705,(R (R Z7245 u10 10) u74 74),Z705,Z705⟩,Z1651,(R u57 Z2923 57),Z5147⟩,⟨⟨Z914,(R (R Z7656 u24 24) u88 88),Z914,Z914⟩,(R u121 Z2106 121),Z3219,Z5508⟩,⟨(R u21 Z1162 21),Z2444,Z3465,Z5850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6758 u10 10) u74 74),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z1363 27),(R u121 Z2516 121),Z3619⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z7042 u10 10) u74 74),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z1532,(R Z2777 u38 38),Z5021⟩,⟨⟨Z764,(R (R Z7338 u24 24) u88 88),Z764,Z764⟩,(R (R Z1813 u97 97) u103 103),(R u121 Z2978 121),Z5184⟩,⟨⟨(R u91 Z967 91),Z7743,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2233 44),Z3275,(R Z5710 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6889 u24 24) u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 Z1401 27),Z2585,Z3690⟩,⟨⟨Z596,(R (R Z7177 u10 10) u74 74),Z596,Z596⟩,(R u27 Z1554 27),Z2831,Z5085⟩,⟨⟨Z806,(R (R Z7428 u24 24) u88 88),Z806,Z806⟩,(R u102 (R u101 Z1935 101) 102),(R (R Z3103 u108 108) u123 123),(R Z5381 u36 36)⟩,⟨Z1030,(R Z2351 u38 38),Z3312,(R Z5754 u36 36)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z6928,(R u72 Z186 72),(R u72 Z186 72)⟩,(R Z1470 u25 25),(R Z2644 u123 123),Z3784⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R (R Z7229 u10 10) u24 24) u74 74) u88 88),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1606,Z2871,Z5124⟩,⟨⟨(R u65 Z859 65),(R (R Z7510 u24 24) u88 88),(R u65 Z859 65),(R u65 Z859 65)⟩,Z2011,Z3193,Z5457⟩,⟨(R u21 Z1104 21),(R (R Z2432 u103 103) u109 109),Z3376,Z5789⟩⟩,⟨⟨⟨(R u72 Z384 72),Z6986,(R u72 Z384 72),(R u72 Z384 72)⟩,Z1506,Z2683,Z3879⟩,⟨⟨(R Z723 u74 74),(R (R Z7253 u10 10) u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,(R Z1657 u88 88),(R u121 Z2939 121),(R Z5154 u36 36)⟩,⟨⟨Z923,(R (R Z7664 u24 24) u88 88),Z923,Z923⟩,(R (R Z2165 u74 74) u108 108),Z3247,Z5587⟩,⟨Z1193,Z2449,Z3515,Z5854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6794 u24 24) u88 88),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u91 Z1379 91),Z2553,Z3635⟩,⟨⟨(R u91 Z544 91),(R (R Z7070 u24 24) u88 88),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1537,Z2794,Z5033⟩,⟨⟨Z771,Z7371,Z771,Z771⟩,Z1848,(R u121 Z2982 121),Z5191⟩,⟨⟨(R u91 Z980 91),Z7758,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2242 44),Z3279,Z5718⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6903 u10 10) u74 74),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1422 91),Z2592,Z3696⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R (R Z7190 u10 10) u24 24) u74 74) u88 88),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R u27 Z1570 27),Z2850,(R Z5092 u36 36)⟩,⟨⟨(R u72 Z812 72),(R (R Z7433 u24 24) u88 88),(R u72 Z812 72),(R u72 Z812 72)⟩,(R u102 (R u101 Z1939 101) 102),(R u121 Z3138 121),Z5404⟩,⟨(R Z1037 u88 88),Z2371,Z3316,(R Z5770 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z6938,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,Z1489,Z2651,Z3823⟩,⟨⟨Z679,(R (R (R (R Z7234 u10 10) u24 24) u74 74) u88 88),Z679,Z679⟩,(R Z1630 u24 24),Z2887,Z5129⟩,⟨⟨Z894,(R (R Z7646 u24 24) u88 88),Z894,Z894⟩,(R (R Z2035 u8 8) u38 38),Z3200,(R Z5464 u36 36)⟩,⟨Z1115,(R u44 Z2436 44),Z3384,Z5799⟩⟩,⟨⟨⟨(R u72 Z392 72),Z7011,(R u72 Z392 72),(R u72 Z392 72)⟩,Z1511,Z2696,Z4659⟩,⟨⟨Z739,(R (R Z7259 u10 10) u74 74),Z739,Z739⟩,Z1712,(R u57 Z2947 57),Z5159⟩,⟨⟨Z927,(R (R Z7675 u24 24) u88 88),Z927,Z927⟩,Z2170,(R Z3260 u123 123),Z5606⟩,⟨(R (R Z1197 u85 85) u88 88),Z2455,Z3564,Z5870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6731 u10 10) u74 74),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1344,Z2477,Z3575⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z7026,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,Z1516,Z2753,Z4945⟩,⟨⟨Z754,(R (R Z7280 u10 10) u74 74),Z754,Z754⟩,Z1752,(R u57 Z2953 57),Z5175⟩,⟨⟨Z933,(R (R Z7680 u24 24) u88 88),Z933,Z933⟩,(R (R Z2219 u108 108) u123 123),Z3268,Z5633⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6825 u24 24) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z1390 91),Z2570,Z3645⟩,⟨⟨(R u91 Z555 91),(R (R Z7112 u24 24) u88 88),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1545,(R Z2801 u117 117),Z5070⟩,⟨⟨Z780,Z7391,Z780,Z780⟩,(R u37 Z1879 37),Z3089,Z5294⟩,⟨⟨(R Z1011 u24 24),Z7807,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u37 Z2284 37),Z3291,Z5737⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6909 u10 10) u74 74),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1427 91),Z2626,Z3746⟩,⟨⟨(R Z643 u5 5),(R (R (R (R Z7203 u10 10) u24 24) u74 74) u88 88),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1590 91),(R (R Z2858 u103 103) u117 117),Z5101⟩,⟨⟨(R u72 Z818 72),Z7478,(R u72 Z818 72),(R u72 Z818 72)⟩,(R u37 Z1961 37),Z3173,Z5431⟩,⟨(R u21 (R Z1065 u5 5) 21),Z2404,Z3351,(R Z5776 u36 36)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z6974 u24 24) u88 88),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R (R Z1499 u85 85) u89 89),Z2660,Z3861⟩,⟨⟨Z687,(R (R Z7242 u10 10) u74 74),Z687,Z687⟩,Z1644,(R Z2909 u88 88),Z5141⟩,⟨⟨Z910,(R (R Z7652 u24 24) u88 88),Z910,Z910⟩,(R u102 (R u72 Z2053 72) 102),Z3208,Z5492⟩,⟨(R Z1147 u88 88),(R u44 Z2441 44),Z3441,Z5847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z6752 u10 10) u24 24) u74 74) u88 88),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1355 u89 89),(R Z2487 u108 108),Z3614⟩,⟨⟨(R u65 Z443 65),(R (R Z7037 u10 10) u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1527,Z2771,(R Z5012 u36 36)⟩,⟨⟨Z759,Z7303,Z759,Z759⟩,Z1799,(R u121 Z2975 121),Z5179⟩,⟨⟨(R u27 Z945 27),Z7693,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 Z2227 44),Z3272,(R Z5671 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6880,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1398 27),Z2581,Z3665⟩,⟨⟨Z565,(R (R Z7116 u24 24) u88 88),Z565,Z565⟩,Z1551,Z2827,Z5082⟩,⟨⟨Z787,(R (R Z7424 u24 24) u88 88),Z787,Z787⟩,(R u102 (R u101 Z1932 101) 102),(R Z3100 u123 123),(R Z5376 u36 36)⟩,⟨⟨Z1019,Z7833,Z1019,Z1019⟩,Z2333,Z3302,Z5750⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6920 u24 24) u88 88),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1446,Z2636,Z3757⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z7212 u10 10) u74 74),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u91 Z1597 91),Z2862,(R Z5117 u36 36)⟩,⟨⟨(R u72 Z823 72),(R (R Z7506 u24 24) u88 88),(R u72 Z823 72),(R u72 Z823 72)⟩,(R u37 Z1972 37),Z3181,Z5443⟩,⟨(R u21 Z1101 21),Z2427,Z3372,(R Z5785 u36 36)⟩⟩,⟨⟨⟨(R u72 Z380 72),(R (R Z6979 u24 24) u88 88),(R u72 Z380 72),(R u72 Z380 72)⟩,Z1503,Z2678,Z3868⟩,⟨⟨Z713,(R (R Z7247 u10 10) u74 74),Z713,Z713⟩,(R Z1653 u88 88),(R u121 Z2931 121),(R Z5150 u36 36)⟩,⟨⟨Z918,(R (R Z7657 u24 24) u88 88),Z918,Z918⟩,(R (R Z2112 u97 97) u109 109),Z3239,(R Z5542 u36 36)⟩,⟨(R u21 Z1164 21),(R u44 Z2446 44),Z3495,Z5851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6761 u10 10) u74 74),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1364 27),(R u121 Z2529 121),Z3620⟩,⟨⟨(R u27 Z518 27),(R (R Z7043 u10 10) u74 74),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1534,(R Z2779 u38 38),Z5022⟩,⟨⟨Z765,(R (R Z7339 u24 24) u88 88),Z765,Z765⟩,(R (R Z1814 u97 97) u103 103),(R u121 Z2979 121),Z5187⟩,⟨⟨(R u91 Z970 91),Z7744,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u44 Z2235 44),Z3276,(R Z5713 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6891,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u27 Z1402 27),Z2586,Z3691⟩,⟨⟨Z608,(R (R Z7178 u10 10) u74 74),Z608,Z608⟩,(R u27 Z1558 27),Z2837,Z5089⟩,⟨⟨Z807,(R (R Z7429 u24 24) u88 88),Z807,Z807⟩,(R u102 (R u101 Z1936 101) 102),(R u57 Z3106 57),Z5399⟩,⟨Z1031,(R Z2353 u38 38),Z3313,(R Z5760 u36 36)⟩⟩,⟨⟨⟨Z191,Z6931,Z191,Z191⟩,Z1476,Z2647,Z3792⟩,⟨⟨Z671,(R (R (R (R Z7230 u10 10) u24 24) u74 74) u88 88),Z671,Z671⟩,(R Z1627 u24 24),Z2873,Z5125⟩,⟨⟨(R u65 Z866 65),Z7512,(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R Z2032 u36 36) u38 38),Z3195,Z5461⟩,⟨(R u21 Z1105 21),(R Z2433 u103 103),Z3378,Z5793⟩⟩,⟨⟨⟨(R u72 Z386 72),Z6993,(R u72 Z386 72),(R u72 Z386 72)⟩,Z1507,Z2688,Z3881⟩,⟨⟨Z724,(R (R Z7254 u10 10) u74 74),Z724,Z724⟩,(R Z1658 u88 88),(R u121 Z2940 121),(R Z5155 u36 36)⟩,⟨⟨Z924,(R (R Z7665 u24 24) u88 88),Z924,Z924⟩,(R (R Z2166 u74 74) u108 108),Z3251,Z5591⟩,⟨Z1194,Z2450,Z3517,Z5857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6819 u24 24) u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z1380 91),Z2554,Z3637⟩,⟨⟨(R u91 Z546 91),(R (R Z7083 u24 24) u88 88),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1538,(R u102 Z2795 102),Z5037⟩,⟨⟨Z773,Z7383,Z773,Z773⟩,Z1850,Z2998,Z5192⟩,⟨⟨(R u91 Z982 91),Z7759,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u44 (R Z2244 u36 36) 44),Z3281,Z5733⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z6905 u10 10) u24 24) u74 74) u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1423 91),Z2594,Z3726⟩,⟨⟨(R Z616 u108 108),(R (R Z7191 u10 10) u74 74),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u91 Z1580 91),(R (R Z2853 u103 103) u117 117),Z5093⟩,⟨⟨Z813,Z7438,Z813,Z813⟩,(R u102 (R u101 Z1940 101) 102),(R u121 Z3144 121),Z5405⟩,⟨(R Z1038 u88 88),Z2374,Z3322,(R Z5771 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z6942,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R (R Z1494 u85 85) u89 89),Z2652,Z3824⟩,⟨⟨Z680,(R (R (R (R Z7235 u10 10) u24 24) u74 74) u88 88),Z680,Z680⟩,(R Z1631 u24 24),Z2891,Z5131⟩,⟨⟨Z896,(R (R Z7647 u24 24) u88 88),Z896,Z896⟩,(R (R Z2036 u8 8) u36 36),Z3202,(R Z5466 u36 36)⟩,⟨Z1138,Z2437,Z3385,Z5800⟩⟩,⟨⟨⟨(R u72 Z394 72),Z7012,(R u72 Z394 72),(R u72 Z394 72)⟩,Z1512,Z2699,Z4904⟩,⟨⟨Z747,(R (R Z7266 u10 10) u74 74),Z747,Z747⟩,(R (R Z1733 u36 36) u38 38),(R u57 Z2948 57),Z5162⟩,⟨⟨Z929,(R (R Z7676 u24 24) u88 88),Z929,Z929⟩,(R u44 Z2175 44),Z3264,(R Z5608 u36 36)⟩,⟨(R (R Z1198 u85 85) u88 88),Z2464,Z3566,Z5871⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16919 ok16919)
