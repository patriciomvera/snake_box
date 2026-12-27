import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s39879 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372081034554964132026) (lf 9445777882225291624468) (lf 155653)) (node (lf 11208532131) (lf 1008913529116033048) (lf 11208532131) (lf 11208532131)) (node (lf 12953575583) (lf 8264898035527627112476) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161129118) (lf 8486529204579442917448) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 927837190347636870) (lf 141304359002337) (lf 9445777891021384646692) (lf 927837190347636870)) (node (lf 8560118009301034123428) (lf 1035935127954047016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 9298167905236374257692) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 1112511164086730778) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14429642887) (lf 3227941) (lf 127558247841886) (lf 14429642887)) (node (lf 62126769446959) (lf 900825487919087680) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 1144006672785473576) (lf 1744981) (lf 1744981)) (node (lf 68727060930637) (lf 9932275724) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 120957017759898) (lf 3211615) (lf 120957017759898) (lf 120957017759898)) (node (lf 4362543145) (lf 1135032459752079460) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 8412616116499787612212) (lf 14967070931) (lf 14967070931)) (node (lf 2023651) (lf 8559955861018387841038) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1204363) (lf 1153060609606975708) (lf 122056126218266) (lf 1204363)) (node (lf 125905424130211) (lf 837755301926486044) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744801) (lf 9150359765465805717532) (lf 141300197744801) (lf 141300197744801)) (node (lf 12987084341976316444704) (lf 9298276022413756923988) (lf 12987084341976316444704) (lf 12987084341976316444704))) (node (node (lf 5570207763) (lf 3195139) (lf 130853695766576) (lf 5570207763)) (node (lf 368677) (lf 1026915282369413164) (lf 368677) (lf 368677)) (node (lf 12175328519692063703106) (lf 9372080982320913285148) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 62129454243913) (lf 12013928496) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 101165808427156) (lf 3522863) (lf 101165808427156) (lf 101165808427156)) (node (lf 864788446912544936) (lf 954873085252239432) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134155184283796) (lf 9150449846254446313516) (lf 134155184283796) (lf 134155184283796)) (node (lf 1135037413930598572) (lf 792721498568917004) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 105014166282383) (lf 3342697) (lf 105014166282383) (lf 105014166282383)) (node (lf 1531963) (lf 1144050654123114616) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983196) (lf 9150485882748046737466) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 7852564533) (lf 1044913185855406094) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630683653) (lf 141304358756543) (lf 87966836359200) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 1116999920441557020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1859779) (lf 7084387479601361141788) (lf 1859779) (lf 1859779)) (node (lf 8634112179769926238370) (lf 9298276031209849946212) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 83418980732527781374738436) (lf 3244301) (lf 17180917828) (lf 83418980732527781374738436)) (node (lf 129754184655012) (lf 1035935128356700206) (lf 129754184655012) (lf 129754184655012)) (node (lf 1679437) (lf 8486276985408123666472) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 16577708126) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (node (lf 7852171301) (lf 1026937276360065108) (lf 7852171301) (lf 7852171301)) (node (lf 66526426882133) (lf 9371954890327439704108) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203773452495) (lf 11811553292) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214846493) (lf 3391859) (lf 2214846493) (lf 2214846493)) (node (lf 3959857197) (lf 7822320290746845429784) (lf 3959857197) (lf 3959857197)) (node (lf 139103053652125) (lf 9372080998813587701818) (lf 139103053652125) (lf 139103053652125)) (node (lf 2040055) (lf 8117261028144852451348) (lf 2040055) (lf 2040055)))) (node (node (node (lf 598041) (lf 70927023808577) (lf 8117360116132747804708) (lf 598041)) (node (lf 8486285992611741450374) (lf 1116999920575774750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 900805694897848348) (lf 127008023109831) (lf 127008023109831)) (node (lf 134706081112293) (lf 135804450734092) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 7822230220957885309074) (lf 3375385) (lf 999907975236354118) (lf 7822230220957885309074)) (node (lf 131403384938639) (lf 1135014320561684532) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972615) (lf 8486403086197690269736) (lf 14966972615) (lf 14966972615)) (node (lf 1117020815994978472) (lf 1112519965414375528) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 6241361947) (lf 3293515) (lf 6241361947) (lf 6241361947)) (node (lf 2023609) (lf 1026943873429831776) (lf 2023609) (lf 2023609)) (node (lf 66526426767385) (lf 9150485876150976970798) (lf 66526426767385) (lf 66526426767385)) (node (lf 62129722695729) (lf 15972810764) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 106113677910169) (lf 3473791) (lf 106113677910169) (lf 106113677910169)) (node (lf 11658630516849915559964) (lf 9371954879332323426328) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 105785658228184424664121374) (lf 9298276011418640646208) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315284664) (lf 999880487445495828) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 548883) (lf 8658067565) (lf 8191075029336124031002) (lf 548883)) (node (lf 29139809902627) (lf 1116999920173121560) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114325179) (lf 9150341751067296202780) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051161) (lf 1035937872975020104) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 2214715405) (lf 141304358772929) (lf 1044931877553078320) (lf 2214715405)) (node (lf 1044936280432255140) (lf 1135014319756378152) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15570903238) (lf 9150611967044938924060) (lf 15570903238) (lf 15570903238)) (node (lf 131407143297191) (lf 10737836064) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214797333) (lf 3408169) (lf 129757942218856) (lf 2214797333)) (node (lf 4362477613) (lf 1008913531800387648) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 6862999537914772619308) (lf 48933972254741) (lf 48933972254741)) (node (lf 110016824881924623630630956) (lf 1153002877057400844) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 18144022454287) (lf 3342687) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639513) (lf 126456924340326) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 9298167918430513791028) (lf 16846119067) (lf 16846119067)) (node (lf 1859795) (lf 8117261024846317568014) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597587) (lf 2089087) (lf 140747824168986) (lf 1597587)) (node (lf 99517413531813) (lf 900827138327379996) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197630113) (lf 7822203199355556839452) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345474209) (lf 1026943867859796064) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10403094675) (lf 3318163) (lf 8781695110963702595632) (lf 10403094675)) (node (lf 892973) (lf 1116999921515298860) (lf 892973) (lf 892973)) (node (lf 1925325) (lf 8264916051025648255006) (lf 1925325) (lf 1925325)) (node (lf 57731273269289) (lf 2023492) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 50031738724379) (lf 3359031) (lf 50031738724379) (lf 50031738724379)) (node (lf 105564995944616) (lf 1026930679290298440) (lf 105564995944616) (lf 105564995944616)) (node (lf 52232641372183) (lf 7896107278036934131756) (lf 52232641372183) (lf 52232641372183)) (node (lf 1135037413527748780) (lf 990879885126008844) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 122606218076311) (lf 3162479) (lf 122606218076311) (lf 122606218076311)) (node (lf 1007675) (lf 6862891440528599253016) (lf 1007675) (lf 1007675)) (node (lf 123709890978005) (lf 954865383100809274) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712114389) (lf 9530179598) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1105927) (lf 9445881521099734106334) (lf 10738139168) (lf 1105927)) (node (lf 3154452519) (lf 1144021518205829148) (lf 3154452519) (lf 3154452519)) (node (lf 97926681079912863791333380) (lf 8412553052910864777244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971941) (lf 1144050653250650224) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 83418980840616371656237060) (lf 3162383) (lf 1153043558988234820) (lf 83418980840616371656237060)) (node (lf 1433647) (lf 1144021519413788718) (lf 1433647) (lf 1433647)) (node (lf 7315628109) (lf 8264925063722461151272) (lf 7315628109) (lf 7315628109)) (node (lf 128108608659625) (lf 15973376110) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 8043618171440365453450) (lf 3293509) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 828761849185206420) (lf 1117009268907638868) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287348761) (lf 1035922479812231212) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144045712696983726) (lf 108856349327372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 53330676293663) (lf 3408249) (lf 53330676293663) (lf 53330676293663)) (node (lf 8389091373) (lf 8486403077401597247512) (lf 8389091373) (lf 8389091373)) (node (lf 9298167940976811278492) (lf 900825486107148352) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2039929) (lf 8707583860102396117012) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1171595) (lf 70926889590897) (lf 90165859614756) (lf 1171595)) (node (lf 3825541157) (lf 878300894658461736) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 8265096193911231774748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008067021611234) (lf 140754065293324) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1237015) (lf 3522841) (lf 9445777909713082318918) (lf 1237015)) (node (lf 1071953480082833550) (lf 900827140340645946) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966972559) (lf 9298113868637915480104) (lf 14966972559) (lf 14966972559)) (node (lf 909419) (lf 693632409685573644) (lf 909419) (lf 909419))) (node (node (lf 2214830093) (lf 3359063) (lf 2214830093) (lf 2214830093)) (node (lf 1564839) (lf 1117015862219309152) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 1144009971320356910) (lf 1794139) (lf 1794139)) (node (lf 13577380161132323242032) (lf 140746079010828) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 123705863938201) (lf 878287699444989976) (lf 123705863938201) (lf 123705863938201)) (node (lf 11658900736126092673052) (lf 6198817663272125448220) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 140202833862871) (lf 954873079682203720) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523849851) (lf 108861583835156) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1138821) (lf 141304224768221) (lf 96767358402586) (lf 1138821)) (node (lf 55528894308389) (lf 878288799225069596) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 6641602571436743295004) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 1144024264971518024) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 3288604687) (lf 141303956119745) (lf 108863462883376) (lf 3288604687)) (node (lf 1342130966965370924) (lf 878300894926897196) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 647245) (lf 9150620974244193681436) (lf 647245) (lf 647245)) (node (lf 9076870068535266164902) (lf 990890335050367008) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84628054252200188107210772) (lf 3162411) (lf 140753327095916) (lf 84628054252200188107210772)) (node (lf 62126769446953) (lf 105562445316160) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 9297969755648862617644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110016824881924623227781164) (lf 84666958954508) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 86441664369572614550798350) (lf 3391845) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16711622837) (lf 136348770959472) (lf 16711622837) (lf 16711622837)) (node (lf 51133398294557) (lf 7379562422871689527354) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389599349) (lf 90169483231246) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 106501) (lf 115457138711704186634747966) (lf 9445723842328297963546) (lf 106501)) (node (lf 125905424130181) (lf 1008892087766876188) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231053472) (lf 9297942725255005323292) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 140752589668512) (lf 1117015860944175200) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 1044943972181000260) (lf 7748434236364146507923)) (node (lf 3288702989) (lf 878300895061114926) (lf 3288702989) (lf 3288702989)) (node (lf 1925327) (lf 900806794409476126) (lf 1925327) (lf 1925327)) (node (lf 66527500738633) (lf 135805256138820) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10404368998033204142098) (lf 3244349) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482931) (lf 109964249923656) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 9150485875051465343020) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856897071) (lf 792723697592205324) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 122608365592719) (lf 3285391) (lf 122608365592719) (lf 122608365592719)) (node (lf 104466155454618) (lf 702645112269930520) (lf 104466155454618) (lf 104466155454618)) (node (lf 139103322218709) (lf 9371954898024021098554) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549813) (lf 129751902421006) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10134610055) (lf 9408965512754617893054) (lf 129753110380576) (lf 10134610055)) (node (lf 11745435815) (lf 837756401438113822) (lf 11745435815) (lf 11745435815)) (node (lf 56630687899719) (lf 9371783744745506291740) (lf 56630687899719) (lf 56630687899719)) (node (lf 64328208785445) (lf 135800021008396) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 117110136283283) (lf 3326223) (lf 1153051255569743940) (lf 117110136283283)) (node (lf 7449600047) (lf 954870335466537012) (lf 7449600047) (lf 7449600047)) (node (lf 15839494349) (lf 8486340035802906968104) (lf 15839494349) (lf 15839494349)) (node (lf 136904835899593) (lf 120958292295768) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 18143888236557) (lf 3227975) (lf 18143888236557) (lf 18143888236557)) (node (lf 466983) (lf 1026938372113596502) (lf 466983) (lf 466983)) (node (lf 53332287332425) (lf 1144008871808729132) (lf 53332287332425) (lf 53332287332425)) (node (lf 9372022478413690945710) (lf 129749620391948) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4362346521) (lf 3506553) (lf 4362346521) (lf 4362346521)) (node (lf 8389140533) (lf 9371846792941266337816) (lf 8389140533) (lf 8389140533)) (node (lf 53332690034775) (lf 1008911877164236864) (lf 53332690034775) (lf 53332690034775)) (node (lf 113643749955258445950812216) (lf 8781388850795878055956) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 9887797121271134789636) (lf 70926889525313) (lf 11006574628) (lf 9887797121271134789636)) (node (lf 97318121824421) (lf 900827139132686376) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964805) (lf 9298113862040845713436) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099008067021611172) (lf 12013699092) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 5838725143) (lf 3277083) (lf 15838576728) (lf 5838725143)) (node (lf 1450033) (lf 1026922978950807610) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 9371954888128416448552) (lf 6107586579) (lf 6107586579)) (node (lf 16040943843) (lf 990869989521211404) (lf 16040943843) (lf 16040943843))) (node (node (lf 51129237020685) (lf 3227993) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023591) (lf 1144037459983581280) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 837768494254080052) (lf 6376087579) (lf 6376087579)) (node (lf 958563) (lf 1044957166320730124) (lf 958563) (lf 958563))) (node (node (lf 1008894837821505688) (lf 878297595049787416) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592287) (lf 711654510547943452) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862815) (lf 8486466154184659615816) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599019) (lf 127553281785876) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1138823) (lf 141304224653533) (lf 1044919782925172762) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 878296495806578716) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862469153) (lf 7822194192156302082076) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010313249) (lf 9150548947436481200212) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 401441) (lf 1157564759124213952) (lf 120958090969136) (lf 401441)) (node (lf 3288703013) (lf 900814492802809900) (lf 3288703013) (lf 3288703013)) (node (lf 876623) (lf 1134992876326748188) (lf 876623) (lf 876623)) (node (lf 66527500755045) (lf 12013830180) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 87971199107220) (lf 3309867) (lf 9445732885811436437596) (lf 87971199107220)) (node (lf 106114751783085) (lf 1135012668542779456) (lf 106114751783085) (lf 106114751783085)) (node (lf 120960574963860) (lf 9297996777246626889772) (lf 120960574963860) (lf 120960574963860)) (node (lf 139104127590573) (lf 999883785980035084) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 105014166282395) (lf 3424615) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416524441) (lf 139647305891952) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 9371810782835944980538) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566565) (lf 792711605648752654) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1409392645) (lf 141304358985951) (lf 8707601881097975398432) (lf 1409392645)) (node (lf 125906229436549) (lf 1035935127148740636) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 7379508363183486566428) (lf 565315) (lf 565315)) (node (lf 15772459235) (lf 9372063005305799114848) (lf 15772459235) (lf 15772459235))) (node (node (lf 46731190542357) (lf 3293449) (lf 14898937924) (lf 46731190542357)) (node (lf 59926403915789) (lf 963877534318641198) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925339) (lf 9371954882630858309662) (lf 1925339) (lf 1925339)) (node (lf 66528037642281) (lf 1112516664597741638) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87421711769747) (lf 3375425) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 1144024269602144328) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 9371909854331165917228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 110620845065368920025317422) (lf 1062939679260966924) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8191210140627843104910) (lf 3457393) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362559541) (lf 8264952076524132401176) (lf 4362559541) (lf 4362559541)) (node (lf 139103322218653) (lf 9150620990736868098106) (lf 139103322218653) (lf 139103322218653)) (node (lf 991351) (lf 9445723835731228196878) (lf 991351) (lf 991351)))) (node (node (node (lf 13356032135) (lf 70927023841377) (lf 1153009474127724576) (lf 13356032135)) (node (lf 15503515811) (lf 1026907585788018718) (lf 15503515811) (lf 15503515811)) (node (lf 127007486189767) (lf 7822320292945868685340) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304034852) (lf 1466380) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 117110136316053) (lf 3195157) (lf 127556637229126) (lf 117110136316053)) (node (lf 131403519221927) (lf 1026927929504596020) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302181903) (lf 8265006128515753967656) (lf 5302181903) (lf 5302181903)) (node (lf 1117020816129425608) (lf 1112516666074136668) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1946378261) (lf 3162443) (lf 1946378261) (lf 1946378261)) (node (lf 1515699) (lf 1117010368419266646) (lf 1515699) (lf 1515699)) (node (lf 66526426865689) (lf 8265006131814288850990) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926084202601) (lf 14764703756) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 87046201075363972919820312) (lf 3416479) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 3557138461) (lf 8265105198911463276568) (lf 3557138461) (lf 3557138461)) (node (lf 52232909938719) (lf 1026926275673751616) (lf 52232909938719) (lf 52232909938719)) (node (lf 136905641238713) (lf 8117360107336654782484) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 96217938911367) (lf 70926620958785) (lf 129753378816036) (lf 96217938911367)) (node (lf 128104984289445) (lf 1008898684836642856) (lf 128104984289445) (lf 128104984289445)) (node (lf 5973286983) (lf 8412724189696705167388) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 12013748250) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14429659287) (lf 3490079) (lf 127558113624156) (lf 14429659287)) (node (lf 35737416622121) (lf 1116999922454822970) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 1035920280788975656) (lf 14698602707) (lf 14698602707)) (node (lf 62129722712165) (lf 693635708220506124) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 121506840682651) (lf 3195229) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543157) (lf 125353654616164) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 9298023803242437673012) (lf 14967087323) (lf 14967087323)) (node (lf 2007267) (lf 1153049056546455564) (lf 2007267) (lf 2007267))) (node (node (lf 1335331) (lf 900803497686532120) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 6420223628153316507676) (lf 8523341871) (lf 8523341871)) (node (lf 140202699579551) (lf 1008916275210747976) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816731) (lf 990873288056700948) (lf 17114816731) (lf 17114816731)))))) (node (node (node (node (node (lf 155655) (lf 2072701) (lf 720660607338283034) (lf 155655)) (node (lf 15235063971) (lf 1026904287253135384) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 8412471988117571960860) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918370892693662) (lf 1026930673720262728) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 927837191354310794) (lf 141304359002305) (lf 11811717168) (lf 927837191354310794)) (node (lf 1044931881915957412) (lf 107213658914856) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7047159881) (lf 9371954881531346681884) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 1112516661644951578) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7895918115861830975622) (lf 3260709) (lf 129757271130206) (lf 7895918115861830975622)) (node (lf 7583703087) (lf 900827140743299136) (lf 7583703087) (lf 7583703087)) (node (lf 51132995625029) (lf 9298275998224501112872) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727060930605) (lf 81369766199308) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 120956816408724) (lf 3244383) (lf 120956816408724) (lf 120956816408724)) (node (lf 4362543129) (lf 1135032463510175844) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 9298059832039456702516) (lf 16846151899) (lf 16846151899)) (node (lf 2056419) (lf 5903651735997144842254) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335435) (lf 1153060609606910172) (lf 127553684439066) (lf 1335435)) (node (lf 99517413499043) (lf 878304192388087836) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115288670369) (lf 9297933718055750565916) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490653) (lf 9150593984532266614870) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 5570256915) (lf 3227907) (lf 140749300564016) (lf 5570256915)) (node (lf 3020201997) (lf 1026927928967725100) (lf 3020201997) (lf 3020201997)) (node (lf 1695949) (lf 9297915704756752678942) (lf 1695949) (lf 1695949)) (node (lf 62129454243881) (lf 16577331248) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1269787) (lf 3375413) (lf 1269787) (lf 1269787)) (node (lf 97318457409704) (lf 963880284506996808) (lf 97318457409704) (lf 97318457409704)) (node (lf 1761367) (lf 9298023798844391161900) (lf 1761367) (lf 1761367)) (node (lf 1067481769849749676) (lf 87965493886988) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 122606352326799) (lf 3178861) (lf 122606352326799) (lf 122606352326799)) (node (lf 516155) (lf 1144050657881211000) (lf 516155) (lf 516155)) (node (lf 105181121531399715726917660) (lf 9298059835337991585850) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 7852433461) (lf 1062927584633323534) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630814725) (lf 140204578824415) (lf 990879885126303776) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1134992877333479452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 7379535384781250838556) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1117019159479058534) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371656237074) (lf 3260685) (lf 127550328864836) (lf 83418980840616371656237074)) (node (lf 15839133869) (lf 107214061568046) (lf 15839133869) (lf 15839133869)) (node (lf 6241755205) (lf 774711502401011752) (lf 6241755205) (lf 6241755205)) (node (lf 108807751488355205353373736) (lf 15570722920) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 6862900449933387776138) (lf 3195205) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 93091568007182266614972436) (lf 1035944475614822484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106603545) (lf 8486529189186280128556) (lf 48934106603545) (lf 48934106603545)) (node (lf 140203773452463) (lf 96762929217548) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214846489) (lf 3506547) (lf 2214846489) (lf 2214846489)) (node (lf 3959857181) (lf 7896107267041817853976) (lf 3959857181) (lf 3959857181)) (node (lf 9298167940976811344076) (lf 7822320312737077985344) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089207) (lf 720657308803399700) (lf 2089207) (lf 2089207)))) (node (node (node (lf 598057) (lf 70927023743073) (lf 8707655926492527198244) (lf 598057)) (node (lf 1384489) (lf 1144021518340046878) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 9150485866255372320796) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307766132901) (lf 135804584968204) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7822230218758660702340) (lf 3408153) (lf 1153030364848652358) (lf 7822230218758660702340)) (node (lf 131404458745999) (lf 1144021519816441908) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714439) (lf 900812291967615016) (lf 16040714439) (lf 16040714439)) (node (lf 1925227) (lf 1153049059969204328) (lf 1925227) (lf 1925227))) (node (node (lf 18143888187405) (lf 3342667) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564851) (lf 1035951072684589152) (lf 1564851) (lf 1564851)) (node (lf 103971162662587912732344344) (lf 9371846805035894243374) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 70926084186161) (lf 17180917772) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 123705863954585) (lf 3506559) (lf 123705863954585) (lf 123705863954585)) (node (lf 11658900736126495391772) (lf 1116976278525575192) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 105785658223678075989245982) (lf 9372062987713613070400) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 1121531563521933496) (lf 1044916484390289428) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 548899) (lf 8658067549) (lf 8560009910810986151962) (lf 548899)) (node (lf 29140078370853) (lf 1135014318682636312) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 9297915703657241051164) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329693) (lf 9150620998433449492552) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 3288457229) (lf 141304224751841) (lf 1062946276330995760) (lf 3288457229)) (node (lf 3959808045) (lf 1144021519011135528) (lf 3959808045) (lf 3959808045)) (node (lf 15570903238) (lf 9298185919634883772444) (lf 15570903238) (lf 15570903238)) (node (lf 9076870068535266394310) (lf 12013797408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 48930482233365) (lf 3424553) (lf 130857453863016) (lf 48930482233365)) (node (lf 62126769446957) (lf 1026926277485690944) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327672045637) (lf 7084360466799689891884) (lf 64327672045637) (lf 64327672045637)) (node (lf 110016382146554406048989228) (lf 720660604922314764) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 34636831121435) (lf 3490145) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953526453) (lf 1117019164512288870) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 9371954894725486215220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1728691) (lf 87970459942926) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597603) (lf 70927023726687) (lf 999883785980543002) (lf 1597603)) (node (lf 95119098552453) (lf 954848892238331932) (lf 95119098552453) (lf 95119098552453)) (node (lf 869299194036617376) (lf 8264925057125391384604) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140752589668572) (lf 9298185957018279116896) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 14161191059) (lf 3326211) (lf 8781713125362212110384) (lf 14161191059)) (node (lf 7315234829) (lf 1135001673426501676) (lf 7315234829) (lf 7315234829)) (node (lf 1679499) (lf 9371720695450234617886) (lf 1679499) (lf 1679499)) (node (lf 66528037642341) (lf 12013207620) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 50029859659795) (lf 3408183) (lf 50029859659795) (lf 50029859659795)) (node (lf 434227) (lf 1035937874786959432) (lf 434227) (lf 434227)) (node (lf 103367511432038939215151126) (lf 8265042159511796252716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1957999) (lf 1044923081459761164) (lf 1957999) (lf 1957999))) (node (node (lf 105014032031887) (lf 3211631) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341787) (lf 7379400274593406222360) (lf 4228341787) (lf 4228341787)) (node (lf 139103322218715) (lf 9298113878533520130106) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114357) (lf 120955809267726) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 122887) (lf 9445881521099734106302) (lf 120957017227296) (lf 122887)) (node (lf 6912548903) (lf 878294296917508126) (lf 6912548903) (lf 6912548903)) (node (lf 97926681115941660810297348) (lf 837755300114546716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 1144052852273938544) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 99516071190675) (lf 3211535) (lf 1062977062656868420) (lf 99516071190675)) (node (lf 3288719375) (lf 878304193998700596) (lf 3288719375) (lf 3288719375)) (node (lf 6241755149) (lf 7379535391378320605224) (lf 6241755149) (lf 6241755149)) (node (lf 136904835915977) (lf 16577839214) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 8043618172539877081226) (lf 3342661) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1098979476296319140) (lf 1135023667417153620) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882121) (lf 9150620983040286703660) (lf 66526426882121) (lf 66526426882121)) (node (lf 1076488969238724782) (lf 557068) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214830105) (lf 3424633) (lf 2214830105) (lf 2214830105)) (node (lf 8389091357) (lf 900803495874592792) (lf 8389091357) (lf 8389091357)) (node (lf 9298154428528259072156) (lf 9150485886046581620800) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926621024345) (lf 738671707312914452) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 1269899) (lf 70926889590881) (lf 990882084149559332) (lf 1269899)) (node (lf 7046766629) (lf 878304193193394216) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 8412670146501176623132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062977070778040484) (lf 12013649934) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 2080579607) (lf 3162395) (lf 14764703832) (lf 2080579607)) (node (lf 1071961176731410574) (lf 954870335869190202) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 1008898683024703528) (lf 16040714383) (lf 16040714383)) (node (lf 16040960235) (lf 738668406630367244) (lf 16040960235) (lf 16040960235))) (node (node (lf 51129505521677) (lf 3408215) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564823) (lf 1117015865977405536) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 7084387492795500675124) (lf 6376104027) (lf 6376104027)) (node (lf 13577380161132323209264) (lf 999920069864292364) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 123708011454621) (lf 878288798956634136) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 7895918118056491204636) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 9150539933640156676168) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389615707) (lf 9932832788) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 1204357) (lf 139105067180253) (lf 8117360110635189665818) (lf 1204357)) (node (lf 55528894341157) (lf 756690508633669660) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362477601) (lf 6862963500321660567580) (lf 4362477601) (lf 4362477601)) (node (lf 70925010329633) (lf 9372062992111659581512) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 270349) (lf 1157564759124410592) (lf 8560181059691454447664) (lf 270349)) (node (lf 1342130966965354530) (lf 837764098019508268) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745549) (lf 9298194926834138529820) (lf 745549) (lf 745549)) (node (lf 9076870067985174806694) (lf 1112510064977739808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 88520954929301) (lf 3195179) (lf 140753461313646) (lf 88520954929301)) (node (lf 7583703081) (lf 107215269527616) (lf 7583703081) (lf 7583703081)) (node (lf 121510330785941) (lf 7084387488397454164012) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104127639781) (lf 10334978060) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 86441664369572064459407374) (lf 3539301) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953526441) (lf 136352529055856) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605853) (lf 8265006138411358617658) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131109) (lf 8560027918612425900046) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 172037) (lf 115457138711704186634616894) (lf 9445777885523826507802) (lf 172037)) (node (lf 99517413499013) (lf 1008913529384468508) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933327044768) (lf 9371729701549977747484) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140752589652128) (lf 1135030259722092640) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 1220629) (lf 3178761) (lf 1062958370958917700) (lf 1220629)) (node (lf 7315267629) (lf 878307492130979886) (lf 7315267629) (lf 7315267629)) (node (lf 1695883) (lf 9371846796239801221150) (lf 1695883) (lf 1695883)) (node (lf 66527500738601) (lf 135805658841156) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10404369013426501156891) (lf 3277117) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1532083) (lf 1117002668079775816) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 9371846803936382615596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826572574767) (lf 90164517175308) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7010483411371519295630) (lf 3309935) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 137451705688242) (lf 6641584554839210524696) (lf 137451705688242) (lf 137451705688242)) (node (lf 123709890928797) (lf 1026922977138868282) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547861) (lf 130851414065166) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 2105473) (lf 130852622024736) (lf 11208351879)) (node (lf 11342766215) (lf 878307491057238046) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 7379562406379015110684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 135800423710732) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 99516339658901) (lf 3391763) (lf 13288276038) (lf 99516339658901)) (node (lf 7449468943) (lf 963877534721294388) (lf 7449468943) (lf 7449468943)) (node (lf 1695823) (lf 837761897184313384) (lf 1695823) (lf 1695823)) (node (lf 136904835899561) (lf 135804584968280) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2214830107) (lf 3260743) (lf 2214830107) (lf 2214830107)) (node (lf 516119) (lf 1026938375871692886) (lf 516119) (lf 516119)) (node (lf 66526963769429) (lf 9298276000423524368428) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129856946281) (lf 13288128524) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6509830169) (lf 3539321) (lf 6509830169) (lf 6509830169)) (node (lf 4362444829) (lf 7896161310237346398232) (lf 4362444829) (lf 4362444829)) (node (lf 69825498701911) (lf 9150593972437638709312) (lf 69825498701911) (lf 69825498701911)) (node (lf 113643491687329514818043960) (lf 792714902841458708) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1171471) (lf 70926889394241) (lf 120957285662756) (lf 1171471)) (node (lf 128104447402149) (lf 954855489308098600) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 9371900838335818137628) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 98416223518740) (lf 1892455) (lf 1892455))) (node (node (lf 10268893331) (lf 3293467) (lf 15972810840) (lf 10268893331)) (node (lf 26941189365801) (lf 1026927929907249210) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 8486529186987256873000) (lf 14430150867) (lf 14430150867)) (node (lf 16846282987) (lf 1044913185854963724) (lf 16846282987) (lf 16846282987))) (node (node (lf 6241361941) (lf 3277145) (lf 6241361941) (lf 6241361941)) (node (lf 2023575) (lf 1144037463741677664) (lf 2023575) (lf 2023575)) (node (lf 6107586587) (lf 9297996781644673400884) (lf 6107586587) (lf 6107586587)) (node (lf 111830139851395718072385586) (lf 1153043558988234764) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1008911880453079196) (lf 878300893584719896) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523358271) (lf 9150296715071022415900) (lf 8523358271) (lf 8523358271)) (node (lf 140202699612375) (lf 9150548940839411433544) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980599003) (lf 129752305074196) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1204359) (lf 139104664527069) (lf 108861986488346) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 783712106397941788) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96718788228421268019740704) (lf 8264916049926136627228) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010280481) (lf 9150593983432754987092) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 1204243) (lf 1157564758855778496) (lf 122057602613296) (lf 1204243)) (node (lf 401453) (lf 900827139401121836) (lf 401453) (lf 401453)) (node (lf 745539) (lf 1144000075715706908) (lf 745539) (lf 745539)) (node (lf 57731273498697) (lf 16577232932) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 828750302635278484) (lf 3326251) (lf 9445777921807710224476) (lf 828750302635278484)) (node (lf 106114751783081) (lf 1135014321366990912) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653364884) (lf 7379562415175108132908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 130307497500845) (lf 1044919782924828684) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 122606352326811) (lf 3178857) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622825) (lf 139651063988336) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 8265042167208377647162) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566549) (lf 8117360104038119899150) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2483134469) (lf 141304358985919) (lf 792721499911225376) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 85771236016156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 810733702350274588) (lf 581699) (lf 581699)) (node (lf 15772475619) (lf 1035953266137808996) (lf 15772475619) (lf 15772475619))) (node (node (lf 46732801155093) (lf 3326217) (lf 15570108484) (lf 46732801155093)) (node (lf 7315234829) (lf 1008913530592428078) (lf 7315234829) (lf 7315234829)) (node (lf 1794187) (lf 9298275992726942973982) (lf 1794187) (lf 1794187)) (node (lf 62129453998121) (lf 1466456) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 102815008792731) (lf 3440961) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639461) (lf 963886881576763476) (lf 3825639461) (lf 3825639461)) (node (lf 9076798001593970114710) (lf 1008900882047959084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 110621361578709332567638062) (lf 1071946878649925644) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8191210140627843072142) (lf 3482023) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362559533) (lf 7379535382582227583000) (lf 4362559533) (lf 4362559533)) (node (lf 139103053717709) (lf 1116994970223247418) (lf 139103053717709) (lf 139103053717709)) (node (lf 1040503) (lf 8707908115977032499214) (lf 1040503) (lf 1040503)))) (node (node (node (lf 891803995751956615) (lf 70927023841345) (lf 8191345248612301635616) (lf 891803995751956615)) (node (lf 11745419399) (lf 1026927928028200990) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 8265042150715703230492) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132963) (lf 974860) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 117110136348821) (lf 3227925) (lf 129755660517446) (lf 117110136348821)) (node (lf 105015240155279) (lf 1035935128759353396) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 7822320299542938452008) (lf 7449862223) (lf 7449862223)) (node (lf 1117020816129425576) (lf 1112519964609069148) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 51129237069845) (lf 3195211) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 1135024766928781398) (lf 1564857) (lf 1564857)) (node (lf 66526963769417) (lf 864786793483468846) (lf 66526963769417) (lf 66526963769417)) (node (lf 62129856913457) (lf 14898937868) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88521357631641) (lf 3359103) (lf 88521357631641) (lf 88521357631641)) (node (lf 8389042221) (lf 9150548914451132366872) (lf 8389042221) (lf 8389042221)) (node (lf 69825364418591) (lf 1116998268758130752) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956185273) (lf 9932668948) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 113811198697607) (lf 70926084087873) (lf 130852890460196) (lf 113811198697607)) (node (lf 128105521160357) (lf 1008913530189774888) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028807) (lf 8486511165991677591580) (lf 7047028807) (lf 7047028807)) (node (lf 108203214755541699262988326) (lf 16577151002) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14429642899) (lf 3211553) (lf 129757136912476) (lf 14429642899)) (node (lf 3288719401) (lf 1135009370007896122) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 9150620980841263448104) (lf 14430134419) (lf 14430134419)) (node (lf 68727060930667) (lf 720657306387382284) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 121506572230805) (lf 3244381) (lf 121506572230805) (lf 121506572230805)) (node (lf 3825639465) (lf 125357412712548) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 7822320306140008218676) (lf 14832853203) (lf 14832853203)) (node (lf 2007251) (lf 666610814739972110) (lf 2007251) (lf 2007251))) (node (node (lf 303139) (lf 900827138058944536) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 6862945485923151052828) (lf 8523341855) (lf 8523341855)) (node (lf 9371954918371161194702) (lf 9150593976835685220424) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816699) (lf 8560280123490093989908) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 286727) (lf 8389615709) (lf 87971265249306) (lf 286727)) (node (lf 1017911383462019235) (lf 1035935126880305176) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325103) (lf 8486258964412544385052) (lf 12819325103) (lf 12819325103)) (node (lf 9371950412022486253726) (lf 9150611991234194735176) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7600842271574514024582) (lf 141304358969569) (lf 96762929381424) (lf 7600842271574514024582)) (node (lf 1044936279962468516) (lf 1116985075893731368) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15570903238) (lf 8486529180390187106332) (lf 15570903238) (lf 15570903238)) (node (lf 128108608413863) (lf 1071955127940530202) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1253401) (lf 3309861) (lf 130856782774366) (lf 1253401)) (node (lf 35737416605737) (lf 954870336271843392) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133264076869) (lf 9372080988917983051816) (lf 51133264076869) (lf 51133264076869)) (node (lf 68726792429613) (lf 990873288056143884) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 120957017759892) (lf 3277151) (lf 120957017759892) (lf 120957017759892)) (node (lf 8120705081) (lf 1144039659006836836) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 9371846808334429126708) (lf 14967070875) (lf 14967070875)) (node (lf 2056403) (lf 693632412504244238) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597579) (lf 1139548161054703836) (lf 129752707727386) (lf 1597579)) (node (lf 125905692565667) (lf 878307490923020316) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695665) (lf 9371720694350722990108) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212065) (lf 9298167937122211463254) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 82814444134824463330082835) (lf 3260675) (lf 990888681219489840) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 1035935128222482476) (lf 7315234853) (lf 7315234853)) (node (lf 1679555) (lf 7084324430306089467934) (lf 1679555) (lf 1679555)) (node (lf 66527500755017) (lf 135802974158916) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 17044376608787) (lf 3391797) (lf 17044376608787) (lf 17044376608787)) (node (lf 105564995961004) (lf 1008916280780783688) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232775721031) (lf 9371810775139363586092) (lf 52232775721031) (lf 52232775721031)) (node (lf 1135037413930401964) (lf 891800691847462924) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 122608365609119) (lf 3244397) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341787) (lf 1144052856904466556) (lf 4228341787) (lf 4228341787)) (node (lf 105181121517887267174711324) (lf 9371846811632964010042) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980582645) (lf 1152999578522910734) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 11074183301) (lf 140204578824383) (lf 999887084515262496) (lf 11074183301)) (node (lf 8412526040113757855876) (lf 1135014318951071772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042086981) (lf 7822257242551085383708) (lf 55531042086981) (lf 55531042086981)) (node (lf 55531981545509) (lf 1144040757645934694) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 83418980840614172431630340) (lf 3293453) (lf 1044956066809086020) (lf 83418980840614172431630340)) (node (lf 15839109284) (lf 1116999921649516590) (lf 15839109284) (lf 15839109284)) (node (lf 7315497029) (lf 9150359772062875484200) (lf 7315497029) (lf 7315497029)) (node (lf 136904835916005) (lf 16577790056) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 8043492070650799079562) (lf 3227973) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101716973625493) (lf 116561319690324) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 1026915280557473836) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773255855) (lf 990888681219162124) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 4362346527) (lf 3252619) (lf 4362346527) (lf 4362346527)) (node (lf 8389091381) (lf 8265042148516679974936) (lf 8389091381) (lf 8389091381)) (node (lf 8265136760400524181660) (lf 8265042170506912530496) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023655) (lf 87970862596116) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4899282969) (lf 70927023743041) (lf 8781442902787499622436) (lf 4899282969)) (node (lf 2751782949) (lf 878296496611885096) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093634) (lf 9298059818845317169180) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134705812644005) (lf 135805256138764) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7822230220957683957892) (lf 3424537) (lf 8560280150977884684358) (lf 7822230220957683957892)) (node (lf 855780697969049742) (lf 878307492936286266) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893165199) (lf 9150485872852442087464) (lf 13893165199) (lf 13893165199)) (node (lf 7449976939) (lf 1153057309863182440) (lf 7449976939) (lf 7449976939))) (node (node (lf 2214830101) (lf 3391829) (lf 2214830101) (lf 2214830101)) (node (lf 1466535) (lf 123154631360608) (lf 1466535) (lf 1466535)) (node (lf 103972048106303450790821912) (lf 8265096203806836424750) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 70926084153393) (lf 120952453791756) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 123708011454623) (lf 3539327) (lf 123708011454623) (lf 123708011454623)) (node (lf 11658900736126495326236) (lf 1134990677303492632) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 123710025195735) (lf 9372081002112122585152) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153058410315186360) (lf 1062930883168206868) (lf 1153058410315186360) (lf 1153058410315186360))))) (node (node (node (node (lf 9518817198302440767492) (lf 8389501021) (lf 90170288537626) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 1144021517937393688) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 9371702679952213475356) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051105) (lf 1117002666804641864) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 270351) (lf 141304224751809) (lf 1071953475719954480) (lf 270351)) (node (lf 1342104577880981538) (lf 878297596391964716) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15570903238) (lf 9371972895929856196636) (lf 15570903238) (lf 15570903238)) (node (lf 9076870068535266394278) (lf 10738393120) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5972893717) (lf 3457321) (lf 140753058660456) (lf 5972893717)) (node (lf 7583703085) (lf 1026927930309902400) (lf 7583703085) (lf 7583703085)) (node (lf 51132995510293) (lf 7379508371979579588652) (lf 51132995510293) (lf 51132995510293)) (node (lf 110016824881924623630434348) (lf 738675003700232204) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 52229017165851) (lf 3514795) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622761) (lf 1135033563021803622) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 1116991671688364084) (lf 1810525) (lf 1810525)) (node (lf 9224480056518695862450) (lf 6493992582353198022670) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 7158066364012550996100) (lf 70927023726655) (lf 8191345245313766752282) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 954870333855924252) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231119024) (lf 8412499009715336232988) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709958095008) (lf 1035951067114553440) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10403111059) (lf 3514795) (lf 13288128580) (lf 10403111059)) (node (lf 3288703013) (lf 1135014320024813612) (lf 3288703013) (lf 3288703013)) (node (lf 1695939) (lf 7379535385880762466334) (lf 1695939) (lf 1695939)) (node (lf 62129454227529) (lf 16576610372) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 50031738707987) (lf 3424567) (lf 50031738707987) (lf 50031738707987)) (node (lf 483379) (lf 1035937878545055816) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 8486403088396713525292) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826572574823) (lf 1062937480237678604) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 122606218076303) (lf 3244399) (lf 122606218076303) (lf 122606218076303)) (node (lf 8254873627) (lf 7822122132363240767512) (lf 8254873627) (lf 8254873627)) (node (lf 139103053766869) (lf 1008908578629353530) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980549861) (lf 122055320911886) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 581639) (lf 9445881521099733975230) (lf 122056528871456) (lf 581639)) (node (lf 6912598055) (lf 878296495940796446) (lf 6912598055) (lf 6912598055)) (node (lf 97926681115943859833552900) (lf 9150422815860589019164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 64328745918533) (lf 9372081032898448162936) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 99516339626131) (lf 3244303) (lf 1071984262045827140) (lf 99516339626131)) (node (lf 7449485359) (lf 878307492533633076) (lf 7449485359) (lf 7449485359)) (node (lf 7315496973) (lf 7822257249148155150376) (lf 7315496973) (lf 7315496973)) (node (lf 136904835915945) (lf 17181335680) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1286173) (lf 3162439) (lf 1286173) (lf 1286173)) (node (lf 1098979476296319124) (lf 1144030866671910996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106505241) (lf 1116987273641852972) (lf 48934106505241) (lf 48934106505241)) (node (lf 1144045712696787118) (lf 120952453627916) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 4362346525) (lf 3449251) (lf 4362346525) (lf 4362346525)) (node (lf 4362510381) (lf 9150485864056349065240) (lf 4362510381) (lf 4362510381)) (node (lf 9298167940976408625308) (lf 9298059838636526469184) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 113643749955258445950943320) (lf 90169885884436) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 3020136461) (lf 70926889590849) (lf 1062939679261229092) (lf 3020136461)) (node (lf 7046832169) (lf 878307491728326696) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 954848890426392604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099005867797004452) (lf 16577052686) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 5838675991) (lf 3195163) (lf 14898937944) (lf 5838675991)) (node (lf 8781505959783715618958) (lf 963877535123947578) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 9150593959243499175976) (lf 5839167571) (lf 5839167571)) (node (lf 15906726115) (lf 9529573388) (lf 15906726115) (lf 15906726115))) (node (node (lf 6241394717) (lf 3178841) (lf 6241394717) (lf 6241394717)) (node (lf 2023615) (lf 1135030260728823904) (lf 2023615) (lf 2023615)) (node (lf 8255152219) (lf 7379535397975390371892) (lf 8255152219) (lf 8255152219)) (node (lf 13577380161132188991536) (lf 1044956066809085964) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 123708011454617) (lf 878294296514854936) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 8264852999531353325596) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862863) (lf 9371900862525073948744) (lf 140202833862863) (lf 140202833862863)) (node (lf 8523833403) (lf 120956211920916) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1335429) (lf 141304224719085) (lf 10335322138) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 878294296783290396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8657575985) (lf 7084324429206577840156) (lf 8657575985) (lf 8657575985)) (node (lf 70925010313305) (lf 9372081006510169096264) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 401421) (lf 1157564759124410560) (lf 8781541988576371720240) (lf 401421)) (node (lf 1342130966965370914) (lf 878304193461829676) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876621) (lf 9371981903129110954012) (lf 876621) (lf 876621)) (node (lf 1908841) (lf 1112511164489383968) (lf 1908841) (lf 1908841))) (node (node (lf 101715631349909) (lf 3244331) (lf 1153042459476590680) (lf 101715631349909)) (node (lf 7583834161) (lf 1116998270033264704) (lf 7583834161) (lf 7583834161)) (node (lf 134705007206549) (lf 7379535393577343860780) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104127639725) (lf 84668301131788) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88521357615255) (lf 3359079) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526425) (lf 138547794247792) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 864793390553235514) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131093) (lf 8707601871202370748430) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 303109) (lf 115457138711701987074490430) (lf 6493992592248802672672) (lf 303109)) (node (lf 125906229502117) (lf 1026906486276390940) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027619828400288) (lf 6862999529118679597084) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913040483) (lf 1144037459111051360) (lf 6913040483) (lf 6913040483))) (node (node (lf 46730922074131) (lf 3211529) (lf 720964) (lf 46730922074131)) (node (lf 3020201997) (lf 900827139535339566) (lf 3020201997) (lf 3020201997)) (node (lf 1794243) (lf 9298113863140357341214) (lf 1794243) (lf 1794243)) (node (lf 57731139051561) (lf 13289021510) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10404369013426366930962) (lf 3309885) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466531) (lf 1117002671837872200) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 9298113870836938735660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826438291503) (lf 891802890870751244) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8191075032088930599054) (lf 3342703) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126004372998078618) (lf 9371720692151699734552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218701) (lf 9150611983537613340730) (lf 139103322218701) (lf 139103322218701)) (node (lf 16443547829) (lf 140747018862606) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355835527) (lf 70927023841401) (lf 140748226822176) (lf 13355835527)) (node (lf 15503532199) (lf 954870333990141982) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 864776897878818844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 135801497583628) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 117108525703317) (lf 3490067) (lf 120959567364166) (lf 117108525703317)) (node (lf 91277957943850287122137102) (lf 1008913530995081268) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6375989319) (lf 9150422822457658785832) (lf 6375989319) (lf 6375989319)) (node (lf 128108474212521) (lf 135805256138840) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 51129505521691) (lf 3293511) (lf 51129505521691) (lf 51129505521691)) (node (lf 319511) (lf 117660831318102) (lf 319511) (lf 319511)) (node (lf 53332287332377) (lf 9372062976718496792620) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926084202605) (lf 1044943972181000204) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 53330676293657) (lf 3187075) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389140525) (lf 8265096191712208519192) (lf 8389140525) (lf 8389140525)) (node (lf 53332690001951) (lf 9298167925027583557696) (lf 53332690001951) (lf 53332690001951)) (node (lf 113643749955258445145505848) (lf 96766955749396) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 3154370575) (lf 70926621089889) (lf 122056797306916) (lf 3154370575)) (node (lf 128104984289447) (lf 954870334661230632) (lf 128104984289447) (lf 128104984289447)) (node (lf 4899528773) (lf 8265105201110486532124) (lf 4899528773) (lf 4899528773)) (node (lf 61029942616135) (lf 990890334245060628) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10671562903) (lf 3326235) (lf 17180917848) (lf 10671562903)) (node (lf 35737416622125) (lf 1035935129162006586) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 1026913081534218280) (lf 14698586323) (lf 14698586323)) (node (lf 1126030764565946594) (lf 1062927584632881164) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 6241361933) (lf 3490139) (lf 6241361933) (lf 6241361933)) (node (lf 9076653869361316282518) (lf 1035953267949748324) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255135771) (lf 8265006135112823734324) (lf 8255135771) (lf 8255135771)) (node (lf 2023669) (lf 1062977062656868364) (lf 2023669) (lf 2023669))) (node (node (lf 1008911880453079192) (lf 878304192119652376) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 9297870667660967264284) (lf 4228341791) (lf 4228341791)) (node (lf 122610245099679) (lf 9371909869724328706120) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980598971) (lf 130851816718356) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1335431) (lf 9445872513900345131228) (lf 10335485978) (lf 1335431)) (node (lf 95119098552483) (lf 878297595318222876) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691323553) (lf 8412490002516081475612) (lf 106115691323553) (lf 106115691323553)) (node (lf 106390194929471084095537184) (lf 9298185950421209350228) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 1543675923) (lf 1157563659344150720) (lf 127555160834096) (lf 1543675923)) (node (lf 3288702989) (lf 954870334929666092) (lf 3288702989) (lf 3288702989)) (node (lf 876611) (lf 9298275991627431346204) (lf 876611) (lf 876611)) (node (lf 57731273498665) (lf 98418102403120) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 101165338640532) (lf 3359023) (lf 8781713156148537688168) (lf 101165338640532)) (node (lf 106114751766697) (lf 1144021520621748288) (lf 106114751766697) (lf 106114751766697)) (node (lf 134154714497172) (lf 8265006130714777223212) (lf 134154714497172) (lf 134154714497172)) (node (lf 139104127393965) (lf 1153006175592333324) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88521357582479) (lf 3211625) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622809) (lf 1135043454868357240) (lf 16711622809) (lf 16711622809)) (node (lf 105181121531399715726983244) (lf 8412616119798322495546) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389566517) (lf 8781442890692871716878) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630618117) (lf 141304358887647) (lf 96767761055776) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 107212853608476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 9297969746852769595420) (lf 1630403) (lf 1630403)) (node (lf 15504007331) (lf 9150621013826612281444) (lf 15504007331) (lf 15504007331))) (node (node (lf 46732801187861) (lf 3178765) (lf 15838576708) (lf 46732801187861)) (node (lf 130304007577765) (lf 1026916381881040942) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925259) (lf 6862963506918730334248) (lf 1925259) (lf 1925259)) (node (lf 66527500509225) (lf 14765416540) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 120407194837147) (lf 3522881) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639445) (lf 1008922877850550356) (lf 3825639445) (lf 3825639445)) (node (lf 53332287348821) (lf 9150593961442522431532) (lf 53332287348821) (lf 53332287348821)) (node (lf 131407411994799) (lf 96761587040268) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8191210140077751713934) (lf 3539313) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362559517) (lf 7379562404179991855128) (lf 4362559517) (lf 4362559517)) (node (lf 121510330736797) (lf 1144016568390123578) (lf 121510330736797) (lf 121510330736797)) (node (lf 974951) (lf 693635711039127572) (lf 974951) (lf 974951)))) (node (node (node (lf 335879) (lf 70927023808625) (lf 792723698934480932) (lf 335879)) (node (lf 15503581351) (lf 1035935127282958366) (lf 15503581351) (lf 15503581351)) (node (lf 118210990497927) (lf 8412616103305648078876) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108474425509) (lf 2023436) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 130855172161606) (lf 6641530511650192507012)) (node (lf 131404458762415) (lf 107214464221236) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 8265042157312772997160) (lf 6375989263) (lf 6375989263)) (node (lf 1049465172316979368) (lf 1112516666208354398) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1946378253) (lf 3244363) (lf 1946378253) (lf 1946378253)) (node (lf 1515687) (lf 1144031966183538774) (lf 1515687) (lf 1515687)) (node (lf 53332287234073) (lf 7822320302841473335342) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926084202545) (lf 15570108428) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 106113677910173) (lf 3383707) (lf 106113677910173) (lf 106113677910173)) (node (lf 8389042205) (lf 9150593950447406153752) (lf 8389042205) (lf 8389042205)) (node (lf 105785658228184424664186958) (lf 1135012667536048192) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315284712) (lf 81369766592532) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 783713206178758790) (lf 116061638501487749844697152) (lf 140748495257636) (lf 783713206178758790)) (node (lf 128105521225897) (lf 1026913083346157608) (lf 128105521225897) (lf 128105521225897)) (node (lf 57730333745221) (lf 1008892085954936860) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407277777123) (lf 135800021516314) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10671546503) (lf 3293473) (lf 130856648556636) (lf 10671546503)) (node (lf 62125695688745) (lf 1135014320964337722) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 1116985074618597416) (lf 14698569875) (lf 14698569875)) (node (lf 68727060930661) (lf 792714901499052044) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 121506840682645) (lf 3277149) (lf 121506840682645) (lf 121506840682645)) (node (lf 3825639449) (lf 1117018061242564708) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 7896107282434980642868) (lf 16846135515) (lf 16846135515)) (node (lf 2007219) (lf 81373390077966) (lf 2007219) (lf 2007219))) (node (node (lf 319523) (lf 954870333587488792) (lf 319523) (lf 319523)) (node (lf 12953575611) (lf 7379454319987958022172) (lf 12953575611) (lf 12953575611)) (node (lf 8265145767599913156766) (lf 9298167929425630068808) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16846250171) (lf 9445723839029763080212) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 286739) (lf 70926889492573) (lf 8117288053041151606810) (lf 286739)) (node (lf 1351717) (lf 107212585173016) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 756690506821730332) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 9371972920119112007752) (lf 1843297) (lf 1843297))) (node (node (lf 122893) (lf 141304358969537) (lf 990888681219326000) (lf 122893)) (node (lf 1044936280432255142) (lf 1116999921246863400) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1646790) (lf 1026906484464451612) (lf 1646790) (lf 1646790)) (node (lf 131407143526599) (lf 1112519960179884058) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5972893719) (lf 3375401) (lf 140752387571806) (lf 5972893719)) (node (lf 3288703017) (lf 963877535526600768) (lf 3288703017) (lf 3288703017)) (node (lf 51133264076821) (lf 8264925065921484406828) (lf 51133264076821) (lf 51133264076821)) (node (lf 110016824881924623630630988) (lf 1044916484389896204) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (node (lf 8120639529) (lf 1144039662764933220) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 1008905280094470196) (lf 14698569883) (lf 14698569883)) (node (lf 2056371) (lf 84671925010446) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335443) (lf 1153060609204256988) (lf 130852219371546) (lf 1335443)) (node (lf 125906229436579) (lf 900805696709787676) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695649) (lf 6862972507520915324956) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490593) (lf 8486529217773582450784) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10134659219) (lf 3293443) (lf 999895880608448560) (lf 10134659219)) (node (lf 368653) (lf 107213927350316) (lf 368653) (lf 368653)) (node (lf 1794253) (lf 7895981169550786134046) (lf 1794253) (lf 1794253)) (node (lf 66527500754985) (lf 1466436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 32437673631771) (lf 3522869) (lf 32437673631771) (lf 32437673631771)) (node (lf 105564995961000) (lf 1026930675532202056) (lf 105564995961000) (lf 105564995961000)) (node (lf 52232641470535) (lf 7822320301741961707564) (lf 52232641470535) (lf 52232641470535)) (node (lf 9298226494919463764140) (lf 10737680396) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87421577519247) (lf 3309933) (lf 87421577519247) (lf 87421577519247)) (node (lf 483355) (lf 6641530511643681980440) (lf 483355) (lf 483355)) (node (lf 105181121531399715324264476) (lf 8265096210403906191418) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16712114405) (lf 108861181181966) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11007066245) (lf 140203773386943) (lf 108862389141536) (lf 11007066245)) (node (lf 1368103) (lf 1144000076588236828) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 8264979100320919928860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930430971973) (lf 1135043453861691504) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 83418980840616371454885892) (lf 3326221) (lf 1062970465587003460) (lf 83418980840616371454885892)) (node (lf 129754184655012) (lf 1135014320159031342) (lf 129754184655012) (lf 129754184655012)) (node (lf 5167947789) (lf 6862972514117985091624) (lf 5167947789) (lf 5167947789)) (node (lf 128108608659657) (lf 16577822828) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 8043618172539944263818) (lf 3260741) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 134702322458773) (lf 1117009265149542484) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769431) (lf 9150611975841031946284) (lf 66526963769431) (lf 66526963769431)) (node (lf 1144045712696983758) (lf 1062946276330831884) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6509830175) (lf 3375481) (lf 6509830175) (lf 6509830175)) (node (lf 3959791645) (lf 8412616101106624823320) (lf 3959791645) (lf 3959791645)) (node (lf 9298167940976811344028) (lf 8412616123096857378880) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023639) (lf 8117288049742616723476) (lf 2023639) (lf 2023639)))) (node (node (node (lf 9740205152083657146372) (lf 70927023611969) (lf 11006410788) (lf 9740205152083657146372)) (node (lf 3288670245) (lf 878297596123529256) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 9371846795140289593372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134706081079461) (lf 135805524606988) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7822230220957885309060) (lf 3490073) (lf 8560289158177139441734) (lf 7822230220957885309060)) (node (lf 1071961176731410598) (lf 900822189384204346) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 9371846801737359360040) (lf 16040845519) (lf 16040845519)) (node (lf 893035) (lf 666610811518697484) (lf 893035) (lf 893035))) (node (node (lf 51129505521685) (lf 3490133) (lf 51129505521685) (lf 51129505521685)) (node (lf 1466519) (lf 123158389456992) (lf 1466519) (lf 1466519)) (node (lf 103972048137830297449857048) (lf 9150611976940543574062) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 111225898279995991999184944) (lf 122052099637260) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 106113677893785) (lf 3309953) (lf 106113677893785) (lf 106113677893785)) (node (lf 11658900732827557789724) (lf 1143997876692451352) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 140202833862875) (lf 8265096218100487585864) (lf 140202833862875) (lf 140202833862875)) (node (lf 2056315) (lf 1071938082557165588) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1106053) (lf 141304224768237) (lf 792718201376342042) (lf 1106053)) (node (lf 29139809902597) (lf 711654512359882780) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325151) (lf 6420241642551826022428) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329689) (lf 1135017065582559304) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 401423) (lf 141304224555201) (lf 1153018270220582960) (lf 401423)) (node (lf 1342130966160048162) (lf 810742500255236140) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1900745) (lf 1035913683719208988) (lf 1900745) (lf 1900745)) (node (lf 9076843046387410583718) (lf 16577200160) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5972959257) (lf 3522857) (lf 130857722298476) (lf 5972959257)) (node (lf 4362477609) (lf 1035935129564659776) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 8264952087519248678956) (lf 64327135043605) (lf 64327135043605)) (node (lf 110016824868412175078228012) (lf 792718200033984524) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 52228882915343) (lf 3375461) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622745) (lf 1144040762276560998) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605909) (lf 1144013269855240244) (lf 68725718605909) (lf 68725718605909)) (node (lf 2007157) (lf 738668408778031118) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1089541) (lf 115457138711704186634747998) (lf 8707854079378573721626) (lf 1089541)) (node (lf 125906229469349) (lf 963877533110681628) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231119008) (lf 9150368772665060474908) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564941984) (lf 9298194964217533874272) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14161240211) (lf 3547567) (lf 108857557303364) (lf 14161240211)) (node (lf 59926672416805) (lf 1144021519279570988) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 7822320294045380313118) (lf 1794255) (lf 1794255)) (node (lf 62129454227497) (lf 135804450734148) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10404224882845128286226) (lf 3178813) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 417811) (lf 109960491827272) (lf 417811) (lf 417811)) (node (lf 118211661586583) (lf 900814490990870572) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856897103) (lf 1071944679626637324) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 122606218043535) (lf 3260783) (lf 122606218043535) (lf 122606218043535)) (node (lf 138001528610971) (lf 8264843990133075312664) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103053766813) (lf 9298167921729048674362) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549845) (lf 127552879132686) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4764852231) (lf 9445881518900173848766) (lf 127554087092256) (lf 4764852231)) (node (lf 11342766243) (lf 878300893987373086) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 9297996768450533867548) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 98416625664012) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 117108525670547) (lf 3293455) (lf 1153049056546455620) (lf 117108525670547)) (node (lf 7449468967) (lf 900827139937992756) (lf 7449468967) (lf 7449468967)) (node (lf 15906611405) (lf 8264979106917989695528) (lf 15906611405) (lf 15906611405)) (node (lf 128108608430249) (lf 17181892736) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 18143888236565) (lf 3211591) (lf 18143888236565) (lf 18143888236565)) (node (lf 1098977826827436180) (lf 1008923977362178134) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882073) (lf 1135001672419770412) (lf 66526426882073) (lf 66526426882073)) (node (lf 1144045712428351662) (lf 127550328700940) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6509830173) (lf 3473785) (lf 6509830173) (lf 6509830173)) (node (lf 4362510365) (lf 9298059816646293913624) (lf 4362510365) (lf 4362510365)) (node (lf 1826911) (lf 9371846814931498893376) (lf 1826911) (lf 1826911)) (node (lf 113643749955258445950943288) (lf 738671708655091732) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 5167751181) (lf 70926889525345) (lf 108862657576996) (lf 5167751181)) (node (lf 89464347826477860678582308) (lf 900812293779554344) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1646665) (lf 9150539909450900865052) (lf 1646665) (lf 1646665)) (node (lf 1099008066820260004) (lf 806232304161914900) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 5838659603) (lf 3244315) (lf 15570108504) (lf 5838659603)) (node (lf 1071961176664227982) (lf 1008913531397734458) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839151123) (lf 9298167911833444024360) (lf 5839151123) (lf 5839151123)) (node (lf 16846266603) (lf 78071231266828) (lf 16846266603) (lf 16846266603))) (node (node (lf 1946329101) (lf 3211609) (lf 1946329101) (lf 1946329101)) (node (lf 1368215) (lf 1135030264486920288) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 8264979113515059462196) (lf 6241869851) (lf 6241869851)) (node (lf 1007733) (lf 1153042459476590604) (lf 1007733) (lf 1007733))) (node (node (lf 864779649745649816) (lf 878296495538143256) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 8412426952121298173980) (lf 4362592303) (lf 4362592303)) (node (lf 123710025097375) (lf 8265105225299742343240) (lf 123710025097375) (lf 123710025097375)) (node (lf 17114833147) (lf 122055723565076) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1597573) (lf 141304224719069) (lf 990876586591420442) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 774704907143184412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8657575969) (lf 7379472334386467536924) (lf 8657575969) (lf 8657575969)) (node (lf 53332555800609) (lf 8265105231896812109908) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 3288604685) (lf 9482770506747171569856) (lf 11811881008) (lf 3288604685)) (node (lf 1417261) (lf 878307491996762156) (lf 1417261) (lf 1417261)) (node (lf 745551) (lf 1116978477548830748) (lf 745551) (lf 745551)) (node (lf 62129454243941) (lf 98417297096740) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 828750302635278484) (lf 3260715) (lf 1153043558988234840) (lf 828750302635278484)) (node (lf 97318524526761) (lf 1116999922857476160) (lf 97318524526761) (lf 97318524526761)) (node (lf 134155184283858) (lf 837764096207568940) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104127590605) (lf 990876586591076364) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88521357615247) (lf 3408231) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711688377) (lf 138551552344176) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 9298023806540972556346) (lf 53332555767837) (lf 53332555767837)) (node (lf 8121131061) (lf 96766553096206) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 565253) (lf 141304358985967) (lf 90170691190816) (lf 565253)) (node (lf 125905692565637) (lf 1026927927893983260) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 7084360458003596869660) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 9298276029010826690656) (lf 15504023779) (lf 15504023779))) (node (node (lf 29139004497941) (lf 3227913) (lf 14764703812) (lf 29139004497941)) (node (lf 7315234853) (lf 954870335063883822) (lf 7315234853) (lf 7315234853)) (node (lf 1925315) (lf 9298167906335885885470) (lf 1925315) (lf 1925315)) (node (lf 66528037642313) (lf 16577511494) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10404369013426501148690) (lf 3350935) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1466515) (lf 1135017070347386952) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 8265105209906579554348) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 110621361578709332567834702) (lf 11006148620) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8191210140627843104918) (lf 3441009) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 137451504287898) (lf 7379508360984463310872) (lf 137451504287898) (lf 137451504287898)) (node (lf 123709890863261) (lf 1035930176393625658) (lf 123709890863261) (lf 123709890863261)) (node (lf 16443416757) (lf 990869989521817614) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355901063) (lf 70927023841393) (lf 1062937480238137376) (lf 13355901063)) (node (lf 11745419427) (lf 1008913529518686238) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 9298023790048298139676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598382910851810972958756) (lf 417804) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 99516071190661) (lf 3178773) (lf 122059079008326) (lf 99516071190661)) (node (lf 97318524477583) (lf 1026919680415924276) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731143) (lf 9297996775047603634216) (lf 7449731143) (lf 7449731143)) (node (lf 136904835670185) (lf 135805658841176) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 15944730714125) (lf 3342663) (lf 15944730714125) (lf 15944730714125)) (node (lf 93696104730989123072213014) (lf 1117010364661170262) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 48933972287513) (lf 9372080991117006307372) (lf 48933972287513) (lf 48933972287513)) (node (lf 62129856946225) (lf 720908) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6510092321) (lf 3219847) (lf 6510092321) (lf 6510092321)) (node (lf 8389140509) (lf 9150539907251877609496) (lf 8389140509) (lf 8389140509)) (node (lf 69825498701855) (lf 9371954901322555981888) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956283625) (lf 792714904183635988) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 9961593105864873598982) (lf 70926621089857) (lf 127554355527716) (lf 9961593105864873598982)) (node (lf 101716705222821) (lf 963877533915988008) (lf 101716705222821) (lf 101716705222821)) (node (lf 57730333745223) (lf 9371909845535072895004) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029808365639) (lf 806232304564568090) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10268893319) (lf 3359007) (lf 122060555403356) (lf 10268893319)) (node (lf 3288719405) (lf 107214866874426) (lf 3288719405) (lf 3288719405)) (node (lf 14295916691) (lf 9150611973642008690728) (lf 14295916691) (lf 14295916691)) (node (lf 1941613) (lf 1152999578522468364) (lf 1941613) (lf 1941613))) (node (node (lf 88521223397525) (lf 3178845) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515577) (lf 1035953271707844708) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 864790092018352180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056437) (lf 1071984262045827084) (lf 2056437) (lf 2056437))) (node (node (lf 1008911880453062808) (lf 878307490654584856) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341883) (lf 9371657643955939688476) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612319) (lf 8412724213885960978504) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816747) (lf 140747421515796) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1597575) (lf 1153060609606975724) (lf 120956614574106) (lf 1597575)) (node (lf 99517145063587) (lf 878300893853155356) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744817) (lf 774704905331245084) (lf 141300197744817) (lf 141300197744817)) (node (lf 12987084341976450662432) (lf 1135023662652325972) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 1812111379) (lf 3162371) (lf 129754184122416) (lf 1812111379)) (node (lf 7315267629) (lf 1008913530458210348) (lf 7315267629) (lf 7315267629)) (node (lf 876635) (lf 9372062967922403770396) (lf 876635) (lf 876635)) (node (lf 66528037642343) (lf 135801497747504) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 101165808427158) (lf 3440943) (lf 101165808427158) (lf 101165808427158)) (node (lf 864788446912544936) (lf 954873081494143048) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098999269653364884) (lf 864785693971841068) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135037413930598604) (lf 738678302235164684) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 122606352326807) (lf 3309929) (lf 122606352326807) (lf 122606352326807)) (node (lf 9150449853405299277976) (lf 1135043458626453624) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105180088500219139439820828) (lf 900822187572265018) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 7852564565) (lf 9530015758) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2483200005) (lf 141304358887615) (lf 10737975328) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 1116978478823964700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 9371756723147742019612) (lf 1728707) (lf 1728707)) (node (lf 15772442787) (lf 1117018059967430756) (lf 15772442787) (lf 15772442787))) (node (node (lf 83417800140907063963435012) (lf 3195149) (lf 15972810820) (lf 83417800140907063963435012)) (node (lf 11812577444) (lf 1026927929101942830) (lf 11812577444) (lf 11812577444)) (node (lf 8634058124478226382986) (lf 7379472340983537303592) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 108807456308923179341512744) (lf 14899634270) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 102814874558611) (lf 3547567) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557072917) (lf 1026937272601968724) (lf 3557072917) (lf 3557072917)) (node (lf 48934106603593) (lf 9298167914032467279916) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203773485231) (lf 891809487940616204) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1318945) (lf 3359091) (lf 1318945) (lf 1318945)) (node (lf 8389140539) (lf 8265006119719660945432) (lf 8389140539) (lf 8389140539)) (node (lf 139103053717661) (lf 9298276008120105762874) (lf 139103053717661) (lf 139103053717661)) (node (lf 974935) (lf 84672327663636) (lf 974935) (lf 974935)))) (node (node (node (lf 335897) (lf 70927023808609) (lf 96768029491236) (lf 335897)) (node (lf 15503515783) (lf 107212987826206) (lf 15503515783) (lf 15503515783)) (node (lf 127007083520135) (lf 8486403079600620503068) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307497681061) (lf 16576610316) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7822122132367603810436) (lf 3293461) (lf 140750776959046) (lf 7822122132367603810436)) (node (lf 131403519221903) (lf 1116999922052169780) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 8412616109902717845544) (lf 7449731087) (lf 7449731087)) (node (lf 1117020816129196200) (lf 1112518865902731368) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 51129237069837) (lf 3260747) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515671) (lf 1026943869671735392) (lf 1515671) (lf 1515671)) (node (lf 66526963769369) (lf 900815590502498350) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926084186217) (lf 15838576652) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 123705863954589) (lf 3441023) (lf 123705863954589) (lf 123705863954589)) (node (lf 8388976669) (lf 9298167903037351002136) (lf 8388976669) (lf 8388976669)) (node (lf 105784551419033653416149022) (lf 1144019866925006912) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445854497302812360888) (lf 990873288056537108) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 927828394254614662) (lf 141304359002361) (lf 1071946878650351652) (lf 927828394254614662)) (node (lf 828759099802173604) (lf 1026927928699289640) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5973286981) (lf 9150593952646429409308) (lf 5973286981) (lf 5973286981)) (node (lf 128108608643271) (lf 1112510064575086618) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14429708439) (lf 3178789) (lf 140752253354076) (lf 14429708439)) (node (lf 4362477615) (lf 1144021520219095098) (lf 4362477615) (lf 4362477615)) (node (lf 8043744303020015894674) (lf 1134999473396514856) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722662957) (lf 81368424022028) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 87971467575444) (lf 3162463) (lf 87971467575444) (lf 87971467575444)) (node (lf 8120639541) (lf 1117018065000661092) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 8265042163909842763828) (lf 14832853147) (lf 14832853147)) (node (lf 2056439) (lf 8117234003248553295886) (lf 2056439) (lf 2056439))) (node (node (lf 811043) (lf 963877532842246168) (lf 811043) (lf 811043)) (node (lf 12953575599) (lf 7822176177757792567324) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161194654) (lf 9371954905720602493000) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16846119099) (lf 9445732846229017837588) (lf 16846119099) (lf 16846119099)))))))
set_option maxRecDepth 524288 in
private def p39879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x496c87f8609220d496e307861521ed49660ce81a106e9495e1259120a4ab261c4d346038732047a2ffc603095e17fa929c0fb0a69479e3e1840923cd21363e1884ca4a31fd440f524f87360a1a5cec7e90f76215c399883097230cc4069838f06992c5603583b186660ec24ddc9bb162a2e744388b90a49b1e143bb851ca49701ac034924986be0d6c0de52478c4a17224b1c96309410ec620383b0a48b05747a247e18f821f82921c0692435461e3e091869527100c21648b7938a22da3f2c7c10fc9286e50d8a210792285a50dc3cb07be2a4a507ca0f00ea286a91fc2e504ba1d1a91cd23920792c4625d84b30c0248fc2fd49db9622276a5d0c865174145563e09154974321dc5d05241873a4552853c5d3214d48fe0358069080203fc0d940f3804a008c0088019096603e4079523d80d601a41af835b036548ee4ee89daa47301a47cb80891e8148de3e0839b0fbd48d62b8818f026148ce0f58430a463027c098494393ae250a917c131245b452445e51878dae461a915c4f30a6d48a646389371295489e20582e4a44b057c7de522380d646d2910c2550d1d486e1ff921a948f28fc42e8a46a43f0dac08b434b8f5a0e4c198822f069505467e18eff02a23ef290ec65b0f1947963e0839b23c9485e8e9921708ea0a94837521b84a20c6c17252198f821b4c3ef52179ebe0a8c83c52158f824792909cb911742218c5b452118f0a20825ccc40d0e952d965b2887510be2e624b4c7b90f2a44fc3e98b1112d144d60b98f16924f102489a48af915e249a907c7c30fde2122906c06b03d605fa905c5b903d62e52904c33107161ec41a64b9580d6060258cc6b90d7a2cba588c9dd138d26ee4dd886d10d22c424ddcb9510ee2c62486c9bb1219481e03580690be206d289ac06b066644d2902c93b139727344e54b718f5a20825b2cb6510ba2dc2496c0751259480e12082c4a40322b44e8434f86620d3a8f8c06b066647c28ffc7ef103d47f648689bb139d47ee198838b069947e649289c8837303d420081b2836b06d41b581b8a3af103c8eb5009874e40228fbc7b1104147d63d891d8927b22bc49e51f38c6e19a2472c9cd11c947c61fe83b0a3af01ac03480ff23ad47be0598110a3db1f043d391e906ba1f7a4dfc7c10f560e443ef48e393b2238a458c8b1137e1dca8f5c92511c547a631b868e924b276449251e78ff62132494c8b112520d5a485c93b139a242a4cac9dd132947963d287de937326ec4dc51e38f0e0dd28f0c7ef0f19477e3418374a3bb0b641ba51db80d246628ecc7ef1041239e0818374915b22b447351d78bf206f28eac3330f861fec3c651d39e960aac85e4a8f951e08341058ad6951f2a841088a8ea3a30cc41a551cda39a473e15182a51e8d473683182ab1e6146668cc91cb810e023c7a051c9932a277448351c79f2247160438f36a38727744b442eb8fde212a174c2e906d20baa8e0d1bb018146fe07c811ca37b080413051bb928e23764d888dca37313cc28e51b78afe0512413c199032a052419983b30efe0dd21a4c3310691208e4138777104546d619987f5076d46ce3e087a717ad46be19983b0a2fb1f048d74a858f5e209253ccf8b01263bb2539ca79150a154c53946718f8245f2335c7c504b218f434644358eee1e1428d41218cd61de4338411982420d7c08c4431886a0d6c21851b1903222742e191af87361ea43f151ad9bae38d443b8e38a3570d6c1b48284a353376c723885b1c91469e3d98668a34b2224201884ca3470e6414351a1872a467e0f0811ea33b109420f8374a33745bc323899f92921afc454c8a9133d46667cb9197812a3bb28cac9a5128b27144a2519387260a1c8c8c3690859463e1cb87e4a31b159c8c5c94313ae25ba496c2d506ae247c4e6892c88d310f423451898f82461e1cd87e4a307460c1b5884e8a430e4c1cc81f48a3314643bd8520a30b1ddc3c28516a3071f0c29a878510910a2612a869085070a0c1ae828897af0e6c3f140f381ea03cc2fe84bb00592f565ea8bd717b614f45ee518181b214728bfc39d0fc945f61ce87e297ab2f4c5ec854117a92f4e2a3855317a545ee0348080a2f3097431b868ca2ef1e9c3ee517581fe17e420785350f0a21328b9c9d5122145c621c88bd1282111c2808071029a172a8b7c439098a191c01b8448a2db0e2c217516b918645a64d8897ca2cf10e4262864f008611228b2c7ad0f1924664548918a2c71bac25f5161808610e4224821922bf2524482c987120945762c0878ca2b7102c1ba491393ae244a8a2d145122545662c284bea2af1ba4166828ea2ab1e943f05153872a10ca8a8c52b0ee625ac8a7c9d9138125364ea894ca29b1b9c385514b9222275445e513d881e1fbc89e48c993aa23228a4c9d511d5451e476914593ae232a8a1c9a7130e23128a0c8c112032714480498b931a262a89fc4ed0a5518762cb81cf0c3944f63e185f11102213289dc4e70e9d44e63e2825506e944de20491358ff60ed241ac73310ca20d2899c4eb010944c61108231005944be1ca81e7023544b63e18743225709743495129a252390c3578cfaa2531a5c34e8cfca24f1a5c34d8e0c9c5b09543464e298d2e18d432a4e279c5a389c34f8e289c5b1aac34c8e2ca24b03e429a512384fa09d41ba51218c6a19e288fc21d045600b23e6c7b90f99) (ReplayFast.packedGroup 6 0x25962be8964a4eb01a493a52f38a4a1284229895b13ae253a978c4a3095e1712977c069032e46dc0f9801b015a1074211807d25db0b5c1ba49b3930e26ca975c82b0e75497e27485790c4a497a974c4eb25cf0b7c3a552e5808a08fa971c41d05ba0c9a970c6e50e7547268e4826ea5bf1124966d1950e1522ee49b88baa59720342d1514f86ae1dcc8a7892a8107020c96284d52511091613d8374847b091400a823c810301a402982e101014a6e3d68824a5170e2c1ca80dc9333069c1ba49658af61e32091c96509aa135c88240838246020c04a92cc8107134c03489a7034601fc02880530106048c94589990c4e048c26992cb09ae3b248878ecb24c61d84885929b0c4e498c0fa884110720dd49568521073a20943bc87ad22561b6a945c4d3034649ec94592caa5bb0e541c580e2934f02644d35281a5ba05a494052dd9e4e057480252db85224b6648c88f2a533226494c889a91db275c47652d7804e038a96ac6e10dbe18dc34952d38fae2272968c4870db94b3e43a88eaa59b3d7c3b18f62a597436c3ab90dc905f01a42c281ad105d22fe4eb88bea59308b414152c7887e12fa939c06b24e544de1999136a5872c2458e885f162d25f64be89b1128d40b6280804501c520be41781449e3340b47b581611e3140b60ae8175205949d60cb9274a56b1fe44264d05901a1c32681cd0319de217c6824911a56a2442941c0e30305465e41f82e30e99401e94b85c89e2f4af408b43b58666101c1da4f0b9e1605a40a9816d1e2d3c2e803817502c23c2a803cf2902ba401a8bfc7c122fd353e3c186f30d1e1d424e6c33307690ece19983b282474a2426c8123232d2666034807f00a2189c41e92b10bfe160429bc7c70a6d23e64e689988247048c94484d511f2068c96248f9a512048c945806909aa353c94188f921ee05d47ad48f9829a23e47ac816102e63c4c9398f0091f305340ae816f02ea23e2941c14d00d24a0c7ad815d02de408493a8feea507053417884d30c4a15e493d92a124ff07cc0f883950859353e94484d5258a4b1c94481232506353c14d806909a61264248809500fe020c7ac801b05922034386927f13463c4c4ea8585029624441d082909a9f1354962928b09a618942bc927b0c024b1c14d806905e2134c04a807f01063d8c00f873f10120b0c25f8d4f0b82307a941d28909aa4b14944928b25861054208812309a602547b180690c4e20f495885ff0b0a1f1c03f808303ea07cc029805105c64a0c0c152c7812a3d7a961c4d525864b1604a8f5aa5871054269927b258302547b1528b89ae49be04a8f609a3f13cc3c64ca58fb60dd24e0c9c10ee5278e07a840b036523e680f92731fd923ae1d3902891b3007411f482f803601fa1fdc499092e0e9c0c9cd1f0269048e94484d525864a2426c89a70246025c7764123934e4b0446c89a7093212441598123030e06b40c9880d11d5064e04b8f5882474a2426b88d909b2269c96382b300d24a1420984d505e2134c95782e30586048c21888231a46202440690fe8247214c41e8c1f030206140918585015249bc302814b06660ecc3c287e70a6e03a41af842b194a34941fd87bb105e064c4f1898d11f14a160b4816d1eb1269e04a8f2691b34a244d388d89a3f001c14949a789b24b149458623134e4b0494586231a3e269a940c1531e25236694488d909b24a2c96289a71a3e4b02475c70d1346275447592849a3f0acc20982f10862347a4d3c0690932124482890551e4e0acc404870d134e261c46292c9029a05740b7900525023f12964c49100e200f481f48d991b24144960c0971ebd236694484d925162364962528b89aa4b0a46cd2890566124424c88d90e1a4b044d189d511d6134c93d8187035a4a2c942c497012e3c4c0a99284a5173c9c802815d25154b0626b92c0a58f025c7b048d991b24a22960d2c11ec1236626c88d9258b3bb404b8f8a91b3200c26a88d925873d6c04b904c91b3135c17884d3258623647b052c389ae0bc426988d92583025c82948d9907a236295fc6170b3d236644c8893072e10ac0d882e30c0212e43a648b5916a275c46c52bd86d610aa8d0c0f523414aee12882e6a573226444983970855236e4e288daa56f23ac95ac9d512814ace1ce8374a48f15e4923522b8f8e48aa958c1a324c94abe0348082a55b498c1ba87db11394aae12092a9868a0dd24b2d0dd09b6435a471c8e312c9347e1618d1ea54f18542ce52a582fa1712951cf5301163e9a932c62724c94a864238600a53f1de43c18824a53b20f43a6529b9132180444d87f325331e9441252978fea0eca94ac4410f194a4e1d383e4a5230e54215527f874e49fc1f2891113aa24ba947c60b0b454a361c9842ca517125c24889a3134e27544c388eb118a04c40008070a51302547a9527f893249fa943c40d05cd4a161d38132a50704541ba878b0a6d4a060d69274926726c449948c7926e231a4bcc9d712f149fe1d38290a4fb15e4300527b8af220f43118600a4f31ebc40f527780d649d605491b6a4e702a42c28144a4e30acc386526f8f8e1f0c302526d894e128c935c7c70f8617ea934c6810e95267e01b864b04d6267c22447d98fb21e32933c339048123c64d888f0a4cb20f430052638842109c1ba5261866e0cd40165143a2861c3292fc1a30bf9497624b859ea4b7)) (q (ReplayFast.packedGroup 6 0x4f06275807ea543014402983749333135c9504967835626622bac149035624fa2b9c5730aea14444b38772a393092c8e487bca77f052c9dec4090ff60eca9ddc01d04814ec621e93b0a76f14249db53b980b20dd29dbc10b01814ed665f86b91a611c2e37287310e154ece267881b0a2a172a8acc6eb00d645628b8d3810f19453e1c7811e875b138c8b843ab87560eb48a753b18dd64bd2235c68508d54ebe46d88eea75b0a8c03853ab903245529c1c7ab270537c633a8df0a00f401c0a453a981ba1edc06f53a78fea0ed29d2c6290b9149a62759268a7471c6419453a1a45211229cfc6ef273b1bb43c6539b81ba037c9ccc7b723a14e5e11d823f0cce0d329cac8190e494e4e339874aa72325444bd538f8a4a114a9c6c2a3262b1ba40fd9314a71725943c686ef097d4dfe03484eb0dd6198c9bf5389925626029c3c6e912554cf626b933ca70b47a43a552578dd6495a9c1c3910fc14e0605584fea5cb009c11f40e7a5ca0d32070c0e7002603829bfc65d26e94df60cb8084a6f7161c3c65379a3360b7c04081a1033a49648918423064d4dde4cb89730ca94dd6267871f258f206c4098965258e1e329b9c19726314dc615e8279008a08fc01380dea6df101449f536d8dd2234a918c15724614dae37582bd0e454da648c88dea6b7130c9ad536789ca45ea9b2c50d01814d8e2848446935b1ce44d589ad122625448ab800508a94d8640a878ca6bf206438f535d8c9611229adc50d088d4d6644e889b26af1fbc428535588121fec428521d8cc248729a9c6370d194d4625184b10e454d3e03f805106e94d362798534a69723c425053498dd61c8a9a3c56b0b3d4d162988102a64315ac990534388a64d04223533d8c9611cc99e533ba67611229a0c94d12814cfe325848108914cf62248675267725044a68454a673107410082eea66f198c39153358bbe26144a953338f5e2082459c94d11654cc604f815b02614cbe23a8454a65b06640a483b3127e1e14995c777265314742e5532780ee4514147532583f60a3a991c68108c94c86304859ea2b3139c8ac5147a28e01da98fc4c9100e1d8c38648ab92c6246c455828f00920b2403e531d8ad64c6e147891b12c51976101865ca63305dc93a53178f0a14da98ac2d3051d4c4e25787ff255e4c4616d83b2a61f1414223530d840200b2985c56f02654c262148326a60f05c401c8070a30305dc8c049d78b0a275a982c50d08994c0e41e8898a5ef011497b530193661ce297fc56b11a54bf68a4856f026a002446952fb8ade4ac604f8134a54319d422a529788aa1ce493dc9b312a949d60548144a4d30b7c8bd5265a2460c9a92bc4e324d1279e2b889e6a45f044c08a8374a39f138c23351b18d061b6a32ec65d0cfa19028cdc2df232f13ac95745d98bb2234a8c1c4e500aa02128c0c0a901bd09863418260a2e31a04234513f89ca015403f512784f20ca2803c333200d448626791b09a9f131c8b8482780d6209a5e9c77f1a9d267e240899e93cf00e491749698a8225a24eec481233520d61f9883493b313ac8cb49d789ce49924eac4eb2561271627392a08f7b1ef492b49c38532473a4e0c7b7230126c63e191829353157c5e949918f7a448233dc7bd0cf519e63de8678888f10e4223444b8872112a226c4390899112621c84488a571efc295498d8f7e44fa3e8c7b90fa11f563dc87d48f9f1ee43e747d38f721f4a419c7bb106520c63dd883088af10ec22b4455887611524c3c699224d0d0e195834288a710ec229497f82ee49d249fc333252d20be274882e926f139c93d4921927e2482487c93f121d23a649f88e8915724dc455491b926e246a47ac93711e9234649b88d09257275c49548a193ae22822bbc98d0aed02964c680a492cf26344b3497593b22702452c9d9114925ce4ec8990923b277448e48f793ba23da4b8c98713cd24d64c3893492c326c44b948a3938a228a4afc9c512e125464e2895091a72754469489f93aa227a4aec9d51351256e4ea897e8ee7270c3b9457792ea15da250c95f094125664ae84a09257256c25048d592c21282469c95909410d5e4958356814b235405248a591a60292006c8a500192286450800c915722ac00648a7914e0032451c8a30019227e44f800c836b01ac03481b4a5bf10e42408647006e131496f52418f8249025cec3f9173948863e29220a4a713ec92942eb8f860baa90cc39b243147b636291eca3d31f148f451a58f8646928dbc06b236d45d63e19174a2ef1f048bb518f8f82463a5ebc7c117ad45e63e2917885131f14144414780d6051a0a1c06b028505260358148829701ac0a5516f890245ba236c43d08d9119621e846480fb01a403e513380d244ca042c069010921263e18848876f0ccc1db48518f862142425c7c310950516035814489ff10fc27f47e38f821f8a3efc7c10fbd1f763e087dc909f1f0c42740b1866e02c21a6c33106991a3e3e2868ea2571f1489546938f8a1a4a345c7c50d1538b63e28e2c8d1b1f1434646918f8a1a42235c43d08d5119e21e84668c8311043204205866a081203fc06900fd44963e391248a671f1c299453b8f8e14ea29ac7c70a6914e63e38538810313ac04051b38da646ca4d7c73b0bc226bc4c2c9b1130948be0ab809f245e01c297cc68904c14bde1ba8115068a037297ac4e3097d) (q (ReplayFast.packedGroup 6 0x23544788919026a001ca40445388f20134292933508a553d68a4917302660a34a14c187285153ce263803d088d115602684548b3b111c4be859ca9e30ffc17354ef80fe07d4028805324c553b607f8534a9d7198c39054e9832e44faa73c1a3227d53961648294a84315e43119420a8bb0df4a2e54e381e22632a70c37f0fa111ae02c846aa773015c9dc54df90561cda96bc04525ae090aa6ec26f23fb47f43e9451189da1442a6dc40329a5536620081b706be10baa6bd0f108fe42f297ac43d25e92e9e084833f174d535602a84e508cd4c8e2719322a9a70e5421754d181f214daa67c36b06b6047aa66c20d04220fa29ddc00f2775532e1ca921fa43e10ba8fcd1f9068553260a48145080e0ecaa63c04501c6531601382409f771364a484fa38b621ebc40e4f938be2103c4274f8f9f463e3c7c986471f293e8e7d1864b0c9e3eea7d1cfa30c923e82a61c3d307b20f1c6b554c185523bd2684c0871f0d30566848d0b18220ee460a4d0b9a120ef41e18d0aa95752ac672869f19c152fe15e9456a97b13147af4cad831e0e9c65654bb898e3a9a916c09f007204d49168070a5a71a043a582e500aa14d42364d09982634241e78d129a33205c9694d11a976348c68883b91a3152eea5d8d13078a342aa5dc3bf07a23422a5cc47f08f242b2a5bd0d3296b11d485a54b381e225a2388c47f08f242c2384c709092a1c42711ce5d011639b25edd22900e12f664828214979b196c4b24bc581f600b24cfc439133d2f0e7af909f01163ec22b0c2b1056a418a2aec08f1f3d153e7ae84c7217515360478fae8a97152c2a6854f178a151c5e6454f8a9e15246fd454d8a9637bc5e1855f1be5152e2a5854d17b2156c5ed454d8ac21574711454b8a8a152c2a68bdca94b013c26c80769b470f741e18da2a9475294a5154b18972129c38f53f98f2e4fe2a57c9cb136d52b63538c8ea9571ae43518e0aa9531a8435b86bb19f5529e25c84af1c371f143e187469c33015c2344e17808a0372658c47b0906434a5eacd9f18c2049c65849a997aa26a470b85490a86386a70bce190aaa388a4d4c5591352153c70b5411808a038406f833128215296a5294a70d761ab467b54a7a94a33f435a8e3ea94b1adc35e86b119e9528ea5194a51c061acc70654a58d5e1ae470254a399c633943558cde8b9b013c22a45c78b8e129c2e654a18fea516aa4fd1690b4d4f2e0d693cb003e01faa4ec149289a05122f0c82b0bc1526e48c8290a9331ba4266875505561cec03888c71369525e1cc8284a28713348a18070a92b05e48db54938a4a52460278452a91f16140cd85fca5f74bec06383c50b494cc62b79330a91b141c990548b92fa1692a44c8bd00e1521e08a842303ed52162f086e92711167e223897d0b3d520e1ae811ca65b4cb40a254818dce0a4aa3fc04d08a551f601b847f26c51ca63bb87e08e431c842548728a8f70974346547986de1a3a8d2c7ef0bd24692a3bc585028d4986016926104ae0dd2485c90b0835456e3c3877f04ba456a3f8c7f10fe612faa3ac3f9106151ce007801d048551c617181a1255d51be166829097af226c44c87a517ad51b63cb87d2a8d70ff44e6546983d610baa33c1bd26cf01549b354658f2a156408892010fa1518e2a987d0a8c31ec45c8545f81d61564a2ec0bb0221516e09d83b4a8b351646728ce10d32337aa2cd4590d661a9c70054599c161a7470254578dd61c92a2ac7ef10994a3e2b5928ea8a715e4a28c4e7097d44ee41e913a8d7f1afc4548954a89f103c42853efa7de49d2a22c26f288a1952a26c407127d512e0d181f4a5df05e4977541b8af2506aa24c4b90e45511e0bc857f0b8951164b98908a88712e42e2544180a24672a1fc3b3029550f62bf8148a87712848b4859ca87305dc0cd9274a6e3198c9b854378f821b6a9cec7290e461fc49ce543584f20af41945433854607ec03888a3118150c627481a300fd4f2e27493caa85f068c0f9542d903218a42e4942b89721c7aa14c2c9255d22860fd88a0a84f0434060542588520ca2a11c8a506ad508640c85c2a83f24fc0a5541d83f6085aa0dc4e90bf950660d1919aa82f188c2e454158b0a06eaa09c6eb0e9949ce0d69272a8071ed4a015411814e0dd2980d30111a94d2e9a58134a7930b249e4515fa2be085aa07c02d019a090a95fc0370986141423f92bf12fa111aa06c26306454e1e26b9386a8174d042245409a5da06be0d7807ea80f13a403f540592a22562a01c23523a15006373892aa7ff1b9c14f828ea7fb1b9c147534789864d1c22353fb898614349ad934792fa4d1a9fcc37f0f9d4fde4888448a76f027c02093b727be235c249914902614fd62628446a7e7256c4bb47fb8b9217143d787f10f1910263fd840910954fc62088326a7df101c0a4535b80824d6a9f6c2d3264d4f2e0d6858500fe4abc25f801b05b64f2c0a552bf8a0a4afa9f5d1731a9d4fa64638070a7cf03fc29c518b888e462c2b153e58ae24f8e26d88d2a5db01fc976917aa7c30e3c1a653df8a124edc8dd8446a7bb4e8403853db880a0eca9ecca710d662cd29ebc2e105c60dd29eac513273d4f4e0d781b106e94bb620592eca7a313ec29b53478c1a4d1a9e7c17b015205229e6c4bf02924f2e3fe83b2a793061c04253c7815614b427f53c5844e00b29e1c6e9051d) (ReplayFast.packedGroup 6 0x44011823f154201ac8da8af10aa22c2c41a83c115ad154603591b515e20eec55041b581e612f4255871f01e60af49118af1036a2c2c0dc8b7d106a2b5c1e18a352416154440c8429172920d61c5831e8aa32de403592cf16bd0c7e3d891d0837322341cb9154836b03cc15e922315e20ee456b87b12aa22df41dc83bd15ae28d4a9b834f28c2036c5018559167d062607984bd09561c8c07984bd095601ac18e8b0b0e3e552c8da8ad707722bc2079c55103122a3c58580f3038a074452c8a0301ea180a079cb5105e22c542a88189063e2b5c5478b0b06f22c9c18b81b9157a2de452c83ef036a03cc2e78b850f762194aad8834964f008c0088243164e3c7a0dcc317157a01d40dc9572964f008c0088aa104862c9a5a8c5512472490c5bc4b15840e2c545ba40f380d601a40da91d7081e481c5a881b316be03cc824854914052dd61628aa0962b154415182a500d23cb40468ef4951f01a490d8abd23e22bc4547831d05850c7e034831f1616486c8f88abd15e2552c547c28b154129f6069811a863f552c18f8aa093c7034c0bf431f87aa0eec5c0922315e106262a88a7d14b22a3c0c4831f1616278c5c08069077e2bc4aa28abd00ea29e24f1d22315e255aca3089e2951f15445474a7d8aa206240118011063e2c2c53e9202951f06240118011240529f691e8b1515e255ac07a811b01a6278e1de8a34863f29f40358023002201a4162824105860c6455e831f14b210040d980f52ae10c7e8f88af100ea06e40e181c70382278c50141b980d601a41d38f82831329f40358023002201a411f956b063e06240dc8a5883132a840358069151e2dd478f8eeb03123c32547caa1151e0a8c79681c70382278e5af8a3501a6483218fcaa12ac20044011823f239a55ac585831f1f2a278c52c81c505463cb61528f2c93c701ac03489e29f2b2a840088023047e55d45bac069164e02241558f94964f0aac81c4551a2fa2df42a8839d073655aa2a8d17d16fa2dd455091db2a6e53045af8019096655b42a894fb04f21b5c3668b2708d2485aa7dc32923b545f65ba953729822d7c011801100d2157c2a3855314062d4459f80f929f6090c8be8a7d151e471a8bed4c116be476c5ba95370abe280c2a38b510aa62cfc07c94fb15ae2a841cc956d079a2c2a5bacb75058915463f187a9167e123c2a88b2696eb476ca9b94c116be008c0088b7516fa45f453e824127061eac2148b0b064e551402f8af114060ef45c88a34a2fb09e48be848f164d2dd68ed9537097a008c00884b30ab6157c2a38553164e280c5a88b3f01f248aca7d845b04822dd418b8279157a2de43a5869f0e62442a8bec55b0aa22df48be8b3eaafb407c0ab8fecaaf7157ca70c79729c155d679b82a51ebd55b655094c116be01ac2148b7923e22bc41e488eb170221d48aa8b7ca9835304ab681eb03ca28d452c91db06322af48f8957515e155e62dc8822aaef1e943ee557580ea049c774c06b00d23424774556daada5304585954b15ae0ee4ab9caf124460f445c0556da98229f416183272ada55c602f8a02aadb2c2c0f48a352a8a0ef4578554580d65512a60c02300222a84ab094c1047e55ac8e681ed0651530655080692ada2964ab881eb2436530451a5571a3b60c945858b79154255840df806904a255d45c2957716ea55cc177872b2ae20de41c2838315ae2df450186cd0f5619c2abbc4bd096601a4339874705de55ce2029572aaeb2a8458589272ae70eec578556d954207940ef956d161555c603583f310ca106c49c923b10621f9c3f689cd15e155be206884eaadb0f4c51a54c1957a01b403a94c0aad7280c02f8a7caad310144e6524386060c541899242aacf10143a6556580460044ab1d38323120902ab0c2f706120c1c921cabd1616490c53e555f8f4a4762aaed17322920a44146849f000e04d2aadc9e5127a106a8a0d141043155661b782eea4271fb44194b6596ca484aaa9c7ab2aa5555e200842e92170e04485826eaaab0e441a6555387221f8aaa8c3910f564742aa7c9331185553625e84ab057a1c92aa5c4bd09560e3411482c523a21ed43d8871eaa930b2419355478f6e036c8fd5545880a46baa9ec06b2a79550e3c2884aaa7b05fc0f4953caa830a9c038553f85561334038553d8306034c25d84ab071e0d34a3087b70b8554ee3d8834caa7325144ac553780d254d67ab80871f5154ce21e843f29a154c61cb888715253c5e1ca81e71e2d54be3d48670931321040d2860091a323444c4552d86de0b9aa95c2b11ea154a61398685237953d62b783a72a16001ca7a5527835602a49e6449d882a1272a37c6e928dd54960c392aeaa470e3c1a45521840a00b2a8fc04f13314bf61d386e925f954762838562aa370b7c9b3551981524c642c391b72a2f4ea428b80de9b97219c6e548d9801e2362a8ac01d0cd611a2a89c4d708a926d648d89b4aa2318dc34548b580ce22d405f48b39166019a24ec80b07c9126e24d8009093a542c1d3950f91e6543648c8292aa170e9c0b08134aa1302b40ca8144aa0f0e341a4550580aa0eb2a6fc6e929bd540e333865f0f1926be03f917b030e0b244d7550183be44faa24c4a7289153fe1bf8342a9fb20343729142a9f70e3c06c811c8cf718d433d530f88fe4c3aa7cc6eb099e514c95a84bea9ef1b9c15483a70942)))) (q (q (ReplayFast.packedGroup 6 0x80c32052718dce49c2b10c02b040612fc3f886f4ac3f1404a63518b8a46462aa0bc579282d5876340846cac371b943865619804e03929bbc63526ee19e2b0bc3131625585621e8484ac2701049ad93f50a1243aaaf0d5e122cd58460fd9608abeb57d479b560f835a44fab06c0cd0059042e08595fea7bf027c0a793deac17145c071552d86d654b2b04c64f1701581e2b88b26a5b74b6c09742af8086193c15792ccac0b0cc419a8240ac0715c4aea55078452541ab00c94d0e8957fe020850923154d76021935cabc70da40db5157859257e2664c29f2bc6455c32181f9058608fa17ac30505ea3322afec0f506e957ee8b38949123257e637382a5264957de4b3923eabeb459c02195e18c9e57844a455f38dca4b32af8c56f02c253daaf7c56f2ba957b620282e6abd7009c11d55e985c6460a81cc06902f648fc05480e5034e06ac81c55a989ca56a2af0c2af24aa1b9caf095e2a6cb055401b8109013e4d92af3c2b31a09560e27481ad2b06052aaf2d2530059578e14f914cabc32464482941d05fa4c92aefc47521b509161398244abbb02b40a555db8afe172aaecc6832379177e0c685710bbd575e23f90f2abab054ca7b55d3909e105cae755d188fe43b2ae7c82b1bbd57362bf8146ab973c9c04c8f40aae31614ab847fb8ff612fa911d13f24464d9aae4c2c926cd571e240847521b157167ae84731ea5542e375950aaa4f15fca9353cf8afe4f3aae1c16902de3f12ae0c2db255e100419253c584724f12adfc23d24120ca2972c01325c956f613b8345047956ee0b48175209556e60c29571030156ce263803d02be56ccadbd16b00e106be02881aeab6b024c74555b38ade057c2d155b1a266006c0a555af894e12e439255ad80a64bb2ad5c055227e067497655a98f8a1f1c02a846cab4f065c0a34e75857a198c13c9437047a0cc473a55a582ea05bc7e355a389e6145a995c19712fe15fc0bc91b7028e006c0579331076624fc99555a182de1424914c0712452111aa60c4c7007a05741d394c100e14cc616d81a100f94ade9ad92b7266139d69a88e7505ae0b6c9a78ed1884609f41944e75a2f64abc19180510342448a739ce750a1a14147394e759cea142476840fd85be55fca3886eb09d61d3407e83250f0e10a4426559fa6b648a4983559d8c9607ec5c0559b8f8a11b29e1c1fb27854e2e267938aab33133c38f84b90b85545e2519516ab2f135ca3f4575815215d493a55958ae2234aac9c47f090243ba9f1c56b0dd24f8aa71c04d29c556462b7856b2041563e2b8818d0265563619b83330291562e03f81a725d92476483891d05a956260ba8070ab0f13a40d6807eaa9f01c4aa783e0ab0b05e40cb91b72b07006c03f537b8b124deaa93c069247e05eca93558183322c4497b557f89d2068c9575575802e00ac11d55738a6e1812ab8c0a902951c9e25184b10e4d55b61fe893eaad712b401655658f6a4742ab0c7770f0619b29a7d259269d03f616f84eb0dd64ba4934874d06460c9495780fd081e0e4c89c55198f8e03fc1ba54378f8a50daa85c68125d14bae26d92eaa9fb108c19454df8f5a19b2a61c0f502354c3607d930c9703010c5c054b782ee546297ec16125f952d615d94fca86700eca1953df80824f7a229c4d508a552ae26d94de9a17530c685522d82ae48b2a16c4cf285951961c49464a8bf0df4a2f533d80864cf29dbc14f276d47c626191f096fb13645be54a98ade542a4c4d1772ac9126e3138988831321a40c4400b8016126aa49c4d929254c3e01b930ea8d352e4a5b546388f252d2388c4830e214e3ea5494aaa68b0e2ca34533f8f2a518a99bc035267d015e02b9344865f0af499b40a5865e0292452c32f11494c1602093048c7f18fc9c74b3f88022cfa578c53d15e12a8634b8aa08b9b13642e6521387ee484aa7fc79729fd52f626394bca8db0dfca36547189d651c2983c4cb260d275e0cd89d68f7b1a743de52cd898a4b34224555b89d206c42068084aa8b222c920553d81f248aa32ec6f10cb9494e3e39252a4331e9c90c551789621c92a7dc6e90525039e073823ca9c711cc4cc54c1918a5246374950ca873206426785c8a81b15fc0bc85c8a7f70ffc176538f8ffa1bd29a5c2a326354c8630585e0a61b03e42979516a603141423894f2a59f1ed43344b9997321d1a954c199083a07ca94ac6370d9238b293bc6250b89490e08280c4801b2374006523f82f649da91ec16727f548e61648076a447102c17352178cc608fa906c39d0fc1482e27084bea40f240448a520389b64c028f8c505264145f6065802ca2bf16ac25f503996224aa27cad3830dc13e0e20393cc9e5b15ac2d14f1f887e4a52786c0bd176d3bd63d487dc9dd70b24a064b95887615ac26a88d2970b1614a1c4b81a2be11225bec47529212de60a3814b015206125bac4f30a652d7e2b593e296a311ec4cc4b3f83c2534a3a7c4e109ce1a2a3a4c74f09621d22593c3a70dd24d2a58ac0a902852c4621e805926191d1626a938e8e7f1cfc3a284be961701ac7854af18baa538a56bc7b701b24f8255ec0d32a792a86126873113212a3e25d84b3162207843004a598f261acc51ac3870f9d1f561c386b90fa9280e39588308aa312f42598069247e0ba20dac0ff037906263c886b90f9d03ce8ed80f3097a12ac0c481b50e4e) (q (ReplayFast.packedGroup 6 0x193c8b389491282495448c894d2a93544c38595f8a553021c3148429007a131c13c832705925a246848179255207cc177819b04ba3eb436e864308923ea4b238940851f021c21484c70dce599c7c8864f22ce07ec4a48b811232098caa4828eaccf021cb4f96851f4e1a043738e6d1cd618a42148d19007a131c32e827912ca4b8c19382c905b25a2468481792a124ab41ba88030fb6599cb25569f810e18a4214803d098e3ecc37296851f4e5a547c8864f22ce592c4a488031232227436b9157064d5a560438279064e0b24b448d091dd215fc0bc92a903ee5424177835d023a01140548b10ad130e9c0ae955d29115a162278486acb3096c9304593807a131c4a588c700e2250421c86e526ca164cb25564f80aa119ab0fc03d0b861724280814d2451576e0bd95da826f5a5484f9695026e425a5edc4c7007a1124a7986432c3d04deb4a8137098e00f421c847f17b6417c15c9167012625244a0894b207a24644a688c72c9e5a147ea965900aa4244b22909b2cff455cabf5659acfe50c4850909b0dca5a225edc47f2d2a04dc263803d17b63f54a3e80931282252c81e894d118e593c1559684ac9f139427490912c8a426a5edc13705565a547518ea1026e131c01e8093207a593c00d805100a6015484896592136068c5c2957f20225a7c84c915102be2f6ab4fc17d0c4a4bdc1ff81f2ac9f011423f8ea31d42131c01e943121365964848913f034206740cb964f20220d1408a969f1296231cb4d569f9d463a84263803d22de1124a79909d0c86140412294c6acb311fc26384392c8a13544a7894322a242644bf965920215a76263803d2b414e86038864327415a6e0ae8070ad33231cb4bc16f00e15a5604a8136ad2741443279036ac1b170c2e384a52c193cb63068f2cad230e849e7568f874e5572b46c62524f95a2e0bd9272ad132d7c9f2909912fe4042b42c071260e5a12b43d677128115ce2b78572ad0b055c84c9683ab0a4042b40d59f1fa959fe275915722f559f67f793e51f7d57360bc95ccacf705f42e3567982f215fcad3567789aa5652b3ac093209d57d6afa910aace7259c8c156718eae1d84885566f8882080c016566d8662038ab15c64f0c8e41daafac47321b9579e3598c86abc315fc0a555cb8f5a19ba471c9db1061144608888e30a21526e1c58374a8df190c370536388fe407298fd01d08e2406a901c46f28d201541d69592855f15c490141fda6ce09749114137826e11fc7ab4137855e04dcae594bd1ebe3d047898f610dca3d5c14f82cd263e3d6498787570dca07f298fc97f02f215fc78095a7256e0e84664d49b12910abe09b95cb1ebe3d0478981971eae0abc7ac9151128225344a492550dce0a7c98f8f6313ae3d6cb228f5300aa4f02157c1970a52006c9e041ff8a0a522c8a84137ab9652f47af8f411eae04dc007802f2bc23cdc02281ff1e0251f44a0894d286244fc7ad96451ea507fe0d18f5b0ae2061c7ab80451e0251f404f89412292149a09bcf571e823d7ca5e95cb087204dc7b08757055e44fc7a98cc91eb607fc7ac9195a2a215bc8ca4cc99eae10e42b885251256253cacb41ffa27e3d4c27486252afe0b240ff42af9ebe3d0409b8f610dca1d5c1578f371cba3964a5e95cb087206840d1819d1eb615c426d959512c6268c4a0891b22de3d741228cc8a56f01049b14937821a056c06041379e823d7ca5e95f51eae3d047af94bd08724adc89f86e7026e3d642b7930f1282020c469413789d64adc03f80512b9644fc24394711e823d7ca5e89371eb615c409b49379ebe3d0414f89371ec61d8c1618d2ea7ff02ac28b49c58c4a15e44e252b789d63d5c72e8e591e823d7ca5e95cb030e06840d1819d1eb615c404081371eb24adc3048f01261e114c4a38f5322d20154b1591f124a6053497b41379eb63d5c21c86e7026e012402a8f5309aa4bca09bce5d1cb213ac0408f5700d245ec16481371ea610f4b159253005a07e49ff8915128a51f4780817d25ed46569b289408c9b0e9ca37452782b204c21d5c4e9034602120ffc4d724be15e429186012b2e20a44aa89b325c107f68ca95e6826f51c472e84eb1cb202049a78377006e395c72d8439286201fc8bd8f5b030e065c16484d50dce0a7c78985712b2a500498d89631282253c00381ff03fa23d4224947f026e193429383aaacd71d0c36d55ff821a57fab34c6e72599599e32186daaccb0d1407056638c960a845c05661a5ee0d14a62565f8f8e1f0c2ff565d810251c4275833107164d3ab2dc22901c159662b89400926f068c49b565786ea09143ec86daacab0e9c609565391060baa294c19729290eae29483aaaca32b5c1a687b10b8d593e034843d09ca4d9c89f81a124b2498412e925308d959361ff842cac97131422491950e1d499e1f381f924cd592606e8fc4ac8f2534b22c04d0e89590e28093f4ac83105482a563f800a019ab1ec09f02b20302b09c4c52c263fb49878feaac77043c0848feaac73009c70b53658dca135c469492b8dca135c495515189864c3a285c50b0a0645428ddd35b23764d92b1bd149295158d62928533164558ce201884eac63011481c562f85921d22a7ac16129e9042e292810aa93f527c4a3562d8ffa0edab15c46708da1a0424756298d1211b2b13c153074e563ab12c48f08d14e4e9c98454ac47) (ReplayFast.packedGroup 6 0x1c36a7394688d8b214c1478fcd04f21c3416f84eb233649a4a3895ff26ce55fc193819d03c2006c00784a909721bcc21181dd03ca14e44268749090e1f14b6a93792cba1994362878b01ba14742a585c521d51c367e6827905560a3c01e84c70e1a1d5487e90f310125a747fa897f27e2409a386c2ab007a59a4155828f007a1c3487e90f32d3a1b9c8c08ff512fe409a386cfcd04f20a3c42986431f2a0aac01e84c70dca2024b5f870d2dc2268c26d882b12ba4bac39b82c90ce64d9c96856e1a1ee3fbc4bf918120415b7640496189f2b09e4a1894e7001e00742438f95048157fe16f957f28e2386caff874cac870e7436d4fcd85560a3c37b803d1f9a0b7caa1864f22ce252448282c52c8559fe21181e12735590eb218322abff4de43c3884caa873a6c74c93789f9b0aac14795431f9a59fc147803d26ce0c64840d68520f53f36429828f007a131caf9864f2dba420483a907320e241bc307892b0a4a25fcaff8fccadbb00f4af9864f0eaa1b9414784c70872539c89f936720ea065c16484db25d626aca0085712019550e14795432dba59fe83d91671292250448c894d2cfe4414b6fd0dd2c8a43cab6ec28f09ca56a47688ec92b55550e15587552a865b72840d08120e55b762438d2eaa8700f4af9864f0eaa214c14794e7227e0684427907510563542840c625210124ae83a84c7087241bcb22900d129e15c44955081a862497c0d1857909d255fc02885370c020b6caa14e878c9e191c8404e859d0a3a1c1ba56db89ba234a383c4db0e0d5b6623f90f4acc30d6c1ae835f1d863b140a696b1008a5982b6bc0871f4d5b5636e86e1286e1a0c3f0877d06e95b4e4a388dd01915b463a9875522195b3e3da93e0a877021c7d7428f810e0a3a383c8070dca131c21c860b0ad62d7ca1d89a308861c1a147d2a9051d5b2eb568374a29b3fc4b4e90ee9bb34ee4298846c851f021c1474bdb8ab21f4a147c2ab051e00f42638bdb0c8e11244a49255229a3ed25edcbdb1f5d1c1e37287550e0d1c263af87092d963762b64c16f2d923fda7fdc1751ff55b363e18748ad9721b436156c98ebe2024384514d8ebe453200ac027002a03927fec16f02ea3ff297bc0a925ed5b1e87990fd2d464372b62d3f11f7d5b0eb449028ad831d5437296bea7e305749f856bf901205bc8a153f180e2231449a9689074e0b249f883e4ad7b51543a656bb868a4ee2b5cc6e72301586e2bf8827247d58663aa961aac131e1428e4bdb8556021c5ed51579012592a5edcbdb007a3e4432791671292241448c8f912c86455aaf9c7552be5455e7c886f722ae5686162832297b7021c5ed9581807a131cad08fa897b7021cb5c8bdb022a1b9c1478fb51f52011413c803d2b023e9c40496a32c963eac321960902fa4e0c3f082410f5258625edc6e7051e3ed47d4803d17b63e9c40496a32c963eac0be804504f2190cb0493832c720902b5cc0872d714c662bf950926315ae62438fa92d722f6a98cc17d008a4c62b5cc28f1f6a00f426395a12b0320247368e6b008a044cb5c8fb30eaa1b94a5a91431f5605340ae8f87263301ac2bf931901525602b5cc113022a09e4971868123ba48bc9dc91bca30320240ae914297b73ea401e84c72b420a3c7da8809007a131c0228bdb1f661d54372870d228626940ae89451f0e4fd4280918097b7011413c803d098e1a04373964b0c861b6c9c18bdb0482252c01388c71c2e053403856b78f821f0c44d53e9929605349f456b5ac5659a2b59c6472cd15ac60b78ff0ad5b5ab40fb428f810e0a3ab57d5890891477697191dcad5b03d40f9428f85560a3aa97c75325bd0a3e147952f09023ebaa97c28f007a131c7d786470892252c46380712d420534214880302ea3eac31485c703ee54bc44e56ab8a0a14347f556678dca00f426384392b3e14147e693f51282234c5af856f20ea2e14806564789c61a04b338e192c8e448ab08c2b92c215aa69bd814aad4f3ea42388fa6a5ff137497f56a5927e4ef444c56a3807a131cac49300ab4356847be56a18dce592aa5ac175296956264a588c72b110a3e043828e88d758fc3d686e0851f4aa4214846b051e10a401e91c72d0b193c8b38949120a24648ab83272c87098ca0e428f810e10a4235968504f20a3c214803d098e4b8c1938fab1cd639b416482d92b3e3df40ba9689008a48bc0388d09118246044a29642ad0b021cb42569fa1fa14148795685885211acb4256958cca1ec411e568584f20a3c214803d098e10e47d58fb32b3e1b947be8327059205d4b4480711a1222f45c28b5f1f59599e2718681075a1b7c70c80590fb60dd4b23c2dd107e1d22b1fc6e10dbe18dc33756098c86193c37082791f2151be9179410851f10a4043846b051e4aa623f8fa888d70a5c15c832904f2471a147c0870c5210a401e84c7051e3e448b389491296246446388bb00e205340fb810522ae4c24131963f2c110a3e235828f010e39b473586290852346401e84c70cba09e44b292e3064e1b9c16482d92d1234240bc9509255a0dd440187db28de592a235c28f010e39b47358629085200f42638fb30dca4aa47d396471f22193c8b3964b128e252c4018961118e227444c80710f9205347d481f303ee171c207810501ea140495685650a4611aab23c62908525a52954c0871f660a3c26392a91f22))) (q (ReplayFast.packedGroup 6 0xdcc37b803d0e12098c155870d1d320682386c64f2bf2481ca0e41a188de09f416b81a1227e51a2384c28f05b60b5c1b9846f0dee0aac384946909ca539cad4913f2c9e067429a877b0f1658fc3ed934e8e130b241b982af007a41f432795f9122a2404031941c86e71c2414783732336065c16f957f26ce51c404084eb007a1224386842926120c94155878104ee08b48d786e71222191c6e3964b077e3672488cec31d8a4d3a3c0c03d098e10e437396852c56403483790752d0e1122386c709051e0dcc16f93670912466c0cb9471010213ac157878112220c9c1928277045a1c348d7864711d63672488c4231d9a3b3c9a74781851e0abc1b982ab0e120b7c9b3848924d2003c00d808123361bdc01e84c702423a1c22489491296495446380710f020c9c6e38285071a0f3c6c04781829a59fcb6487808e130a3c1b982ab05be00f43848429261209e4b4295428e130a3c1b984eb05be55fca3882af2bfe1bcc42687490f8a3b349bc437386e60a3c384891126ce55fc885910522de25044a696de922300f415782ab06e61c2414786e722260b24263910b1d923b2c32396892c96409c406891121f91c261b982af0e12269413c930922251c261b982af051e0b5c4d2827922263a143848ecb1d92131c01e828f05560dcc16482d705b64d3c25196892d8e4cac8134e85934a09e414782af05560dcc8898429224e0b6c16b82c900d21bdc01e84c709ca539c89f8055032e067475f96891d093afe21e87db26b218a40f184d1073e088c1198235068a00b436d80b10cfe1e1427e86f5097d26961b982ab055e00f4889842921011e0621484230e1b3b8c772925886e71c3414783732afe4d9c1558123051e55fc01e8b5f098e10e43c08197255e128c99589a48f0300f45af84c70872440438390228e1b0a3c1b9957f26ce0aac091870d04f24c24147957f055e1e040cb92af094612bc995937321fe567c7fb4781898e10e4883870720511c36147837326ce55fc37b870d08520b1419241a18342067492c91390eea1e043e0866f0db124ae0ba815d203d1c36157907d22ce250488390df129a591487a437386e60a3c164803d05562d7c15786f7098e10e43868ec31d8a24ac7ca891113492d7e37286470ea64b324d2d101228643e2495c6e5007a131cb44952f20451c36372803d2da24b34323910c86e70dcc13c828f05ae1b941558b5f12561c3438489a51d7e1f143e084870dbd3afe147819705b60b5c01e84c708723afc25184af2656460419b833302954606147937305b60b5c01e84c706ea54249f496129d7f56149a78ebd22863afa4d2c2c9007a131c4d296891cf52696263803d05923a6c16d82d708724d3c92c84a3095e2694b4490212286407a4d2c429007a131c21c862903e6587c0be8803134a5b1495b968920391c261b087088e1b10a413c803d098e50c40d18627001e5adc0f9870d029a4e84b02492b851e0b2415786f7007a131c21c892b1f2a441c8a190ff1f9b3f34ac25143a7c605d4a444fcd89464caa7cac06909d24f2cac284d096bf0dcc13c828f05b60b2415582af007a131c27294e72b5244fc0cb892b08522d7cad58e9bad1239e25afc6e5007a131c21c87db26b218a40f1839f068a584c4d2c94112965a64b3e492b807a131cb6149118c524bba384c7db0e111c3616d82d709d2189ca25934f090e0e7496a43738dee0b141b94709890e4b521b9c70905920aac386828f05b60b5c488835f06ce0dcc028934f2862134c8389667125641cc056852892230a3c16d82d71d323a6c76883748e130b2415586f70e1a0b14384470da2ce24449e14709851e56a42728ed11d3256aa2c8c17725ed0abe2c882af2b25164615582af051e164416f84eb23360204a3893672afe065c384870d0ebe3b14761934f084609dc193470d855e0aac2c8828f007a5acc8cd81972d72408a384c03d098e10e4b15844912822534b5a875f21b2440481184d508aa565433986e30e95164615582af0b22442c3af86e725bd164615782ab0e120a3c01e86e50eaa57cc32186470e1a436426b859121f25afc8c08ff112fe408a386cec31d8a1394a7393672b56440416482771056136cb3094988e131bdc01e84c7024258ac22495f31292442c83d925511521d7c13587091a8a0c7467a47078ae20574a7b42b9870e5372157c2b9055e0a3c386870728d211bca8295d68e1b51a4a7395d08d8b25dc9474591900e00f426384390dca1d54b0c91431346269446989450b224fd215cc2af100e214c147803d057209e415586c50e1a121c5af82df09d6466ca3895ff064e067437184232c96190cb6a4b5f855e0aac362870d090e201c2c688530dee2d7c31591050c16208c6fe4b5f855e0aac15c880710a60a3c01e8f950c865a82386c807051e539c89f9367032e0b7c882860b2b66409a362c2af007a1d54a5a42b9855e201c429828f007a0ae4362870d09d657fcaa186e312bb193cb25470d900e163401e84c720f6193c8b3964b128e127c8b4969f254e43ca362c807007a131c21c86e52be61d54b0c864f2286268c0a6815f16be41d4417900c85730abc15c9071100e00f426386150a0a4fd4036949e855f1b14237828f055e5414a3442af8d8a11bc14784c708721c34ae894692bae139489f936700aa11a43728755032e0b2433982af26c5) (q (ReplayFast.packedGroup 6 0x193c02181fb054a52048b083c52c95393e7288e4f06e9570e22084a5096e1c94a6f8722ab7f3c0478993df1ead4fde02193f7278556ce0218f36a47b3c9c7808f5b247a3d6298ec1fb0dd24c72ac4c4c31eb1042e7938f011ea63d6c7ab86110215561696c93249e57054c795518d8f964632908c77b24215606214862903ed3f060ae81751f8155aeab2831f0e411cde4d98736aa93452c9e155438c3243daa97d04b209a4f8c82951e38efe478aa7bc14b0305537628980ab01bd338e9c78e0d1c121a9c67152a5899e4a92a5ac69528b219ac073549b80e25a241d388c5117a01d448c9149025f04bc0998007093e0a4a985c075261540be0ae8175205d4c660be9318a82b469c3c4851ca29b50540a4503984ee09c41ba45a58ade169222bd03908ae0a9c8a65499a0960a8cacf548981123f12a15c2bd2855000e0018744a89b498412d8374a7e304342848bc0a073115c81c80872b0140e69f88457010e0a5c81c942b84f2198cadf94ea85df0d7417753f188ae01249f882a72d3a43c29f8c0491fe54fa6044904ea7434124b51904aa6e31c84391934906520c8c37681b926b344ac36d5241a48206e40fb42ef86b60bba97bc7a510414a9e05481770291209e413814488af021c22b5171899e4ecc2e5881322e1125e24b8499032549de0fd94c088af115c7d752078af205f493b445788ae3ea27d3c4c7007a05d4adb8f8390164a3a774c4cf279e48fc2038459876624fc377871e88af3e5415384c7007a29e422b8fab2b124c3a22bc4c7007a11647d38487009a3ba422484470c86115a774c4c7007a25044a5894d118e59140388fad02ba2e14684445782fa131c01e8501240e1b8436c827504fa19cc9ac8f8702ba01c463188bd0a82253422b44599cda39ac26784c7007a116432186630cb619842248f9112ca25244a58919118e01c40ae8ee927623ecc0fd92a688b339ac736817d099e50b422c92070a2a144c3f0939f0846045438f85b103ed1166267817d08b209e413a827d1f224d640fd8f8729824bdc7d94459899e10f437086db08b21a047d993711dd234240548f83279d4dc6263803d2d12530416481fb06460af47c85365903218a444c52f78dd64bdc9a4535982fa02a4b0d52f78d02138c3a592ab862e1b6a953d4c129f65a447c3520782fa50b42679207022a4904a158706a40f4dc4aa880e09f0715fc7c151819bf221c46e251459016169a7cac0871f293e0e7c1923ea10302a40bb80dca0730a8c7c84f9580923ec22f0c4df0ae2063c2f04ee390561772766d69d1f513b26339962e9d7f4e0c3f087a704813a6e1ba8d81064e3a66201874c9d0f45141484d8185b23602742c3372cd9371e3e287c10dbd367619883350475360616e837499930144200821a934b0524057878c9223448c191478184d6507210dd43704351c1e8aa87e10f52172a2c9c0452c0a007402892aa855f48fc9e7944d2bb5086e12080798662526a024c1a1007a131c21c80790c8e45bc4a489411296241446388bb012656d40438e8f1f160aac5af807120a60b7c275926901024d9c957801b001e0124823821b206e1b9c383827712ce4f4c80296772099086e0a6826b0436019c19c80b7020a592203cc079034259d203cc0930342131c03c826304f2584481b4079855e0aac6c0807905be13ac38687070c86164c957470783421b9c16f8e8b1d1e00f4b259269064e01448ce880920a9164e0d082df0e1a3a2c7479269064e003c00e80510802526c1204079855e06843c0904720a601e40d082ab09ae33240d0803d098e10e42c992af09d241343839143200a48fc825459383421bdc1648069007a131c21c9689200a48fc268904b2286413427493ca80f3068403c8fc505560684488407983421e0482382af0556360482986e5007a131c03c85930c861124b2589491282252c92a8919129a231ca8980710e160f2c14845939b0201140d08781208e0abc15584d71d163a3c034803d098e10e4094904d0e0e450c802904b0afe069c054817b0aea05249de859320aa0c9c8ce820100a655ac8bd4593901220ac2438e1482530114274917b003a014c120834527a501e60d090530dca411c01e84c708720b2403c8643089225244a0894b0b2624649b288c720960a4403883a102524f3c802407980f20b5c164804520a63a2c7478069134a4134b449143200a412c4b380a902f60d14b378e172256590a6c0c2af03420aac7458e8f007a131c81b91671296231c038814d1b02414c16f84eb24d2020419392af0036003c028840106ea0e541c580dd2b85360626381a10f02411c155903722ce25044a689491232495437b96932a911e0615781a100aa1e0493490528f0344fc9b382c90342131c01e82ab134a41343c08cc99f8a2446b4e90488f030684263803d0556244481b86e51d163a3c21c80452d12450c8028781209526960d69689200924468b3894926ce246416493c28f0340e49e78501074233249fa470d80a65762384c3a72902001c097437391164e0a157c1a1051f021c53c41a1851e06849b3946906e506860d0959306e5068614782db05be0b5c1b9846f0dee00f426381a104f20abc2149127052e1c24a3482c909ca56a489f95ab032e3a6a384c06906be0d843ed92d509ca539c89f8055032e3afa157c373055e5b620d0c28f0592) (ReplayFast.packedGroup 6 0x53ac33186e12b7a4eaa19dc03708ea01343958f5d04ca253c4ab894311761124033864304c608f4ade83472aa652d2167c2790cc64dc2094c2a902510036285967f057a0b3c19d800c8a170a5c37b82c5025359842628475009200dc026810b09ae10ec72e8e591eba09e42858f13250257542b88f5b09d206bc2b682c922f64abc029812903620dd432195f31ec61094193456d874e11d402496611eba1314374803709ae113c148955d122a25044a8844908aa190c33992d08a17396472e8045015248fc0bd968b034e3d6c28582af01ca128c1a295ad2bed142e28084471eae58044a0444584021a4c968435784f20d5a1d1d6d3088d042e1d1810b1eba11ec7808f27021219d4227872b023212347ab8bc90d161e243bc8f4b0a3a4fc2085c3a305a2113c395850b088a3d2ca5e8f4b08ea3c04793844f0232042c2438f570af24f7c95b93f112822534b17452b871e5942287d3bd0c09142e1d18f011e4e3d647a58475247a46ec7898185105d140e1538d2c875306b404243a387520e8cb3a94e3129e250c04984c71f8a51f482444f188ea0122222c279057a198ca7584cf047a1c8c3d89209069a1bb4190839126b10ea61d182d108ea0124a1596848747024c81f4357a24e0c8c16b919c868313a4a0442d185a20034747833b81263972168d037059f024c79b42a590321c82134c731278509960268b50843345041d0814a842f26cca55411789ae1494b22882b12a626142ee40ef85421c2a006d669001a045c09680a59eb2562479380b309ae10ec15086e9042e2504052856f074e258c48d9140814b11d402184470a0611243228651261e07ec3748e5b1cae135c21d8f13014a24544ac91410ad215ac7ad83a12b0502960b6804d08762544451959701de2294052896b0ee614ac4028f2c842f1ba41508f5909ae10ec8b993e311a64bf48a08f5b0ad23c4c1d081ad2b7249ca0c5c6e9009a11d426b843b117a23044a693e311a6227c4a284552b2e15b4223930f0cee03bc285412d81260ad426b84c72b764eb445e88c5123210ec395952f0dd249dc8a088d3200a0e84b3b4117801a59a405fc2a50141028e23a864b0cea09ac35f94e2814311d40219685099e028479382b524ee40142bf93cf02f60e842ba93eb22810286021809301423d74459810f1ead028604984cf08ea113c05084930542028c05a8f1325020e9c8a08915122e254447895970266563c29181871eb613a42bc8605090e4ef468a40b58afe05ec2ba80be8147024c0fd82a10142124c72c8e5b1cae133c02684750086135c21d80b50c86196c38c866112ca02fc7899281074e450448a8917120225144a888a311e2086410b844b08aa565c04d80ef014604cc1a0833b04ca140433b852303160d5c27f89750fce1e3205fd23f02f65a2c0c385c91eb6181c2298f56816b0a8426b844f1dd23c4c94083a72282245448b895111e21154acb81332b1e19cc29181871eb6506c27485790c4618142438f63277a1b7420b831d1b21028605980931cb6395c02684750086135c21d82a10dd207ec050844927ee2e044a4894105a20b3c1348919129a227c46991412b2e04b427880ef2845028637480b30126396c72b804d08ea010c26b843b089e190c32886451dd23c4c1d39141122a246445b894512a2235422384550ae619cc087848700ce098c36e400dacd2003423a80a11f8a526479340a188ea010c0498f011eb204240b2833f0a1a5b4c9ad409d8b0a06b40a2400dacd2013423a804309ae10ec0068fc51d163a247468f2702de131c15a933d275a59d446288bd118224644a6894508aa112422386770ca21ba4a19927711a602d480285690141003602684750086135c21d81fb0542024c7808e571cb639640848165067e22cc7ae800d013e3c4c2bf80bf022e086447f890322e6253446e91412786115406483a107460ea416786770a1e027208bc33f00861944322844501424da406440bf81263c0421d8043009a07ec084800d013e3c4c2bf88b31eba0cfc72c8e5b1cae0a8423a91610ca219140508915128a51f47ab40a1867e0a848a093c307420e8c1d482cf0139003600680be813b026c050809d029625d40d381ab06ae448c1bb82690692045c5d95685a0a259fe0498f5eacfb06b4ab856778ad2560a152d669054a11d40248f36acdb07ec3729255120a24643878219078a4502385c3a722810a96b34844f28d2459c4a0894d09ae115415291671292495432784c50e1657eab34d65d207d599e193966380a64672b30d16f2682538a459c47b009a09ac4598998acbb024c7a55649870e09bab21c1732c7f20342d3562f889e042c789959709d220bc0d685230b6617f2796d3e312ee3cb2b0fc7b1069d56160b8930722d65232918c57113ce48c424a9584a45b0e9c916561b895e052ab0cc15d275b00ec9d65613a5b24ac26c5c33f1b1558462668f4aa6971ba40fd934aa72b12c42519394abff0a941558f32abf32a441088aa2817f00fc0b2833f017d543e07c8538936337fc4d88deea28307eca7d4e358c6238d24c1c57102b20e9c0fd86e90542543c958498182de0cfc8a080708bbf07ec261966282630a8410a40038a4a06342ef857102a626044c188ed12a2000c098470985521c22aecd10908e6436a0d7c4e9035d2d7e1528b5e9ca3459c4a489190dca))))) (q (q (q (ReplayFast.packedGroup 6 0x140a97ec81927494b36adc9476a4171614035843d24154a76ab0871ea4e7561c0d6864500a657b495752678336525291ec1ad0c0146ee3139302a287133ca1050ff874e557449783e09d23096431e868e9d1b137429293351f753a2605b94fe9cef1ae49fc4e6f872e1e9c72dc8910fc1395e1be80bb0685342e15882b520b9310664d8c9710be31f260acc151a16310461a83bb186d31061e683c1188138e672b8e5b1ba6219471c4e5b90c621ec6f14e5790ee21d442e8dd681ef03d407b807e9ca343d430590ea98af496c87646418dda19025e6c36f290517b68bd840b00fd179e2f685e7097d2f26267881928ad2f1e27295aa976b13ec07d80b097671ea43f0419391ea246c0c94b51895a45ea593c05509ca11a24eec333066e065c0bb8142933f4524985955c930b1df43c58331066e145c072497589ce4a724b5c2bd04f2198c11e49598a3a170a4a8c7e10db50cd619a8331008a0902311c1790c45240e37584cf28a523f642888928d7f0ccc35f817502ba39bc74893cf1ced23c61998331062a2b74452c3b915ed201638c866e8ee7240410a4737a2c2252448c83c529011c2e19f82a11a191afe0a6817102ae3a443118e768cef133c9d8465185be13ac375874a8c8b1614ac1463f98ae0f1462046238afe56322eec03d098e0a9c03894c1117a001cb1b4575854e450a2b9c4cb098e42da222c4cf273a206c39043fb80aa139421e80692c9e11a492986852a410d5e330938a83f30154272843d00d207e21a0c05509ca10f4034848f03f3593ca8a95e4825b028409684448267452426482a907f64bf2096c09300aa139409686e50dee1cac1688f4b02663d74247875325be11a4a8a82970ce6267c4ee8f3704c6011411d823f068e47ca099c0931e963d5c16881331eb2454430b8505128e45a40b6963e8267024c7a5812d1eae11fc01b857505520b447a58f57021e11fcb458f1302a6394479b813304f200dc02a86e500d20d049668643074e1914223850103f223f489f8187036207648d784171b5a188c7b141f9808a15e492a89190bba5b74a7d88031ec607e4311863e86830b447a58f5708fe5a2c78981531ca23cdc0998279008a15e401b8e5900aa1394ad486f70e5601a43aa8f630c460e9c32284490c8644fc9b38341035e0d5c0d882d706320d148d785730482311c2e096208c8b2504ae4955c82673d5cb458f13055204ca31fd60d048104ce1d3861b1ec6181c0a98e592b52075c9b38133035e0b2416b85732aba200c49783e48bbb246449a926729f515d67a5843905a23d6c26d85752c063c4a2bacf4b05a204b49e783a10152396402a95a9087a01a42ba8f37008a58c4016850103f2111c4a482a9292115d63279167056e59b44a44573913a22643ed884106e915b623f80488a174d342e545038c761a320c5d0ff0c1a441a096c0a10316140c85695c70259140e0c580931e023d2c7ae81090c8e3d2c7ae84811e02139408c848f1eae2f1c9f8964f0f6646e2222c0931ea5062e0c580931e6e3d2c1688f5708fe39420c5c18b05a31314b08418b8552062c168965d009256fa0c5c18b05a3597423f82cf81263d5a0c5c093014204b49b382d7227e069c0d580552b0e1394ad482790dca1cac7808e591e963d6c08481652b160b3c0198445259a190c28195a909ca015472c958b1e020594ac38f5b227e06ac9b3843d04f201a418c82d10316088c1c7802d02722ec2168c72b05a1111672c8f010eaa3d8c8ce87db02323d5c1cf850906720e8a167d5a909ca015472c958b2b0e3d6c89f81a7035609e4372872b005e0b3c9668643088a140e1ab823d1ec6213c1c7882b1769111602a95871eb644fc0d5936704f21cac119831903160b4642995d2859f39649b382d7227e069cad482790eaa3d8c1ab919d0466062e02a84e52b5239647b1958b0fb604641cf412d9ea60124856410ba81651fa050c00d0216113c3958f27207e11d4024905105a2011415e80a1209e122414486750a050286006903f1e4e0284006904b08ea012482884c700623a34744810b025a40dcadd80450cc60af413c823f03f20a9c0c580708143003481f84751e4e01248288e8f0216113c39582cf014240da19dc66117990b3e267804504f20af419786630dda111411f428985125444335823e852b0a8499241358e6e2552099ce591cba186c3088f631eb610941a081af2cc504a625785ca817f0e5408f400d801a597205ac4c72b1102960498f58801b042c00680b50126029479b40b58126042c00686e909ae10ecac48f5902da02d405f81291eb613a409a8f13074e15bc46a84a1164e24644788007026650a414a413589d211d40d685852ae24ef4302852328fe253c4a1930f1ead04a621d856b1e5a4e1c401894f29d6538c7ae40bf9eb205b4ac480450dd200dc23a84d708761cac0348f5f09a25984154880d2bde3d74796964b1e2609e47ad8643035a1614274823f2ae200ac31f84be816b3d640b6958909ae10ec03482bd1ebe13444068f2d1eb613a4af793cb1e25003600680930216397405f8f36801b003408581290926130426394bd016a3c4c94083a706763d6c27486e9089e0b3c7ae8265129e23b44898133026a061c00394e5255d0cee26384752b1e23bc4a896451ead04a6094800d0216024c2278f5f090e3d5c087833b04f2) (ReplayFast.packedGroup 6 0xc6c18e822f14e636d46b3828b1a8d29f60f38a7c94e70e3c08f820504e208bc18e89871f120e3c19881ed083a079c21491391afa389c539869f10ea350c642806d1cd129ce6a28db3078e321a4c3c38f066229cc8a7841d2272283c142c987050a382c3558e089c7f190cb1f951c9c7b022481f4e3b81a644ba701c1852bc205fa67dccfb1c063be40b08f049c07056489a4cfb82de3f02678c85519e11ac6358945899ef0e3c08e4b69869a1dec0584b5782ea05bc7ef4b4782e63c02539c6432946283e34a848e840b0e3cab2955114e644a45398ad7106a0814255952301a612ec2e5838f2aca03cc25e84b300d247443bb95510d2a3e2418d831d2ad61d2c7c78b47141e07b42149537091e261c4258a8f24b6286c7174a0f80d601a458581b3141d2d1e34a91aa94e72b5c41a82050956548c06984bb0b960e3cab280f3097a12cc8e887790ef6554434a833114e60c6c89c8e991c5929ce0698ad719e62c2c0f6953714e61acc35a8b69168e2ccc29e960116ad33ce51f86b314250816b2782048d6333cc34d86b50d6233ea679ccf30d4a1aa467b4cf399e61af471e4e019c02380c71d86b71c79380e35286a11c7d38067028e010d3e380a142c6ad0d62390a102c38f0d2a0a14a91838f23a21de4aa895650d2a44a4347843d2946117c102917cac9f548c06b838f2aca554406583312c9e24c4b179128acc3324434e8c08aca3311c626885f18a145368a68142983b322c62483c9183958be12c962eac9f0da49ec91392c8b10f434a848b19622ca44c38b2ca7b310f434a848919624f6459455a18e3e5682b1fc6b30d562a0aa8eca8717261abc5bf512999ea44a471f951d1c7958c61c78331087a4ee48be562f84be45f2670cf952175337e6708cdf0d461aec7004cdf99c2337c3508cf299c31a5c35786ad19c13e261fe962f23423e2276fced91cca58c476f562fac5e2e42b18c2bb101a308a749ce931ca605b47304e9382ea05a474952759e8a023c7784f89ac620ff47c49275235d3e2625784b5094e4f325f6c0871f112fae1fe83b28bb72fac5f68c750bb6320a5f6c5d70baa31da5f5cbed17d6174c5fb563780a60b5c03e546b8fea51aab18c38f07fa0d34b17c777076558862ae9082ac23420c3ab90beac1b014c03e5603899213347a6560188b614daafbcc1b1846165460c5391a78a5592127c38f06620dd45e68253049e45f606b917c9263094c498474588e247c49c88744926f00cc2838936abdf1bcc25f4b818c9609ac5c055e5898e1122aeac7dd22ee1e9438f50ff84523942498c24f00591dce3c986ab0f9d0f860fd83a721fe0f8417d87731261574e3fb8848ab7f10e426193e2ab5700f4b5742ed84a20bb2ac7c4810091458e03484eb22c5562e31488190b8d510e2549442ab1344fc03f80510a7156161cb8706a7db1ba49f6400389aa000a93dc2d324f5560e1d39018aae336241dc8dd4aa5f1e243c1858a8f0300d43c0495d80862572a7dc77729f554763518cf699eb5474a978cf50d3233e2a97c6b30d4e38eaa90c6ab26af4d5c3e7551d8d721a7c3558cf2aa2b1a5ca7154fb8f0619baa72c6cd2441538e3969498a96b5264861c72b22551c46ae38711218539de39986b926ae39daa55c733293320c43b589e193722782a49c7310ed626dc47c89cb0cf21dc43e7463d874e40ca102c2590c7a0812a48c6b5042241da9e6d1af076602a42c493cc83ff130c0ff548384d656728e0c19312c53c36a0493912919055e04f804102ae4704a794bab975602e47864bab975602ec61c513388e2524a171c2e32265520627b84f50291510647c89b6a6af52bc3b54e51871a0c7a6bec331071a0dd26b9c40d26ad35ae11495509a7334e41e083db07b2313a69ccd39186a0f7c6b94d3987920f1c61e4d3787b60f246b54cab88f214946be4ca98b9e496c7284ca7994e34dc65485db1a81329e69c8ca70ba632aa69cc5d50bae34e2985c3bb07aa0f346b951a9a61e46a49858ddea853099c1369076a61f20a4987508590c2421297ec4cf25f900360df800c8e1b132cac2427384e61c325e3d5a9178d4e1e21d93868d0f197c34353ef81524fba72bc7a31cad1afe0b486bea78f16049e349c5834a2712a11c7a92b454f4615e94ea83130e1c0c4530589864c12868c0ff21a103ee07d93d0a5a7138c96949af89b626ba9e6c06b27994486b5b9120916b00cc45a540f808a503aa10c6e9280a099210bc2650cea085c4aa540b8fee12fa8c0d1811bf9502623c9644936314944d853f7929e250c8a848b3806a22ca6f8c52508ee37c29f5c6092a394f7e27593cb810251c49a743578cb60d5a4bec44912fa168a343c2030d0e19029d5c8192b5e4bf2488d26900a20b7cae08910a74b49a40409440a6e31d1c5cc92b4896312c438f536983e207cc1ca811ca1a317ac9a6508f80da3162694cd271a621504694508986620e3492c47618ec2432c868876521151d863b090890ebe423a3b0c7630ec2433a9acc175275949eea8f927b0ea619d437284d70e71158615d8560a67b17b41735335a61646a4726d30b1c994c3e99a91a926164c3a99ac85d10ca215c6f04e4d90e23932985c87710c24c2a987c85d10aa3772985c86d1c95421642a885f1ba93f5e84290a50a1a3f5a981c3670f1614d239ec31b07265932281c73d04ba)) (q (ReplayFast.packedGroup 6 0x93cb2c8322836706cc247845e97db05342958cfa96af05a40ae9002968f2c540a192e52a452af6100823e94372d5c0ba815d1cfd06ce55e814d08be3e241c78a1b0f6a55943688663069a06cc1b6877f0f861bc45a3882511262cfca698b1516ae2fb40d0902e97db05d47574b5786e20db473081611c9d2d1e1c78abd143655943da81b30de21dfc331814d15ae171c40f8b0b8852047a509c4a5096a17120d9c38f157a286c3da834d2aca089c50981b308be0c8c1ff9631090d2af60a68f8915ae0e3c19882791ca2548c8e88d430eea171c6a291229437284c1c78331286e286c36d87ab2aa2039c9c182012339286e7138a13829a117c56b838f063a453c0f6841d2806284c2e3848f037250dc5854a13871e500c7c4805b08be11bc18c914f083a07842148a13063a4e0c50d8abd02c239845858f6c957b0e3c78d8abd1c9d2c2e03c8abd8db61a142434a1b82ea453c7c4805b08be11bc18c841d03c2284c0ae8e7f00f258dc5f64a13829a57340a38b15095e4abc5098a17942e05cc7ac4a17968e3c12509c45716ad06ce0a6845f00b63e2456b838f00d20084259806b095612ec509954b142e07b40d98b0b1c12172c3d8831f2a8a223c11a82bd29a618c436d881f080618143c29600942f284c25d84ab00d6053456b838f0b8a3c2c2148a17063e0af44114a1780d612ec2558ad7029a17147858a132a9612f401180110032016c67c841d0632117c1c78487142e5594ad04a17846a54a410d4a13829a3e2450d838f15ae117c25e84bb095601ac18f8d43029a1714785842910460cbc247445f88be2af402d8f89071e38ec5138a172a96018c5094a17942e286c18f8063142609e41538f5c9c77117c55e84bb095601ac02d8ad7071e38ec25d84ab0b8a3a0c74d81611eb13a6e0358f129d0701ac034815d1a1138ee0f68b0b1c12172c18f95451c7539a612482b89ccb0924b2483870f2a47f2721cf2f01423c92720ca7919c302347934bd5846601e43e3965f1dba39941538ca688bf2b5c1c78bd50f62117ca9180d31c82338260ccc19188a0f246384e419a86171a670cbd50f6a2b5c22f952301a61eac3d8877500b63e2419886f1229e10740f08b151a5233e46708db9ab2642ea694d1230dc133e687c81612045338667c90f888bf117c5eacad7071e0cc48e8834d01ae032c8a781ed083a10a467087c72a6640e403c8201162245f4a68825b0f0a0c8c15e8bd5103e59ea670c38f23a2453c1a68429270638ec5c881ed03c2107406580d700b63e2456b833119c20af46dc967b254a4bc4409857b2892540c3e28e651daa119415394b91a5136e68e882bd1c760d3458a8db904022c443888e4104e208fc9c8825b064539065148a9b078e2ba26dcc23300f2478c7728ed91d063994410815f1a9133861c791d1229e0d3421493831c763e245c881e1162a107406580d700b636e44118bd506320c6c67080791db23a0c732815f1dbd3386100825b047e59bc3344bd5a29e10a4411838f23a20d349c18e3b1f122e440f08b1503da107406580d700b62b5c6708e430f8a01e4720962f17aa12b425b874c99c308ccb1b8e4119c243e478d816119f1390e4118e3b0e922f5472080791dca3b6474181611a913906588871097ab2f5476280792c6e33826dcc38f23a2453c1a68429270638ec7c48b9103c22c540f6841d0196035c02d8ad708220ce4198967b103e153c3bf87830afa478c3f790390cd217141008b112c6e129411f87112c5e0a5c18c874917aa115c0188db92b06553a5eacf1b1eea3ddcb688bd49c7709e437086df046a389e6a583229c1338247958f1a9c1305740b4900a9b7340640ae8f4e9b6f1f043e188929b6b198c3704db3901620248634d679932327442e8ca09a9331046a3886f10ae320a6a3cc9d10ea320267ccc5918ca165462d4c5f874e317a647cc611886318c633885d0c79317e1538c1280b71a54aa9805a8d431a846308bfd14521a8cb178c5e8d431a8451e8c072c5e1aa464746a18d761a8450a962f1809338e6a38ce3271e1a9435e8cf899a32c443464cc58d121bac27182330e992bee57d8cc5180a1a7c6034cc58d7252b257dcc09192e1a8c64841b3880206ca555d1151ed20a9cafb4a1b94362aac57d83c71485330e214914e998301e4539c41d299d261e27f88010f191bc60f6914e84671f0c2018078840b0784a61405b930e29cc378820519820c8c11a838f2252088c11980f32946016c12f8cc522fa330c1a64cc594fe1ae45bd4cc3840a117e1c783470239016e3e282050d2a0e3c03c8401083a016c08d80cb2cde45f421e868e80b7117c02d91970d2133063788a731f120c646a591290f6a2e4466086b90d4e36dc6a483c7191d3306661869f180a33041e38cd09987301c66983c719851bc653986f11a9644a43da8b911989352e1ff87c504ba01e2662c6f1063229cc34a8f89071e0cc46b38db31a9633143518d4c9b6736cc6da86a319220f1c6dc4db5992e0f1c6dd4db398120f1c66a4d678f8a36048bc4d4799c64e3c72186a919f91bc65398e3b0de20c8a0d9d14d03653516200841d162a3c2a6a1c1ed023d1bc65398987040a1a541c78331044608d40798b7f1912528c89487c51a8658bc8be845f0d1e1a4402d86f109d63a6a6a1c9871f1236d490483cb1c8129ce4c382051f12) (q (ReplayFast.packedGroup 6 0x94c12782331f122b5c1c78c1d18321ed41a6914f03da1084b3d85ff270624c42a98c5712422aaa607cc2718620f246074ca78f2a1e6c64e4c91870e4cfa643c6b9146931769c18c5d0aa616545f98c9f14fa21642eb8fb92afe4462641cc69185231c4639885921460c0c6364c5d990630ac63f885521460c0c63e4c578b2a4454620c86b10b2327a60dd263229d2fb66408bf50bae32825ead263023d1ad66018c5d0d76321a356c6ad0d6a301a53ecbf300ea30ba048d09d1f5e02448274987871e29f44c34b698d2a1a3c3584b478afe170a4edc7cd13b6484a585cc7f18f21acc600498780f63e241278401028e12bc0a1801b010a016c8cc4285850a3802129c38f1a86094a094c4a3025114ae1a380cb01ae0cc48be966f096a12dca99898684a7094c8a742cb968e49d2129c24f080201ec02d8f890842094c0a6852b15ae2fb40a1814728ee006c257937d16d205d458582cb02e63b9a165c1731dfe3c0c78485050c2a0b2a5b4cb471e0a3dac7b28f451ede3d3477885090c1e0b2e1658d64968f2d1c045816f1fb12d1e0b78f7e961705cc77e4253849e0534200807b00b63e2458a8253151e2c2c9229012961702547ac4abd811e3eaa547c17514e705847894a1b82ea0584787445f8aa621ac88a42b38946129c3004253829a2b5c97892af2331093e1c7805b085601e43ba834d1f1207840f38b1503da10b41198ad7049e39ecb2f815d1cc6286c3e385c71032399c72a82c30566329a127d65f0f821f1c22f407b8466016c7c48ad7071e0ffc6a5842b00f207b40f081e70f8e1dd43e0965f069a2c5412782e505ce01ec1298a1b08bf176c7698e511d01094ea218746849f0e3c02d83ff08560784111c2e527820b9a10dc2a72d1106ce0f08401036d046e1ff825b00f1016e378821b094a12ac02d838f0446468408f841d02360c74129824f0eea2f5413c91d08237117c5a3821b0de2088c1c7811f08524e0c20e91a119ee035c08d8a73094e129425584a30366016c7c48ad7151e2af4a01832319f2393c3e387c324da31142ed83a71d012af68d08e7f046601e430087c70bb62af2547c3312aca47443ba80792772097c730422399ee117c08d8a730436129425584a3071e4e448be8a8f23a23a0c11183231a96397c3e3943708da122a547ccf70f561dd410d84ab094a45f41c7811b14e64e4422f811f083a093c03c82590db6123a539c38f01962da251fcca918ad28ae51f8a2b2a6d24c66268e3b1939248642f8ca08bff311c64083c918350b5642a8c8284370e3c585821a844f01642719628843729cc0d98b470436554441a822708be248448f82d500e62cfc1c791d10ef61dd467b95650196035c237805b29a601e40f685ff2a6658048928a8f091e24c436d45ff8bb617fc7b98457219124861c7821b23a21ddc3ba95652aa2117c19884030466212c24791232361247e6b3886910aa326a16ac22708be0e3c10d91d10eea20d4aa88b47036611bc02d8cc1167e0da4b1b94d303da0b5422e8c7d11f321ac64c445d90d2351a16acfa508ae3bda113cb3f071e086c8e88775106a5544ab28cf7168e06cc1788f89148228fc6268bf3192e322464e8e5f07ea30bc03a822708ba091cb1782d50e62324222ec21b071e47443ba8cc0844f28fc520891f124223e44f28aa1173a324464f962f0465086e661821b168e2b5c7c481b3044e4e0c3788c971c4e396c622421b84362b5c7c481b3168e089c66193830de231142a98e7c84372b5c7c481b3168e089c66193830de2117c622838f19ee0d1c62080cb01ae28c463f8c690a8231d43e38e5f18560a2c60d831d2806088c016845d023e086c2454e278de22d1c0d9822719864e0c63f8a3f071e2b5c67b83471882218c4378c9f193a100cb2994550fde534c713936b240e207273ecc6d10ea396a72fc0cb01ae0c641ff8cf89cb7046c475421b883a39fc10d4e51874e31166228c4d0aa6311a515ca2b0aa628c271dc3c9184131065169533145e150429e8a411cb628ca55ed4371db9089e620820719ee032c06b8b470366016c1788ad7071e54dc55e8227280608bc71d802d1a86047c8d0841d0646393ea9b80cb01ae096c67c82330f8e597c2ed8ed29c7728545168e510f2a352c15c824b14712af6a9b8c4119ee035c5a3811b0366117c02d8f8915ae0e3c1988e5f1c9e3a0c5398abd00f238ecb2a8e7c9d0709e410f961522f9393e46c811f083a393a72fd5370f92081c178838f063a0c6472f8e51023e39fc20e80789cff032c06b8b111cfd394650e8a151cca28b2620ccf7068e0e3c6208b0b0fc13106a9b8cf701962d1c0d98f89071e29048a781ed083a07842148c7f17e63944a01939118423a0c1198079193e597c2eb8c409d07313412d828b185d3946198805b08be06cc5a38cf7229e10747278a412a6e035c72882231cbe01e4b188e7fac5e398636d848a9cbf50dc76a4e519c763082727c2791daa40e271dcabd00f20a9c72f4e27871e33dc06591a11a86500c06b965f19f1310688b886318812d1e08d89e383ce278a08dcf89071e046c069919f1629046e1c78b47023535169f48f5c968f0e3c1a687b50f561ddc3bd87752412548c0d9845f08de3e2419881ed083a07840f384292b9a40e4a3b884d168e449414b85db1a9244647b98fff2b3e432267cc38f00f2) (ReplayFast.packedGroup 6 0x6fc7c482330322093c6d78dbf19ae165c129424f8236016c7c4859b049e335484c83131b75093e3cd811b0b360e3c02d807b06d210b4429842b03da06fc7c4824f199e154c84c8cd306060c343108cc7197a262c6a5940313a233d43e6424f8b360e3c02d807b06d210ac0f68f89049e42641898dac849f016c1c7807b06d210b421581bf0b36214c129419182360f2c196823302360e3c02d807b06d210b4429842b03c207b40df8247049e38dc6778b6f196e2db43dc8795070e0fd40938cf701ae032cb178e2f0d4e28d44e389cf132a23dc494890d01e2389412b91d1040e2c44b24950f011e173c0c842578ef61ed429b8e2b089e19ea127c11b0466165c1c7805b00f60da42168853085607840df824f1976328c129c55305ee3242127c11b0466049c7c4805b071e01ec1b4842b03c2079c0f68ad70b8e165c1278b15203d093e7c4805b071e01ec1b4842b03c2079c0f68ad70b8e33ec2cb8143028e006c257807f059508ce08d838f00b601ec1b4842d10a610ac0f381e1048e3e2456b82331c4236ac65a8ce9024e0e1c1e38d35280638743598a59139e243470f831304de081ca918b15202108ce1c7805b00f60da421581e703da2b5c2e3811b1f1208cc1e58da68467046c02d8f8915ae08cc2cc83cb04a636a2119c3cb1999046e1c7805b00f60da421688530856079c7c48ad70466093c08d880304ae31bc5ff8791146a273c4dc8c6d06261db460c86fd280631aa12bc38f00b601ec1b4842b03ce07b456b811b1006171c1278233085a214c0df8f89194e0b542ca82570b2a154c3e682f793a2262c31042d59006091c1c78a31146631fc63e8c01190e0c4c4e389cf132a24342ff96492806018c1038c7918b6548cb178c7b0db619ec227848c84af325c60482538626426208dc24f04660e3c02d807b06d210ac0f381e103da10b47c48ad7023632644418c6d192e312c5f88c7d19361e542eb89da8237093c119838f00b601ec1b4842b03ce07840f6842d06e23e2456b82d50c6e095c18f92091106080406b80cb04a62c4449886a122fa046c6148c27185630bc17b8c328d43288c5168a4914660bdc5204257848e2b5c5228c3118e2290c64e8c0b1902096c12b8ca722fa154c1899523040e0ae231bc38f00b601ec1b4842b03ce10b47c48ad71a9618dc61842d5871e0da421581e703c207b42168ad70592583416a863717ea31c464e8c0b190201d42a982fb1f3118de12c81e703c207b41b483712412220c515962f2c62288c5168a491466290449882f78f2a276a16ac38f06d210ac164842d10a6079c12382d511061d2417b830321410bde399873119290b5664e8c0b19260e1c17d9492849f0e3c02d807b06d210b41b88f8915ae1eacaa89531111a0d34100824f04a614ac029919884a70da400c85512379093e100837104be476c29542338d2a554c16a838f00b601ec1b4842b03ce07840f68ad705ee093c6a5960d04a608cc90442539616171c31b825317f2302c5f48bff0b2a154c03a8fb685ab1a541c7805b00f60da421581e703da2b5c3da834d2aa628ac119c6952aa61a8457d96152c5d01ee11986952aa608cc02d82d500f503ce51b80f300591a365138a290059094e3598c8b185a2fbc635859500ea094a31bcc6f193a30bc53e8c090b2a094e17d8f9a849f093cb308c88849f093c60186991809093e35386b3190901ee119898713c6094c03d838f0c6e1ed412795648c6f08cca518a0f04650bde67980f285ab1a548d1424f8d2a08bc57d91e90c6e1a3466291f28467261c4f18253049e0fac03d823315ae0e3c16a87b117aa0bdc37888530ede27843ca8c9f185e248464b49e1985231cc63689218e660c0ca4c46f1871e016c16a87b117aa24844c389e304a6093c200807b04663e2456b84310de2278463f4bd5911a1f8217bc24f06da0cc460d82f6973b1ccca3a4aab9e4e025481e42f780b60b5449082f7130e278c129824f080201ec1198f8915ae10c437889e195ae31a462391992afe460c498950f18ea15041d3902a924307b4447843085ef094c4c389e3049e100456b807b00b631fc17b885308621bc68cc957f255e4bc451f42f784a6093c200898713c608cc64f8f89189a1fb403d8c2f05aa0fac17b94ab192d0bde62682f70536308217bcbf3193e175c6178ad721fe2e7216ac98713c6094c127840104663e2456b838f05ee500c378892105aa31245f78c8d18d6322463c85d7194e276a16ac9210de2261c4f18253049e10041198f8915ae2f544f096511556310416a8c7e97ab1e4c3cf8c6e973b0bec6068c0913b62ffa4f0c9210de22782555cca118e22fb464089db19392786127805b071e047c21090a313c202547b449e1849e0e3c08f8421130e278c56b85c704a6100403d823300b627846418c5d193927864c389e315ae171c129824f080201ec119805b071e047c2108c830aa6317464049318b9e543c2ed4921871e093c1b683310f562f543f042f7930e278c129807b0466016c7c489210c86303c17b8aab03da10c439088531262278438282a71e8d27866128c1f0e662e7437e89e10ecd2aae56b8c19181e171c2ff89310b2a3d1462f90129263313c1458c2285ef3e2403d8253130e278c60782f71261276e2a9885f13b524c67c48253130e278c03d8c0f0606307a490c98713c6)))) (q (q (ReplayFast.packedGroup 6 0x3e607c96009967135c94b4c79873231e2490c7ef0f4a21fc40f43f987f22482658c5bf266530861bf877297b7569477d81731e5120963fa882497a30aac8284b918f66505256bc58509d248f244bc40107fe4aba3eac79517b51f461ff831b08651ace18d8c208b2b0e5c3f0451b838e117e03a8f8a863f41dc15e910885f31a5c65441d58e324a6a0e4ce131b9e0e140e48d850a36273c48681d5071e117c69994031c0e0c7c70a83d7077e319c6d280d31722541c615877719ce081c35982f927b6358a18fc38f2806381c1c2946121fe0c7c6338ce7040e0ef43598cb088bf07540e48d851b9e0f541e98e1528c2319a0eac1d519ce017c5e841d59bfe373c5e881d51c2607246c2851b13a222b41c6845f045234cc1c283d507a6332470a8c6719661ec40758ccd0699117e0e48d85071a37fc6e78bd103aa384c2af88790692474418f87b71c2a225c6f6859508be59ec82c451b9b9e37fc43c83850a362f442af87d10f221e4c70a8e070faa339c1c6822f063d1f563ea8e108a37373c1c28dff10f24cfc56b8dec8393384c6e78dff10f20e141e783d10772319c70a8da526de52846b18cb30392146c4e9893d198d146eabd933f29c22f446f6854701aa16fc3d7851a99930f546648e14999b02cc06d81110ab237b2664c3bb07a63694a508c66998f0bfc1f7841a998b0e4c18e842c9987079c9484cc187260c74215451b8a3613cc6fa4cbb871610aa65bc3ff063210aa65ac385083648143b94cb185f236949b78d6299531cc455094410ed5329e2bc85c899474ee42364ca18042004406e4c9fa54202120a8c0bd017227ca0a7c15102de3c8c0a78f10993b51b4900811099330e2c2164c958226016a649c74704ba1d32648cdc91c1e0efc6cf4c8d9d221a3c220802c99171bac3a34c858c3245120d9c0f503651dc6262843923291966026810d00cd195e32b87710cb1316e021941c81af035c4e1c56113863ce2608c3c51821315e62d8c5699071bac26784eb1c363c7c4b29162990312ec8b14c7f8126401263dc47f08ad31e61288be898e738c4719886d1ba131c6314889c98df4bf419d942c98d711c495b41358cea04d413247fb92ca1fea634c7c70f8a119262fc0f5081e44e262ec7130e2e12fa62dcc5b1a4621546904c5b90c2216c6a94c579aae34944368d54897715ec25d84af06ad31361c583930481312e1e88adc98931ebc28b4c47901e205478f4c41813e15bc286935b1282251c8a488dd22d24bea619c7f124f130c61b4835b050d25f626187250e46200c321897c985f0ec46094c2d8c9650722fac5f529d926461268735132130ae069952285f3092417c826e9853027c49b4c27a0720c9a612c887109530861c9825104fd307e1298f40983b14b42364c1b8cea382a60cc4b927664f52607cd5f2ade384202cc0590d1211a2606c4c5101a4544282949e981708b436c4c058dce0aa4682491189d62442600c48f29a92ffe16f827309d609e493492af064e003c00e8cc897f345ec02883232b8240e2288c54301da18c431581bf0b1a14422dac5b522bd2fd620687ef28aa0bac4108903103d2fce43f945497df0e5c3ef4891872e22445d94bed88064ad20a3c42f2aae0ff40a34be9881657f25eac7a92419238672b91eb28b920ce0ea83f310ce0444419923b11c12f16441842c96db1eacaaa4b0b82760ec2080c101178919c68bf86710f4a226257dc31d08612af6ae9920f0e492a3e15091408d531a5439588530eb220ac9078e111c8a1a943548e49246e340208bc60f022d29f635f8ea693bb10a48dd48f98b62145a35fc6bf11f239aa35fce591d7611fc153969d1ce229f435f815d13ba39e253ecebb08fe0a9cb4e8e71297600dc1998071118225148a88ebd279e39e4b4483a705924d9c75d847f0666121c621817d2b69290e37484d712c5085e3ac82168e6f0aa40fd864f0dce13148b3873712b928c616995fa9457131c514c2a32b39289e9a09132822f11e408b4a0f832e466a4f1c69f16551246248925c93c34c3c99a8de493b7079403f498780aa1394b12493189d218940d1927c91f3021c72c48f79cb2025c74546f1a60611b235dcea1012a396235bc5f9081e03fc42687850a751a8630c903e8cf717cc95a46378e96212a0c8c1911cb918863108c0918c61aec64b46218c422ff435b8c068c431af435c8c608bff0a7c1558f3c88bb17fc63f845d18f917fe2ff8c9d10de325a2ffc87511f1166678094891ef915464008f1e8a571294392866e87eb100c426432d851e390217bc7f922b90b56274807a82b73c447a6815b1dfd0b2e09b919883230644747425b99621c420b1c25b1fbe058c821425b82d605c47e1425783c201fa129c0931555093e04a9098846704dc5e14191812e3a8a08dc4bb096a00b206bc29f2399032e1b895ac80f7014c03f405b80f6032c128838f00b60da421581e10321032e1c7805b00f6046c90480d701960da421581e1085a220c1b483710322096c2a89261095a01fc8cc4191ac1a466208dc11b071e016c03d83690856079c0f081ed1f122b5c2e381910f565544a98834d162a08cc127960d151e2af2127c20106d20dc412d85510a5508ce1c7805b00f60da421581e703da2b5c2e381e11f122c54547909883230e3c02d807b06d210ac0f381ed15ae171c08d842d10a6) (q (ReplayFast.packedGroup 6 0x2e7c0f588771635168e26595b70b45359e25a8029029a05d40ae949d202d359667484b5155e286454b885d2b72555c1cb8aa89ac7570c3f7950296470e9c097455b87261f422a2cb230ab615145ac4b23966a151c5914d5f896a12b4a9986049aab1a542208d5f15021abc35c8b771aaa2e2a6afc4410d3e1a8c34b8a871aaa29fa6abc69f0d462a1a6aac7a71991354e12a86929a9b1ec41204ce999d2351e7b1809320a9350e56683c515c934f62d980d50a3134d61dd83b9152134966928a9507b62bf2692c3c1078a2ab2691c7c506da0dc43e182e50ea133a667490c085af007c256917b05ae110421e92690d2612dc2528723062e4b42674d0f51ec610f486f843f003e11c46918695090a021c6748fb49a4710f486f84711ec64b04851843f003e115c2438ce9a86258d488343e1896a1ddc6744215874e07ec1f0830f05fe0854aae88fe9a430ee457e4d05a706038a3e6c7950f9933d60ac8cf499f302548514cf7967a157c5a44cf589860104620455f887e10f42af854713fa534459d4cf38a8215644ff4c4f944a2b941e58b1a92f313a403485832bdd1836875860d21d918fe31f83b907a2313a4b7c06b0afe19da4b6cb6f15aa0f14577456397b65582248c56312de25b44bc894d092251fa677c837100133a6267878510264ca2673c6712991000e308800299b7170c06d85c898eb03849ff80dc97b7198c7ae474f908a504a338c337015e540a310c0871ef517960ca95dc805f198c247802e8b3b130c2b5860b0b39118605a8f5b1eb23c042b5860b0a1a167211cc16f244a3f7a017c02f008a08c400b8011001e197c33187130e2e08e423086710c422f6c1ac8365242a338c3a791e9097e17942334bdb84620114017823908c219c431086630e261c5c63a8cda8c43189c44586208ce308c4230823919ce222c6718a7d0ce118860c2862102cb2f6c0b4816d02ca3c12673c239005e18aa338c231001e197c33187190ce20c8c8cc936722f613ac3454ce5812a420a66dd5d519c5335e64991e90e8d19c632f866328f6097433891e888c308e402286631006190c2308f5d0c0e132c7f890bb02e21434a4f930488c300bc33190f8847300bc022800f0cc6200c321823919ae3d7487c8ff1217644040b8850d0ad6118266bcf5d010e024c7d79431209d334e16f8322995b1f143e08ce28ce30044389871725ea529c00887130e2e334c97a87f32a0513fe0438fac88c3130ca45930485ef22345f74239805e0bdc11c80450cc61c6428c84ff037219c42308cad199e42dc85a85071fb5333eb5590eb27e23fb2656cd271af6323e1e68dc289ff011401782310cc613fa63ac7c5002e004432f86630e261c5c3a784bf0fe22f362c095029757160ca8144ff8a3211845d58bcd21d63fac28684ff19b52f3666784ff0a0a14247f64bab8a3242dc85a8fdb199e141c27fcde90d7237aa017c66318ea00bc230d5930217120c85a402f8cbe08c466b8bab18ea338c33180110e26005c38b87c50f5a29f44b284bf0e9e00bc4098819008a13fc6588621021605bc0438f7c8217204c40c823119ae2eac63a8ce30f8a197c3d687170cc629f44b280110e26005c25f874f09fe32c4230823119ae2eac63a8ce30f8a042c0178813008a005c00880130cbe198c38987170f5a29f44b284bf0e9e323c97a935306de0da45e683b3293a152c0de8f151ece32b47774c8f8d1e2f342a58f5698eb00bc33187419f5e021c7ae473f8e7e1d046a0885d1a792eae01782310cc61c643d6881917de33722f7cf9f217232b480a410b9032198c38987172baa198c32f82311032335c00b80110e2616d408585ef0b6216ac4098ce309ff1f14009865f0cc6118427f8a7d2a05118623094790a7117be3a7917719c5042e2dc801700221c4c2da8cd710320bdc0098663021617bc31291771b7246dc63a410b8b6216e40178cd7047201143318719021646d41968c151b72323c0f68bab1de63dc46568f1a97572eac0438f80975705bc5d58c58991f079460a410b8026042a63ad1b51c12323a085c5b90b565272017c8190cc645dc66b8813008a08c43d6810b09d613a4272951114fa338c01791b90b6232c48778f5d21b2440488696b10a4a183c63a410b9032198c8bb8cd70462005c008865f0e261c5c3d684bf14fa25943e28ce31d8900be331825b095e134c01780130c86153c762950309fe148c6728f5502163d3a672c25b217657944a0894d21b2565c8854cd78cc6123a3a0c86310ea355239fcd4d1aa2217c69d45e789ca122217bca7d0e2e0bdc3f787c3047208c432f87130e321eb439f950285ef1fbc32f87130e2e1eb42f38847107a29f417b45e78462003c38c85e705d6100c206955b19ad179e420888310321c4c38b80170022179c3f796a50e81337619491988e8308e402280130e3230540c181850b0a066ca1f473f8fde1f0c02280130e7e483ca2793551032220cb548ce48e7f011400b801119ba206441f88830e7e1d0449f84bf0b0e33960c18c148e7f339439f8587030644dc60a4ce586421d2c275919899bb1fbc00782f707ea103c20682e319af0c848cc4cd586d21a3c5cc4cd38022003c271846709f24ec217bd455002e00443e1884b05ee5142667cce519b6154c66e46918d1e1a4431d884709ce1d32666d55101c5332633682bd0cd1) (ReplayFast.packedGroup 6 0xec54943e59c663884674843d06c20d641cb8a871506217454583e5090e1b82719cce9151212dc2528a830e3e21a44378a871cde29ea717ca8307262c4a715c86b1611389e436887316d5388614090ba96a3007c5a84e1f86ba464270ec441087a2c3c9108a6c9c2b585459a4da9888210f45bb922114fd358e2f4853299ab2e2c3558b76850300ec6748da905011f7e25b8441095a10f466a42818d2a0a0401d8441087a2e24910868f06ba0da43ef8e3f1ac610b458942819c42387c70e8ce900760a046d4c76521050a0667486951c2a388470f8d570ce600ec5bd8b9316261f2c1c982811d5636a2140cce9096e12942568725172e08b442a956105022e6c1b482510c6d385625b84ad1c3638526d4c719154e1eb478f873d0fea2b0c1458af69aaf355c6d48b929c3f1a543ef8e1f072e2c4c3518a6c9c431a5425b84a52baa3882712c6970d3a2a0a710cd631c3b1a6434b8b929ac7104401d8ce91c3a358a70fc39b0fbd358e34a843f172618cc5bf87651b5a1c6474e8e9f1ac53876208869519d210fc3e488770f9621843198b7b17361c643e187ef2b863aaca814d658f86342e3f78f1e8d7b02ec7e542ad9a163cf41568f328ac71e9c3364163890a29c201dc03b0d7a29f421e84410d1633a425b84a5004a12b470a85630e464dd438f82bd1aca058c70e8b7b0d321a745c991e51505387634b8d550d3e47945bf4163852e33a470a8a7d219a41dc8628f4f02c6132c0ba87312a924eb26b2c4b7094a00ec35e8a7d0ac61c8c38f8441087a1a2c5c48b772176355435591e51715158e25b84a519d200ec35e8d650e4a570c70a843f2a060f942b14e15887a11043458ea51d623acc33a87591711158e01d8ce90d7a3594ae18e15096e129439288130ac538560158017137e359e90c823a8ac712dc2528ce900761af46b287250fea10f4220868b096a00a46e785631b5a38246b38ba315fe21d434f8b73219a0f1c1e095830e622924571814b1592102c9a24d6790ba359c57c831b05162b12704cb8b10ba2e3a6b3c85d0e5a2a1c35190cc8ac733a401d86bd1aca373c25b84a50e4a1fd4ae1843d08821a2c5c98b8917362bdc430885f16262d9c1458ac307fe0c6caba8a83268a1a9c2b18d671479359621e84410d16332438c87a70c66359418e862112e23614700cd5517262e246d4c6a71505361686682d31f4125c65618ac510d22b1a35ec03b12e21af485d4d65896e129439283190c6525c625b84a52ba925662528441087e55d4336939c8fbf12dc25292150fbe1e9c38f493586b21df43ef46bd895a12dc35e86730e964b9c3a393bd126a1a8c34f8a8715f20c5c90d8aa907762c5a49ac4ad0d7a19cc25b8747277a4b9c3a58b9315ee1a9c541831724362a9c1dd8b128d7b00ec220843d0d7a21f47cf86510912096c9108b350d7229c243ec0871e951af6220843d17262e249108a830d7a1a862428b3087cb12dc2528441004a12b496382d78fde2dc201dcea900763d2a0b1cce916f6058c58982d7172621845cd87ef277a47dc7008adc85af55443d28add1e3e1fd47004163863a20d4541821115b900ee25b84a5065e419c1f28163056a00ec16b43e9896e129421f87231b9e1fbc90e42d799d2110400f84ad087a0a3c93485ed22f60bac8958dcf0e324aaa01dcce907ca12b42528ea7088212dc0128163258e1a842b98803056a00ec19787c92aa21e9478f87f50fde361403888c5126a25c41f48e0110fa359438c82d7051d1a8635090b682c70f9425b84a5065e12d421f801f0e4a1c7c33081631b52256428e86310b9605fcac3832c92b312d4252843f12b136a66748017005210f46d486d12aa21f841ce8ccd01ba16cca348e089b530cb431086339b522e5c5c9886d1625188600f84ad063245ea0b1cce902c633a400b843f005218cc28b85ef241a33322f7ce1516d62dbc4348b6682c7058c0c2834f148a287c405833f1fbd0f9625b84a5065e33a41f2871f0cc218842f74ded948a28f44348a40951f12d401481db29ed17be2f7896d887a51a22f7ca8f0bde25b4368955115d22cdc1e28ace92db385485b880b172e35ec5b745ef9bda05f41a785ef1c121b444b68e159c2a2e5c43a8b9e9c2b21bc4358b929c132c9459b886f166117be0bc801f095a10f431281df090e01fc2f74ded8056005c00f8029087a121c3464a8f896a00a40a6815d02924052310cce9277a10f4243946916722cdc42b8b3087cf35ec51e43e5856a00ec25684a51d4e110425b8025258e15cc6b38071118a24d448c8803065e12d401483e507421fd49de893f076e0f9c5478405293a05dc19f94131fcd0f9615a803b0ae6359c03888c5126a18844018ded07d238041f28e07874e4052700cce907722bdc432887715fe557c57c43e9900633a41f48add10ca21dc571955f15bd37b64018ce9067247dc41a955107d21fbc6f4cdad173621845c946219ace200c15a8ce9096a00a4a4e814b02ee077c0cc819b032e5154310833f07d2587c6f2cad510ce2b8a6e7caaf154e21745544dc38c322c226d6cdad10ca21dc5d14dbf90ba2b226ddcdbb10ca21c45d24dbb9736216c5cb4dad963a217458b4dab80ca282a6d4cda9163621a458b4da990ee21c45cf4da790ee2daa6c2c4b5005205340a48b569af735ec4348871148207ac58b4d7b948a))) (q (ReplayFast.packedGroup 6 0x12dc25a84ad0b9622441a887610e9a588418c91d31b9d0d465c98b9b10aa2e5a130cce904c20d444708e51193a38945b38b9b0b7e21645cb4e5186a2238401d8ce9104636cc5cb8b6f10c62e92712c3e704c2077425a84ad06a2238430081e702fa2db464e8b6714be281c5a28add173602ec2eb8fe0993b0d441f3826102fa2db4470803b19d238943b0435187ce09840f381dd037e0d4434a803b19d217bc411817d0b7e482473e8e5116d62b545008a57167a0dfc07585591939394643a8adf141239445a44e7d96ce297c5038b93168a2b74075837f0aa6327605d8c9c91c30f9c01d8921072e129413081e719d212d400b802911c255445d985c301c636cc5708a0b1696394605d8fda91c354c41a882791c4109861f3803b19d212dc00b84ad0052098473e87611c362384198838b192a037c9d48f1f1ca21fbc5d985ee9ca30d44674803b095a39f43b0899311c20e2c216802904c20f9c64a8017273609e425b802b087a1d1c3a68e5123da0c6411f48e199d200ec73e876104c20f9c00b802901ba0394470839517aa1ebc40f87ef1ca139f613083e7007633a400b802916ce3a0406e80e511c22f543d7881f0fde39f2740c26107ce0d4400b8029071632549cd81f1140e100421682791cff017c5414e7d973639ee42f8b929ca300ec67489931ca210b2130c4b504c200ec25288230b8a398e3d7843f0a39394625684b70e9a0c648e9873e9c4b12b425b874d0e7a1d1c4c9803b19d200ac00b843d072e47b4216824106320ddc54f8863155d09861f38351007633a425a802b003e17bc3e0839716da394471287612b1a54244c98375085a09d416c82609ca328f45cb83dd15b90f861f08e25896a12942e4815b148a21bc51945ff8bfe54ac84548e199d2005c01480dd01ca07b45ea85ee87cf238401d8de907cd38860158017072e3afa6f4c4311a9b18841964b518056005c3d68d4c86ef57fc1bb49db80be282a4c9c4b7095a25c61ff8e9891c333a401d87610862007c457d26906591d8685e8755217d1c1637e8aa28caf05ec217955707fa56e22f4d17b0659165607588e087d317c48f343e1850258821bbcf51054641b21a8c03b19d20d441f083e906320c7401d8ce921760ddc5cb880921790dde25b8441095a10f41bb8b890d161d343f78921103e1eb49ec43e980760f9e8e98aa687c300ec3b08441087a387c3478b892c422d4439e90bb06ef38946ab8b7b0f4e2fba1a8d0bd0ebe42ea17eca89166e2e0ca488ae084732dec3828b9682b708e40ad403b80763882140c01f095a276a01dcde9096e1294140871f0cc2165425b84a505021c7c33086631bd2394401d8ce9087e0ddc1a882fd07c2487217ecce90bde10c48e881ed05f90d461a8803b0bd10f8625b84ad06da0dc470d8eb305ce0b344b843779bd200ec1b08359072a0e2c78f82fd99d217bc25a8017005210c491981e5028a03741f08cfb07cd0a061a88263007633a41408e6306ee0bf41b08359055a0fa217ecde91ca20d4401d831305f90dde14083511ca20c4c6f483971ca20d4401d82fd954e0bccb268ac2850337a40dc803b1bd2387c1a882630e3250dc14086f719d212dc25284410056005c01284ad087a1b6c17e869328260ffcb268c9906b20ddc1ca8c4d258e39ac32b8b8716f61f4e42e8b7e8caf10fc10887a10cae41ac4c98973115e27241a180b30fa6399c3d7851e9cd72b7456f885d15c5399e5a48b4510ba2d323e9c0bb0a0e1f4c50442fd86a2098c38c94371bd2394401d84b7094a110400b8025095a00a421e84030fde44b464c842d07ca0d641ca92c72666038c73582fd16f62b745038e67168939ae00b802901c62afc55889f1156e399e10886bc9cc700ac00b92169cc3393c72fc06513ed37a67288de92c2e0d42106d5f90416083456c4e55963633a421f843d0c662c4c8f6886f10ae2c3c5848b1d08a2358c5834e518076420a727cb030da218ca6f4c03b1bd2420a71dcce910da0efc42d93bd15f136ae6d58b369c4f389c5cf887916dd37a618783508ca715045a745e99d3a099c74b43e58056005c331824086a339441f2835122aa4e0c1ac839b14d2396c1dc8a6a87cb0d447288e3b1c420a0467484b7094a110421f843d0ca60f94896840d0e461b6ca2a936f21fe173c6f4838510f221dc5b3913d0bd2297c5aa80f112d238ce47c8b449bd32be41dc8ade8cf307a408c43e599d20d441f28de88ca70d441f28ce91bd23944710843f0f861fbc753921c86a339441f28e21007633a425b84a5087e29b41a88e33152e39543e187ef0e46198c90e8e9705323a721a8c3e514da39446748b1306a2393c6d6435187ca394453690ff159a1c6458687a1162638ec14086f719d2110421e912d081a2c3c17594550c6a1cac329898f132a19e41a883551cbe393c58b4e5f8b9e10fc43a8b090bd22c1c4b48b0511f31ebc47c4e5187ca38846748e5f1ca218ca42dcba310b62e7a72fc3e519d229b454488711505396e3e084b7094a110401284ad0fea4b1c97b4e559b5a2c4a728c4b7094a1b4c38f4e4f87364552722cab3062a2b0a71dc03b1c75390620a8417207538ee5a89198952745ec8cc43e587ca0e4c01d8a93085938ce25b84a50da61c8a549c03b003e12b41ff8401010a46621f2c3e5151638cc6748a8310ba06e454343e587ca) (q (ReplayFast.packedGroup 6 0x53425a8149002e342c58e8ae510be2c242d880df1612049c5ab8f2302a63c42093c01f095a078c529807f024e27ba685c3310f6235942a3c861077a2bfa1f3c2fd029a09846748017005210f46b180e501ba1ebca9e8da70b620f9c5838b090a8e217c7558ead1a162c726d3c2fd029a005c01480e51acf1ebc21f85169ac7098401d8ccd159a34860428822876b15044fb9533160d0216674826105fa29f40a68d21163a217c58485b1160a02f41e18ae526de1fd404283b51f8605a477f43b5805212d40a2843f087a078ca84853719e63f72042c01f095a3ef41da815314a602147e18f7b0c4a063c7f04d218fde1f0c0a684b5094a00a478f87af0b8a44f40a283c3226e2b92666cce9087e218466687af0a39333601d882305fa053467484b5094a17146668417079e0ef47e18ae3159618948f34ccd829a12d40148c9d227a051489b83bd159602f45754c9d969a02f45714b5b879e2b7a522c3bd15f1155e3d893e088a31ec492843e790f20c2e43b8b6685fb0bf4228830b07ce098467485570c6621dc43c85b916cd155e17e845106160f9c67485570b7224863c38b6a8aaf0bf42ab47a18c6633a229fc441259d0bf6228830b07ce00ec67482fd0b7224841bbc53f10f621945b942fd85fa11441f38ce9270627ac3d0837693d700ac00b8d6704850bf617e955105fa114418583e7007633a42ab85b90f6247fc36642fd84c233a417e863305fa114418583e719d216e4470c7871b4e2d9a3c3c87b10f22e4a366c6cd16e621845b546cd90f2219c5d1453f9736219c5b342fd85fa1e941f3830b0b72114401d8ce90a7e1e1c40f453f8f4a1f0478f89210fea37941dc8aef10ce2bfa17ec6cd0c8611441308ce911c22b84522853f05fa10f454482110c8611046dd8b970dba0c44896832720b914fe2288ce9088210fc6dd853f13d529165229187151129162288379007633a4108906d148a41dc3658b97171a0c443aa91c8948b33a43af8b9691c3114467487a190e2312a366c45106160f9c130803b19d21e8431988e10d991e8622085b90f42572c5b0887916fd1e864708b6110ce24845c346cd970621c45bd445184c200ec67484410d9a114433788e10f5a18ca228c261161a1b3418583e704c200ec674843d16261e8458d86330dfa42cc836845114da0844aa88acc88a30984674845123111e862dc8a4516111b365ad82610d9a2c3458d803b19d210f4589863310de215c37e8b09163a42cc35e8b07193a4e0c3d04c9d8056005cab14b5b86160f9c130803b19d216e45848b13148b218c43a8b1d12422c5a366c30b07ce098401d8ce90d9a16e43d6881f16121fbc3b0cb1d10c62c4a366c261007633a4220863324321e9c9068a6d1cc219a2185c26100760c2c3b088231635114636686d716262c3c581886f10ae11445848b1d0d7a2c1a3d0cce90056005c3d08e4f16061b5c12047a18056005c72a845104821b34587430b807633a46d9830a8d7b10fc21e8d62861700ec411830b0aad19263da866e8aaf33a4130863286170f9c448830b06ee55441bb8ae106f21e841cd87e10a7f00ec4708b83002e00a43d48b4b0a7e282c35e8ccd01763f943248fe30dae3f742ab8b368a7f1ea45a5839b087e10f43f294d1230e1b345ad8b37171a14fc22890ae8f432b8401d88e117061e84674843f087a2a24108906d20d629141ce8bd516961f94a68906916b614fc2838b3706861b2c4918b97171a2a364ca87550f79291621f86bd13eb1ea428b46bd9416005c0148b4b199a1af2470c44111c10dde6748441087e0ddc11a87a715c236ec4f5d1d51a410dde015801700524e0c570824107360ddc5b78bb3230e2d2c59b89eb1416038c05d85571fb927ae67481e922fe09e4720437799d221ec5cb430b912200ec0158017155a0ddc4f58b83048608fc4df8279172e0c2c37f908a93d700ac00b9219270608ea470c7a70cdd0dde4488aad00760dda448c03b10451cf622086690cde1b4caba43e787ce1cf23b0c03b1b6633a222fc1c508bd0f9e1308a2519d20f9c520887714790f9e1308a2507ce00ec67487611466219c4908a488ec3098451283e72a8a27a42d88a2d0052005c06f84b5094a10fc21e870727060d7c50f8537017628bc2a18fdc87cf33a425a84a5002e10fc0148a450b9621b45208bd527061ea41f0c0dd0a39098667484b5094a0f9c13081eb0ec2100c1f088910c4a5614a2a8dec91230f841f3826103d61cf601d8ce9104636cc52243e187ce09840f281eb050200a425a81450ec244dc4488403002e07b4674873d085a0e2c06e83e102b61894a2a473d87ce09840f58029096a07940a28761226e0a040f6803b0e7a474c470831d13de27d4525805f13d527d609389f500be29aa4f7cf11010e3e12470ca95149a2a3409380751f091cf61f3826103da00ec39e831923a627bc02f8a64912300a425a8145147a297c57b81271e223e141e3808b00ea2a9c807831915851d861f3826103d6129400b828103da079401d8ce9096a10fc00f8029087a224441186250b62561429980df1cce040c9048e6b0f4623843b08a3d140e2d5405e837d0a21238625b84ad1c361d3439e9199084629f48ee489187ce09840f58029096a07940a2801703da00ec67488e11b662e5c5228ba519f6217406f8891173d23860f584a50502) (ReplayFast.packedGroup 6 0x8123ddc4c52c051eae447957884e70b8413942f78f4a0bda2fac4f90be9016627180588f53100cb294065900601923d0c4db2c0d1e7e8a494f48f3700f46a743a380820e8a3b0c2b5130104ce8b981328b3f130c2cf4575899615d22c9c0530b251ca61af8dd88d9b371c96a4655899e4eaa2eec15d0bb904b60df812c88b3133c22c4635854e49da311c6232631171623f93f085770aecb6045b3854e53022cdc62325dd0f9e220843d29c901960328351887a121a0f4c211170d01961f3806506a207a400f84ad0b362a1c1c987d10bd1166e03283e700c62cd2032c35103d233a40ad83e70b36100c0a78869166210bc1ca8e2f00ca281a2cdcba310d22e6a288c05f00c627ea1f3c351072e07a40ad842f08060ff49c18ae3078a2bfa1e4c20d14fe29a41098a6486a3053c67483510f42053c1e48acd0f3a33a458983e7160658548c386d10d2a1b2c5368b0d161e0dec108824b0dfa18d4a22875d26ed0f9e0a782fd160a00ec2218b0d24321e9c536920d1cbd0f269c187a082a310fc06d85b302a107a60a78ce9079207a41a8cb0910de2c4a0f4c15b029e0f2458e835105fa1af45828b070f360f9c0f489f70b3618949c18acd06fa02ec288459b83d20bf400b80291a0a0bf458281e913ee150c6749383159a02ec4058ff887cf0f240a7835105fa2c140ad8b1d0d7a2c1c01d84b5094a005c00f84ad005228942e5859b07ce4e0c906917f03c62b3407287a70d2a01fc05e8b0d1efe3c14221808b08ae3f621f3ca25160a005c01489f701be02e42a18ff887930d440ad84b5094a0f2417e81eb0b9607ac014801703da037c25a81e5028a33ec5b68a49143e44dc1e28a2287930d440ad83c906c6100c1fe83e715fe1eac1e28ae287930f241a8839708590f26674815b0caa10741a8839707921ca461243c986a212dc25284ad087a0f2418c874b23da1c7c1a883c9063a388416243c98b8a0f2232acb9b10de2dca2e2c351270627aa1e4c351072e056c25a80292aa217149de83c903ce07740a58bb3096a129400b80290ca90f260ad83512aa217149de83c88cab038c2e181828b8b2abc1ed8ae28aa333ec50c43518aa21e8467488690bde0d440f583e9226e37b41e58af687930f2450c83cb15290f261ef83c9144509fe114827e8aaf0a048cc4551829e2c5c674855102b62e8c6748a410bde0fa489b83cb15f115460f585ee8a8f017c504415b99d220a40ad831106a113b61458af887cf12dc25a836d07fa15421f0c43f13810d0e21e95c68623217442b8b9e82b700ec674802b002e056c18882fd07c24e0c1f38ae10f46463c73786951706110c1a18b3687cf33a418882fd07c21e6c42b815b007600ac00b918f1cde1a541308b310687461c365824106850f865a5885716890d0e41484ad096e1d1c01d8ce907c22e0c5cb8ae115122e341bd82110e5a1ef483f89970a1224941a143e1905212b425b87470f76215c3f48add16f62a0c5c4832b042218d412583e12a662d5427688b1131e202432a43e195ba0dec19585010f76005c01480e3140e02ec72b8fd11f9e248c416810712510c46188885710b22d9a188cb9710c62dba0adc14f02b633a20a7c41119d218cc1f3814f24321e9c544920d1b561b44b0a414f87ce00ec6748b83029e2e5c17e8b4b0f3e110c59b9615230e1a543658a8927062e341c0831104962b8431a821104de5114546890685fb005c21f802917aa1ea45d982fd07220f82228cb39170e110c5a643e79c7633a4438938318950bf621f85b313e909865bd8443168905463db851e816f054456880b713f902165a280bd15b900ee674803b010a36ec042803b04c233a458e815b9636215c589412786ee1d82042c891010a1e9409387c105fa053425a84a500521c1c1ac8f1f0fea05240ad816f02b23c420adcfbd02ba3bfa093c127010a0bf40a680170052056a01dc127010a0bf40a68017005200ec0adc0e517aa037201dc26107ce056c58d808505fa053401d8ce908a236ca1f3c08505fa053401d84b5094a1e943f78d65103a0d64383415b87ce056a228c4b5094a10fc2e587a90a390f9e1eb82fc82b70bf409383cf15c1053e0a78b9710f62dba0a7c87110e62d9a093d383010b0bf4228814f148a053c042815b024e333419887b11ac9056e0a78ce910da053c17e845110b5053e17e814d08a209846278261162e021453e8d650f620f9a093c12707cd021601482fd029a12d4228814904c233a42a38b17163a215458d814f010a369c0ad408584c2151c0a78acd162e33a458e885516361b3417e814d002e00a42d880e50109053e67482610a8e2c5c58e88551636049c0a7454799d20bf4228854705fa2914228c2fd029a098401d8ce9002e00a42e286cd13de155c3fa84511f4603946668b5a93df33a413085c50d9a0bf40a6803b002e00a458b8b1d10aa2c6c3fa84511f462b340728d208d9b1b3496145c584c233a4220843f23aa27bc2e28e27162e38ac58d45c585fa053401d84b5094a1ebc2e2882293df0bf40a683e9226d216e1de8afc87d312d4014814907d205122abc85b10da21845d2414f84c233a419887b11aca2c7442f8b0900520bf40a684b5007611440a4843f087a056c0a785570b6218944fb8b050a660e243ca80b90a222c1a093c03b08a20bf41308ce910460cc43d88d650052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e92188c31107ee1fb447193f896df1ccc8504b5b80ea3e721f3c6d307cd2d5e256801f169745ec34e4b3985a60b347cb4ac7a1423ecc0458f60957f110421e8d52956b420c2389096951b095453fc6cf0d1d0bfe72282ff06062c4a4cbc997159d27fe1af836f050d117e5848abb08be295a2afccf70abe15642aa8b6a8abf28042af8a08916329fc4ff88b113f929fe53f88b10a922cf253fcb4f0aaa2cea07fc4b5087e12b421e85330a6e03fc3004a4584a253c2521c37f23f253824facd2515211e7621f843d01fe14ea3c8c79d0f222b7a458c5430a7a2802382c70503a2074c584470593ee075c500469d8242466229fd33d05d109d68bd85ed257506ee841864f213d053e0a780651635056e032815b174904860dd8441087a048434a922104ea14fc34e870490b70f4458b47058d2a0d0c34d869f1c291a7629f8275087a11040dd81210d2a48841f395c70d2a1a6c34b961516511a6eb0a8b2c8ac72e0c58683d115b114fe21e84410376048434a922117121a745c983e716f61a6c29f43e7896e129422085630f4e08b41f3469d887a11040dd81210d2a48845c486a50a7f5854598431795ba0f445894275887a11040dd81210d2a488425b84a52c2a096c5988b2d0d3e1a5c59a8b2904ea1e9c18b83e78e4a19a213acb2d166212b425b874b156a1cc485f4121837604841f38239062e0c7429f827505e227d409083e7047214fc0dd831d00ca1b6437e8b1307a20efc382869d15ed1b6621e848728d22ca21f3c1bb096e1294090871f003e12b485e83e7063a0c6c8bd832d0852019455682a71ebd0f9e1f381bb0a7e09f413a84b7094a048438f843d0d7e0d4436c87c128d222c400f84ad0bda4d3cb4243e7837614fc13a84b7094a048438f82f10882007c21e83e70d261b3c319926919d242f4196885b112a06fc896946916622cd455a8b2907de32d24facb9717062c6c563814f10a627d46548b8c93eb053c4298441087a0f9c3498b9f0e561e4c1c2935690b710f4aef8b028e0b1b5c6b5863792da2b3a29fc4b7094a048438f9109037614fc0908637172e2dec18b8ac3087a110491084ad096e1d2c00f917b1b0a0c74589962b0452312a31bc4ad096e10f422081bb244214fc18b874b0242129438f863716ee216c55f4637887a11040dd92210dfa2e3442d8ac68a7f048425b84a50e3e442411cc239155a1c14553423984721c0c37f8b82824306ec25b84a5088212b421e812110a6053c032815b16362e9418e831b08061c9429f92210cd21d2c3bb884a8a7f12dc25682790d9253ec31b4121837610f4090853f0daa51a4598453f972e110429f831d19922c4c3da8c4a8a7f2e5c25b84a50e4a2a9c29f89ef87b62b724f5cd451f5d048609081bb088210f48d989f513de33243c78485087a11049108711166a27ac59649ef896e129421e87250a7e432cae39615166e27bc54d49f5837646cc09084b7088209e436486d512da2cdc59a8b2d0f2227ac54d852b0f6a27be1ed8ace93d70bc418e831716062ad41c287310f9e52bc3b341218376110437b812104f21b5433787b512da2cdc567870315360c744cbc3d11605048637b843d024208b4b0a8711166e1c0c54d48598e561d9a0ddc86d0376144621e84870a2106ee0dd885900ca10a400f84ad2342263e03f832c93031cc45c749738f822d22448c3d1077e2b2a0ddc89103762164032843d08820c9c44a912d06a21b7a448c2f114fa216403281bb064e21b434a8853088210fc3e087d70f1a1f9c448888512e60d440318b0316720fcc220843d29c652648618b2c92e710f4491c487120f018c59848918882216403281bb0fae10fc44c91d5087a0c9c8968329120e110442c806503761f5c21f91d515ca10f4193912d0fb60ca41e288911599241e03287db087a0efc1e88acb1123500c968486d887a121ca348a708d3b4ef444a423f94d20f4453641bb8376058e21e825b02c506ee42c806510a60bc425b84a5088210f411f82070d3a1bdc0dd871f0cda158c3c7825b09122cc459a8a350f33273c4dc876c8d3b08fc10388590376081c090843d04b612245948b310dfa442211fc4b7094a00ac00b869d0f3208fc11d87250a7d1e6634e885905e2110400f84ad087a21b48bd82df0c42096c244912b16622c0c5968d550702092c137890912e60f44567823516521e6437e8e2890db0af442c8065087a21b4491880d120e42f2436c4b5094a1104015801710da22442e491a70482336caa38b6d1139248e85b843d04b63e547ac4907abb222c67ca8f5e912312d425285c310db18a4196469da0ee06ee42c80650d3a12dc25281bb10da04842b18e010e4921b65bd86a316ed158e22085628377216403284b7096a1294220843f095a00a421e87c50d1e1a2c1b7836506d20974040874d12ea4c240dd8327111220dc443878d27b21ecc2e193bd277e56e47858a410d7228f234ec4b7088212b421e869d0d5e38fc5c4868f0d1609743a68887064d216e00f84ad087a0b24398917b219a57d47ca8f7690b32a243b0c43d00c6121c59b4729807e1d82099c16102650d9e1b38728824f181c093473d8f4e1cf22afc5530abd215e1cc8c5e8c9b0a6c326482d8992301240ec40317891fa621d8a428fab0f5469b47d190ca393215dc03905750e261c487d48f7b0e748df4205872a) (ReplayFast.packedGroup 6 0x8264fe81d116090626079843d0312248c5414189895a007c0c48b4a83872dac7348aba831301741c581c300ca0cc409083ff0856466400f84ad00fe06740c441c3896e129438f94030e49062609b8bd51d3e4f5a0adc2332115019602e80f3024212dc252827f0716056c541830d00ca29920adc05d01e609fc1c58121096e12941838313154e0196a01871f058501760798121096e007c256805d04fe156c09583dd078a15440ad831305f62bdc0328ac282b703cc02e855b02560f742a883c504fe048425b801f095a2a0c53583e700cb0ff4032412b94d20c4c56e4065a77a2c2c03f822319260ba202ec189040e08e41f28695061e03cc090805d15122a0c5348a870f2221a41bf87cf139e27444dc88ad00ca0f741e28a1514d60ff466189ed0256070c5858a4a825711043b686f70cde53ec3d9945b14ea517c525406581e608fc02ec30f00ba2e7c56f885b061e0174090805f02b6282202ec05f00ba0484031876102b60d444cb405d80ba0f9434a8121061e08e403180650ec21e4451a89cf137233a44f989fb0d8e04ac44483d113ed04ae5028a07141a1cb43b5405d87ca1a54090830f0472018c03287610f2228d44e789b913a233a41c38189040e110421b843d113a224c20185ef13e6281c4fd8209041e1b1c50290830eda4d5c848805d0dee1bec38091670e561cbc398866f29f604dc4a087b310a23e5c464894d113e234c4fe85cf294a565c277812b0fd6163c2bb45ef8242056e00f84ad2332095c60f406590a618cc2f7806502b6100c4ed869983da454a0c4c23907ca1a5418780f3024206245448b9715c22e7c0318b370d8e2e3412596491212243c49289d327f2214c31985ef086207b46bd8e891415062611c83e5061e03cc0c4806510a61a641f28695061e03cc3508a83150e1e649fc46a180ca214c187869904720f9434a80f3087a018c35093f9139e24344dc9649048e0d4459888590d991a861bd806510a61a545c98b350d8e2e2c125826f121e26f43b383c50e5a2be49de8ba283131a545348add15c22b7c0318189159e273c363890d15b6092cb2446998242420c37b82ca8d2f00f49ee423981e6048425b84a50056005c38f8241047119963cb8a428ab703cc5448313172d0f9e189830314cd0f9607983e507cd154650a831314790f9e090830f01e60f9c18b909c87cf110421e868f0d16020434e423f847e2a2218bcd5715022e2435c8b8a861f0c3c18b80f307ca1b440dd896d062629c21f2c43d2c2a058c12d831316610c5e18787a70f820484220843f1d421e341f295610cd2081c18b43e582420c3c00f84ad0da225b460f9199166e2b3c03f85ed078a065c8d78ae8862f04840158017003e12b4014843d062e122412d8b37159e46641ee83c500fe1a345858ae8862f03cc09083e520bd08e616382390792418a187c0f30056005c12084b7094a1c7c09082c101e600ac00b8241096e129438f8239079241e2156c4b7002e009400f84ad005210f46498c8d0e8d09fe13f8a83061e2c4a13fc313062a29b20ddc907150503ce0908b5704a206ec2ad827f055a0c5c1ff83e7045a007c07986fd15ba0f741e28a3d0aa22bda079c01f15b20f741e280f315e6154658582228623488418843e796ae0c5c1ff8393055a09fc2ad81bb00ca048411c83e70cca224c03284b500521a5c215870303d607b40f286291c2e05142a8466584720ffc03284a5088210fc21e912d1112203421586970e062a9455489f50d3e475489b86650f66511c87c469793de2a9a18bc27f0ab606ec18b86d50e060f54589453f8d2a1a943504317855a156c0dd822d062d14ae00f84ad0a7d0ab65ab81bb0d66048413f855b0dee0b1c8cc8137055a1b5213fc55b04fe14aa079c02b002e007c01480f30dfa28f2324c4410c9114ae25b8441047208bc3da852a84ff0e345ab8251024209fa2adc4b7094a156c38f87250d2e0e34a014697894a12dc2ad81bb00ca1a5c38f83e7112a4ef434c46d5952e0f4454846999122350a34bc6970d662d5a34bc4a5096e1a5c11687250ab51a5e25b84a50e3e156e090855a8ac71f043e188948ab72f145e14317847208a418b86fd0ac50c461888b890d322dea188ccd50d2e1a7c5bf41bb86a210f42208b57062244b45cb81bb062a2c6c1868aad02422cdca98843d04b6302c359431196ae12b425b831104a21d1c3ab896d166d06ee1888b5704a2048425b84ad087a06ec3a387570ab506ee090843d0376156e59b8ab5212106ee5ab81211d4212b425b83111c361cac5cb84a52c2a1a5436a86d70e3e2e0c5cf87930ab6214c84f81bb26ae08e482f837f11c5156e2068ce90bde1af42ad4757888210f453f455b84a2007c014814f0ab60e4c0f681e511cd0c465cb8b57024212dc2528441087a44ac5c683110e5a2e9420682ed15fa1c7c3ab8bd5826e58448454757972e04843ab8bc5826e42f257ecb57172e2bf4256801f02422d5c220843d22562e345cb83110e5a2e9420682ed00fe1f0c7508c791416018459b86d509090c4609090a106222e5c5ab8afd861a0c545568b1b045a1aca188cb9716ae09440908311062a53c458d48e384522b82188cb57088210f48958b8d172e2e0c34b84b7094a1c7c1288121212a423485590a90472193caf6906515fa08a45708475166e1b5c5cf8311250e)) (q (ReplayFast.packedGroup 6 0x44f48d285cf047d035e02e808d111e33a442e8065062600ec35f81210d2a07a413184b7094a110421e82810f5a2d4436d82ad052e1c8c3d580d7225a0f6452440d7852e0c8c06b42ad8d2a223c13182ad08061ea4a2a91a52cd6173c160809119e50b063ca946d1cca0ae44e38ab906aa470c4c642ad99d203e4557946d1cca2724156812a8503223c674885d0f2a00ec35f81e91aca03e4a368e65050227240958aaf055b24941ff83191cae1a6450640f98ab203e2140cd6510ba110421f82b904960f047048aff0f8a1fd43c641e9911e33a42208207106a0a040f487ad0cde359438c8e6b0416373a140c20708822b7c108820b16fe2aa40e1c7ad10090486032805d011a223c01d86bf19d2098c17b820d0242081c41a81c30f5a07a456f821116fd07a61038835111e33a41c3885d03d2100ca2a913d234a173c11f821114b652cc5a9423f949e52cc56941e983d239aa0e1c207088235943368e6b04221f4c5c3412180ba01941318313011a223c01d86bf05ee0834674812103850836220843f062e4f643e2828b0f5a47820e1c05d111e00ec1a182f70d7e33a483b8b511aca2e8c156828b1c121cb48548f7700ba35941568ee1111e00ec00f84ad0092115c88e85ed050218848b6895882430c4c13186b90f2a217483b8b511aca0a2c704824b00be0ae407cca0d0a8254cc5ae408d80ca0c4c02e8a7d029e048435c879501f2070c64389cf121a0234145820d2c92018c125869a841b0174032808d0882081c41a94df00c658545948211159d023603281210f2a01741898a7d029e03e40e18c87139e26e435c84410eda1bdc11f82072b96053c02e806502421ae41898a7d01f2070c3ca8c87139e26e43b686f704c608fc103846b08de20d41c393570dca1cac67488030882007c256843d0db60834895829722f62574b088f9f0852023481f423f86261ae43ca838726ae1cac64389cf121a098c21e9649048e121c36641c390ba21d45b940f98f2a1ae41318501087e220c3d48d6519d200ec3d687b116a221d45b08ad50886084459290770db659ac0e1855f0a8203e45a74121829e01941898a7d04c6017400f812111061ea46b287ad0f622d449ec8b7f15be084483b905f2cd649a45628f9100ea298459f85108243053c5b58065062629f4131805d088210fc5d1886319d204843e2828b0d2a08fc0dd91650dc10a2e220843d055a1a2a11fc065062629f40a78b6b1746218c674805d04c604843e28441087e1a543638b7f03761e3440b87b116a22b7c108907320ce141483841bb888210f43f387f507f22be456283f7296904865d18a7d00ba12dc2568747062e2e2c39690a11d96442c85f8c470dbe443c23780491ec1019625b84a50882007c256843d00ca214c01d886d024206ec18e831b24d21d2c91086c90d9e1a549a486d928d22a6c22b8b310dfe3d7a0ddc99325190486429805d0f5204840dd8a450256214c09081bb095a007c1648a9283771f2402e87a9063a0c6c6e7956d02560a2c57b885d15fd04ae6df8ac282430174095831d024255b418d8abf0f5206ec5618ac515922b048f2872d04f208fa0ddcabf0f5206ec13ac27513022e6a13ac7330e6a2e22090c03b1552479436b86d3024106ee11f8279037508fe15382a11e7506ee17b84ec829f06e402e412b957e01743d48393003e12b4b26842d22f610040dc8b9317162e8c5628a610e5a0c0c5ad41219546110c54d409183da534a032c05d19d2220c447888d01221a540908a8b14f62a1c2a987cd13a2262c09581bf0c3e01942eb8a4a82570174674888f0122048453d888d150e154c34a8a8311062a2c25b84ad02561d1c540872d21e504ae674888f14f6223454385530f9a273c4dc8a8311062a2c220843d02560bc43b5872b0e6644ac533412b99d22a0c4418a8b088210f4095912b14ce0f9c5b7412b99d2223c53d888d150e154c3e689cf13722a0c4418501096e005c25680290e56264c3a6876b061a299465b8cbb072a04ac4f680e303a602ec7e2412180ba33a44478883096e12b41c9814f02421f1412a8abf13261d3421583930a02005c00f84ad05ca01fc9a781e103ba3a147538a131ce50486674814f03764664210805d110612b425b8747003e04820ddc05d19d2220c25684b70e8e053c0dd832c8473311c16041bb803e12b413a418996c22dac56a87931485053e00f84ad08520622048c05d19d22234441801f095a0244214814f03130c6c2f4414f887a1104156868b15062a2c18b8a810e5a442a048c05d19d2223c44688830122109c2108163087a1104156868b19d212b40a79645031206ec11c8b9b16ce2e4c5c48b7b0aa61f344e3899513222b0c1768251269e04dc7584239a13a59c488441bb86ca0a1a0c4c05d1d8a3b0c623414f80ba11043d686690d76311c0a78e231d45053e00f84ad02434aec8bd4091887a110402e8883055a1a2c446843f01220c5cb2283930f5a19a4336880f0322540c1b1842a8123007c25680910bda10ac1c9816281e7076c03f40658b9e174c3ce8a7680bb03cc0c4814f00ca017409084b7094a00ac00b801f095a00a421e848712da2cdc581909f0e3e1c9411a869d00fe307c0dd83d70d1906ee0ef9551113903ce37b805d01e610f424381bb12da2cdc37e870316522a6c119c2350c91083e58281cd1459) (q (ReplayFast.packedGroup 6 0x28f202dcea100ba005c00f80292a66359c5178a2d0a7a3f5c7a180e5010e1ec47cc8d652862429c5244025804a007c25685ed02410096012805d00b6223c2ab843080b7009402e805b085610c40758359188e094c1658f4a80b7019402d805d003e12b407c8b3d145a284c0958b4d016e07846af807f011502de00b802901be482405b8fed02ea3c02095c06501f2284c02d8a2d004a01744419455085a49fc0cd812b19f503e6012805d0f5e03e44418d6506b210b207cc01f095a048412b84ad003e03e4090917b00ba0094032812b085a12dc00b802901ba07c4198819d1a961d1c0a78c4706e20b9a0a7c025026e17fc16190bd2c222a9a095c01700524a2a090c025233103e6731805c81d70d841b6842a81af12d401487f5102205247854025804a10a46a6805d004a223c53e84291106019402d84b5095a00a421e80d714662cf454f87af00da03ac0e581c1140203e452b40eb888210fc72983c70f1a1fd457740d780ba00944478a7d083e10a403280d7143203ac02d8065145a009402e888f110612d42568029087a074c0e389e9142203e6a9e85fb293a06ca06bc4b5094a00a40e78f272502401cadd4025804a33a406b814f01f2218c42e8b6a81f339ec5b340d7804a00ec35f805d01ae1ebc6b28ce916e62e6c43a81b91745035e012803b0d7e33a402d805d167a2d144318875169a2d2406ac7a51ac90096032805b00ba00940488b4d145a100c1f480f915a251ac1e18aea81230174042c43f11f10096674809110ba017404280251045021602d805d0b620212012c03b0d7e016c02e84b7094a110401284ad01aa16c44b992c681ab00ec35f801700ca016c02e84b5005202fc5a48a2d2a8a396c06f814919f502fe6b3805c8123016c02e808d887e38ca032c05d002e10fc01480bf011a00ec35f80650b721eac048820b268a534c62480e280cb023401d86bf19d2019405f805d00b62cf43d785bf1aca208c5b9820b085e0e5c5b5885d16cd0236032805d00b610fc44781211679019605f805d00b60354032808d025610c444180d7141a2abc0e9830d207904ae53e812b03d2023403280bf00ba220c6238a0d03a63a3a0f4c05d017e29f4095820b011a01940f4842e841712dc25a84a508820094256836d07fa100496395b88257023402e805b041604ac20f8403104616fc5a6420b811a01940f4c39303d104ae04680bf00ba016c21f842f110604845a6408d80ba10fc090805d00b604ac0468ce88257016c03289fd03a6035454e80bf00ba3a2c075ce8f1e4e311c5e840658c0e02fc02e805b28c20194568820b169a08fc429888d19ee2d24a70812b138e48ec075423f969a181c25a84ad00522cfca69860114aa0ff40e385d702964024575420b9106536a06ac0bf00ba016c11f820b072a518465b824b10a6220c4468065168a0f9c1378b4c80cb0354032426f94ea2b4455b8e771691092e105805d017e016c25a8b3f29a60ff420195b90b7e04ac5a6420b817e37a405f8d4d00ba02fc11f8441002e10fc014820b085632ec1b08359188e0b1c5a8878d1022582c0c2423f95f60c74660820b86da0d8c102cc47058507a600f80bf00ba07a444187a9115e10c20f4ca0d0387017c54540d79736220c06b412b9052181c25a84ad14aa18040e385d7209903aea508aeb2426173c2e9879d167501963d78064817f01740f5805b017e2cf42df805d00b6359c59e40bf83d612b400f81dd00fe017402d84b5087e02fc41486010242022e5a28a5510c6175c6748f5b1f5a10a4045909a817f016c02e80bf0662551c3d88d65169902fe02e812b03ba079c0df805b01d6214c441888d141a2b8c05f8ba311d2274cabd40eb80ba03ac095c1e703d610fc0dc855f02431ebc2df851681d733a402e805b01ae21d40dc8ebb16922e8c3d78d6481af2d145cd87ef196102fe5a68a63141a1ebc03280eb06fa47ba046c85f010b06e45a44065887e16fc28f405b80ca021402e805b28c2144202dc05d010a48242808017095a00a406f805b192a03dc1964085802e140401480bf01ca0484509808d147a02145b385971fd902fe090808d00ca017405f812b01ae2b7402e808d0176281c0f381851022081404680bb140e079c0148beb1c0504ae046806502560e540f38b3f03d210ba05fc05d0242023403280b3017e035e2208853111a2b745b38b930f46154c521820701ae08440e18b7a817f005c014850101c6079c1ca842f06d602fa0f4c3ff095a007c03f8121011a2b0c52f851b16cd02fe00b80290a0202fc07141218a02017425a80170052223c09081eb0b7202440c092dd0cad0486280805d002e00a4090920901f2037c1b5805a8243005c04680650a0200a407281210257017c503412180ba223c1ca81ed243d035e56e820b154d023602e81b90119024602e81eb0b720612046c1210d2a0194189805d011a223c01d86bf03d2035c0958adf06f608fc02f8091141108fe220843d06d20fac1ff89930802100c562869314c2092413a8075123a09ba095c0d700ca0174046850101f20dac02d854681f34824447801700524d148b681ed01bd035e02e8065011a0c4c447803b0d7e048434a81e919d214041c3879510ba035c11f87b1241220d41c58d6501f2399415c812b048e092c1ff8e09268a45b43e2946e847f223c571840328aa) (ReplayFast.packedGroup 6 0x33a4012808b00ba5adc94c87f50176075c076889b07225544103812128c2286487f8233142a0c9c51b8be90d5e091c485412180b629f40328ce90052017404580ff1ace22c405fd0f1216a3d5c0d09048817701740128b0915de0ee456a83bd077628cc54f946121fe280402f8a7a8053016c53e806519d2009402e801f095a21fc6b287ad0f6202ec0148b6b16ce2b545b083851842271c4e98995127a0ee4577936f22f60c9c55d8cc7154206fc3828b6310ae117a014c0bb00ba016c1788a7d1aca1eb40328ce901161fbc542887f03ae00a405f8b49168a2d0465a83ef07da2adc9b78aea805302ec0eb805d14fa35943d8806519d2022c3f78a85096a005c2568029024204ac2fe814f030a54cc071414f896a12b42fe80252a6607d2095c0bb03ae0484256801f00fe29f40328ce900ba009443f812b03ea053c9de8a8e829f10fc21e81130a76121c2a29534825712b400f898e824302ec02e805b05e229f46b287b10f5a0194674802501161fbc542887f096a005c01480e503e605140b29137200a28f45208a3714460e9465a40bf8176075c02e805b05e229f46b287b10f5a1e3c0328ce9004a5adc04587ef150a21fc00b801f0052103c05f88510e5649a409080e5025605942cc8a3d148228dc50f833d2a4104ae00f805d0fde103c4289269004a12d401496ad293a06f2090ca7d002e00a421e832d03b6038c2af8183032a121c694825b199e42d205fc0bb00ba016c1788a7d1aca1ec43d6806519d2022c3f78a8510fe17e405f8121030206b41964121802e00a40ed819b250502fe2e780170052039405f816501ab066c67d40bf947a290451b8a2f070a1aac65a835312d102ee02e805b05e229f46b287b10f5a1e3c0328ce9004a5adc04587ef150a21fc4018b0916262c5c5828b0d159a1aac1bf8c210aa64d5c4e389cf13a21cac8e189b913161db437f86f90176173c420861f037e071c09689eb14a602fc30e8a24817f29f40c08185035202cc89186e1148642d4237895c817710fc21e8851289e0dac529853b15e22c1a032c02500ba02ec06a80648117009402e96b7188d016e012805d087a022c67496b700b62c4c05f8c471d423a9c75e8e591d6a0c34b518eba817f016c16180be8173009402e82ff062a4dbc57b405b804a022c67496b700ba016c62388f11d41018656e946121fe39fc503405b858600940458ce92d6e018402d805d01d63a8462380b90f623594412889b16da05dc0908a95024f0e9c8084121854e3d0205cc0eb004a022c67496b700ba3a846238061037e016c01580171a6a02e43d2873d104a090c0938a94817303ac0128ce92d6e01747508d35188e00ac00b889b1aca1eb412180b9024e2a9c551812107e232d2093c3cd13862b7437f8ad882432a54a508a4c81f31e5456840ed87e60fb457f408b804a022c03240b995be0f34554406591c20194584408b90a6009402e87a523b202ea030c0610172022a06bca6d00be27da05cc02500ba02e46b280bb824e0ddc58440b99d423a2c75e84191b85022e674808b004a0174b5b80bb188e02e405f80d701d70c2418a8aa681af075c81e40bf804a2c4c54b830d0552056a05dc8f71d4102e60128ce92d6e081402e40b78e561cb404bd12b161d022e0128b0916ce0c5460f406180b6009402e878f0f5e1eb43d287b100c21c1405b808b012e214c40a8185016602e40eb8b6115aa06241038213058e2a7a05ccb0d159a290c1038213058e2a5a05bc025162e075c5b5409799d2018402e87af0f4a0094382808b016e186485280971ec902de01284171611022e67b9533016d018602e87a500c2022c0128ce901720c2c58440b999d2009443a88791625022e0128ce912422c5a030c05d0f621e943d7805b002e00a40c280e30116018467b9533016e2dac29e8b58816f154c329408b80ba20543d887ad004a00ac00b8acd016e090c54883090ac23c82030d04100ba061440a87b10f4a1eb4012802b002e022c58b8b7f00c202dc1218aa9061240d205bc8150585022e059805d102a214c3d6878f004a290c10382c700c22a8c1e68b0c80c3193c82b405b804a017400b802900b61c140fb808b10a601843c787af0f5a1e943d893a9102a157c0b289e9145a28dc5208a1f01763f0c7e4864f1485018605c802500b61c140fb8e8b00ba359404584b5088210fc01480b7144a27a452480bf188e1e3441287e70292401407f8383149212d425685fb145e152407685d3106641140308cf520b502fe25a84ad0f8e49ac74a85d3145d02de045802500b61c140fb8e8b00ba0644220843f016d02e6045802500b61c140fb8e8b00ba110421f8a331d2602de06b878c8117009402d870503ee3a2c02e8ce901162c2405b8d6506ed02de519802503ee005c01493a902c9022e674802500b607dc382805d002e00a405b80bf01be022c3d287868117219c745805d0f0e35945b68a49169a327404540b7804a016c0fb870500ba359c4fb8a25002e00a406f8b050b2e02e47e3408b8b2e3f1a032cb1710ea2c4a02dc05b0052017425a949c80b7009402d8f0b144a28cc0eb8aaa80b7017401281f3274e12d400b84ad0052016c67d89852a66359c07287b11aca17ec78c806515de2bb42e98afe80cb009403283bd1611019601283bd160e174c58e405b804a2894519805b062a)))) (q (q (ReplayFast.packedGroup 6 0x2f420d893b139614fc9fc40bd839a071451e94a114bd02ee031879700ca0e1400b88530e5a1a7c9ab408b80ca018c1c2801700520174440885315ba2b2c34f80bb01161dbc3e789d3127a106c0e681c5143e528452740bb870a277c4f289cb127a1f3c20d8795039a07445688a1f1a7a27ca05cc06507e6018c00b802910a61fb41dc8add029e0e144ef89e5139624f41dc841b15ba0ef40e8869f143e27cc3e78d3d01f1018e032802900ba222c0318adf00b60194014805d1116005c5c983150ce6214c220843f06661fd49b78ac501721e343d6964519522dfa031c02900ba22044458ba3002e2e4c3968065062a214c220843f06621ec40318af90fea1e3405cc36d0765018e1f987ed1062279449e80b907022a1c87f83bb1551005e032802900ba22044458853002e2e4c5d18b8b062a0a2c34a81bb00c502e620d83bd03a22904a308a0880c700a402e888b002e2e2c3e28441087e018c56f8331016f1ec43c6406380520174445801717161f140328441087e0ee457c83330f1a4dbc00b802900ba222c3d68b7f00ca2e4c18a8b8b11022e8c01284b7095a1d345628abf0e662d441938a870422419200bc065005201744408853088210f400b8b8917360a2c1f9869500c62b749fc89c7247602dc05c833306ca2bdc34987ed140502e602e802915ba22043e28065096e110421f84ad0f1a1eb41e68aa707722bdc05c936f0e9a2afc0a840b780ca01743fa88a480c70174014888105161a540328b9b07e61f141c28853004a110421f843d06621ec43c687e70fea204457b8063138e274c91d893d106200ac395912b05fd018e3e78795230a2d12015c41b077a074451e9461140d005e032802900ba220442980b7017a02ec05f80f50256005c5718a6907e600ac56c8a59196a271c0e681c52476287c527808b29421fb4565402b8d8e18da00bc7c50256019402e8441087e0ee400b87ad0d8e29f43c687f515d2018c535401790a64fe44e48925025602fc07a80650052017444580250056005c12086e108de056c19483c929fe417479883cd079e567c50c85b920c1056e07a806510a61e5c1c28441087a0544895872b26ad0546015801704821f1402e8025064e3a8411c412b817e03d455f86c90e5601941c2885302562b643c9935682570e143cb935681eb0c5403240bf80ca017401280bf01d709fc87f80ea817f00a402e888100ca1f143d88441087e0cc43c687f501da0e1442980bf138e274c91d893d08361f143d88441087e0cc43c687f501da1f9c21e81cd03a2071407a9461141a2e7441890c313e103d63f38a4913d228445ce838f01ea456c50e412182a20f844f440ff804a01741079461041102fe02e87c50f62110421f83310f1a2044032838510a61dcc3e78795230a2d0436386c91642018c53a40bb816e01941c2802900ba22044298b8f062a0fcc05d8adb017e106c49d89cb0f9e1e540428b42817b02dc032838500520174440885305162e3c18a83f301762b6c3d880bd13a624f420d80bf839a074451c9461140902f642984410ee61f3c5bb87950cd22d0c40c8d6681770e149fc89d3079e0ee449e8a3915ea106ca5081c514b902de032802900ba220422086950d561ae41458da915021eb4334866d0e3208bc55283cd15b50196014805d111600945898b1700ca1a5434f86b91c390196012885300ba00a45898881163a01944458b17017e110421f80bd0f1a1fd457280b713be272c40880bb0f9a0e241da40bd804a00a402e8881163a222c58b8b1310a61eb43d88b0d159a30844e38995247602dc57280bd161e2a849b78ab2817b214c012802900ba222c58b8b130f622b343d68b0d1842272449287af160a03fc53682111cae53fc4fb80b3017a19e451240ff80ba00a4440802510a62c4c58e888b162e1ec456687ad161a30844e3923b016e2b9425b84ad157e4dbc3a640bf86620ccc5668ae506fe1e5c05b89df1396321c3e786950d3e387205bc7ed07ee110421e8b9d106202dc5594065804a00a402e8881163a2c4c25b84ad0f8a386c587872d1d66019476d8ed7004a017428280bb9ace2c12032c025005201744408b1d16261f14587872d0f8e2c1c25684b71c36222c58b85b1160a150476b4029805229f4032402980520174220843f19d2205c4088a7d0f1a0094b5b8ce8812f017c536408b82b62b72030c2510a55016e1dc8af88053009402e84b514fa0194674808b00524a643fa806100b62c2457783b915aa0ef451995b928c207d202dc4b500ba29f40328ce9004a022c01492990fea0184256860100b6009402e80ff1ace02fc4588121012e0ef41dc80bb0a7a2b44a308a2c817728bca308ad2812f2c1c29e8b0480c3017402d82f114fa019467480250116110401492990fea1f9c44d87a5087a01845898b1d15ca0fdc05d869507f25264a718ab30e56025a05fc60d017d02ee58e8b1308820a2c3348b0f2a2a2c32030c05b005229f40328ce9004a022c02e92990fea02ec0eb8061017e048607f8d6715da14f4575406180ba0ef41dc83bb024228f40308aa68243016c01482f114fa019467480250116017494c87e70fea02ec0eb80ed0242287c09589f30706106c49c923b02b72b8c0a7c441087a2e744188ab10e561cb48958ada825710f40ed903f208e4e84793412180b600a41788a7d00ca) (q (ReplayFast.packedGroup 6 0x30221bdc4fd01610de6a14909d04d6417a1bbc35906ca0a1c6ce43738416005c5e6437186d247a45cc435785363e5a1aac4eb26e2082a1a9c1f303ee31e419243518426327a1a1c16f1ff50cf628a93d48667210c5e9427f899e09fa195d4b1102a095a18ec58926e50c6600994c485871bbc16143178dda588a188c94f08a90c3e04f8159018d0c3643c8d76861715f40e0430981365252183c2df01f24de2000c14d00010c0e057949485ff15fc99641918cea064217ec04f05da0bee453849f2a190bce01f88a085db056404f81fb074e228c47792b085ab20646db8c6e858f5994a0841a5894e128c42381a50c090a2e273828a8587160c0e042c189d20ea215cc2f31ab10abeb3e8585035a143a156c40f28250a2e2c186f303810a0616a95ec82c713ac37580ed1c36058a097c8ed122604ba13fc6eb26bd09d61d38e8684df104c20b90a284c315e427481c084b30b7c07c425789ce072c124424d867e0002125c67d0c8109262738e1b22ba07020a9c15325250676027819c848f2ffc1964017802e25e211fc01718b908e600b87fa8467005c6194215802e16d2109c0172899040600b8100841f005c5fa420d802e45f2105c01722c5082600b93cc840b005c8ac41e9802e240a0ebc01706ad074e00b93c483a3005ca9341cf802e4e2a0e6c01729f1072e00b87f0838f005ca2941c5802e503a0e1c0172261070600b84be8377005c88f402d802e00b20dcc15f200906ce164821a83530a9cacf419d85a61ba4659419185360b3437489ac831324640b2c2a12629058e00b84cf22c612ec15f944882b745cc4a693251d9217320a8c3a7013e4b6a0a7c7ff076d04ae00595f082430cfc0ac8214822323fc8b9829281ff064c3f440f98f8a5b32076c6eb09d6194470d867d01d903d69e98c9e81af035c9e840f182ea4b2a076c0170dd613ac03484cf19024dd206bc4eb0dd625ac16f82bd04f21d3419087ef110647da02dc197095e4abc0cb805b227e3d4a02dc5851eb613540cb804d0afe3d6406b8f5f09923d2c09b847523363d84374805b1ead035e2c485870972129c2578e591cba065c90e871f26de01fc89f80d71ea503ae0bb8b1481af065c2bf8f590b0a3d6c00d8143029a05dc7808f5708f218242928507021a1242064c1171ead030e1db8c14817f095436491e8817b13e427d93b119a102ee3d98d1e81733f5c05c90870a123f6205cc5050a0e3f4a04bc4752121000606480010185024626782ae811b0e3411795648117387c9fd4085802e096412f802c80cb338c8bc94a280c7005c95a940b10990186a5191e919c5017601c969680b710ec2b592f28077063c3078e8c805709443a5402986be4af2012ce431ec200347a9401f91ca044200bc02500562c4c02e801f005200ac5c9805b002e00ec674886117361afc6b2405b8d2a110421e877d0f5a0c44106402b8052007c34a8017007633a4012805d088210f46d686bf1aca08343d692212c8900a600f8695002e00ec02e87a52c2a24d491b8d650686058c1458b310d462cb200fc017007600a4012805d00ca007c586802b05fa551458289f708862c0c8c3809680570094015801f159a0cac0328b0d00c2005c01d8ce90052017425b84ad1b5a2c5c3f7913d0f720dfc0318a53160a110c58186bd160e03c44b485410b9e51b4907884d138e0fac20687df173224a455986cf049229b200fc06500c200ac00b803b19d200a402e8877062a1afc042913d1aca018c3d28b4915be2dfc530844306560de41f88b350d7a2d643df80f1003e022c5c5808d158a4dbc02d408d849a1cc4496408b888210f4546401f80c2005c674887700ba00a40158065010a44f401d83150d7e35943d28a6116fe2b7c256801f00fe0094220843d16a22a1c10890770db644b4562832700ea3e32042c01719d2219401d8029004a01746d682fd2a8a1144506918703850196030802b002e00ec6748029004a0174220843f0f5a1afc6b28dad0f82551490c878d0fea035c4328ae307722bfa030c02516260174014801719d201845c98861173644f452f802b15ba0de40318b450d7a2d5407889690b9e479c4524063812200a2030c017007600a402e82fd2a8a281c03082611662461c73f406180ba00a4aa28a07002e486473f402b802e33a4014802500ba0cc43d88d6500562c4c5cd886106e62e4a015c05d0f620cc46b2801719d200a401283731b59005e02e80291116005c03087b10172022c0328063070a214c04283f3011a106c0e681d1024203fc3ca802b0e5a4d5a015c41b005602f205cc67308821a546ab9645045e19b2046c939247624ec4e5806507e6018c1c2801700ba00a442987cf0ede1e54418872d0119022e030806500ba0094075408580c20194031838500520174440885317360c54045808513a624f420d81cd03a22924a308a0c810b018c00b802900ba22045cd869f00ca0e1442987cf0f2a02145a6408b80ba0194014888107de03b49b78ac880c3018c00b806500520174440885300c22e6c571869f062a0ee457f808b07e2298ca5083cf1491022e9fc89d3127a0ee457f838508360f3c0e28a492942298a030c05d0052022c012827f05e212b425b8881002e19cc3a3806105fd022e03283f3017202ec04540bd817a2bda05dc06507e6018c1c2801700ba214c21e80bb15ee) (ReplayFast.packedGroup 6 0x36041d3856f02c248bc8d780e91b3e2eec68a8d910ed20f541c189b703fe007a1e3c0b51eb23c049ad81730a1a31044a089471e2623244a691691f76148c1e38f63101611842d384e707c50f1e02784d90852275c19283c71eb50fc645f82a72d350fbe15e80fc832b01142149425064a09dc13882dd1b0248bc0ca94b687d300fc7d784731d990d5e305856b06ad0f8e303948e87b30a9ca4d43c787b248e21abc50d0082167a189d0831e82417c515909c857f405485c92311fb50a0e189803f089e122412d8283057e0de465f82a705363d021a7d0831e82404401e84c704350ce632c8f56865f397404a8ea286270c4c040947109d600fc22786eb05be194407e92692832466c1fb8a7d1c36504c347800f032e0ec49a787790f0654bc211884d04160c9c38e825b09124224a4b839b113a077c63a8cfb188631941df8c52862700fc8e3832f1f5e09ac189432f806a0134227825b10fa021c7ae864b04d60a8462d88ff120a253445c894916fa019c22585431ead0c7623d8f5c862b00f410d43139dda3e7c7d78f9108e628aa17fc4cf02f20bfa123c4c70d2d02263e585251be500fe01f86630112091c10742ed824201c2044c03f011239d417682fd99ca3d2a176c03f011239d435d86eb09d6386c1ee94710102198c9a7827b06be113c1768591032e01fc9dd8b6d05f7121c6da42ed806e11d473a81c70cc64d3c13d82ed008a04541a285930482531ca18807f004e1404ac88e17029a07742cf839f0fb628fa176c475038e33ec1338f13078e3c02133c095054e5a020e3c24f1eb1022604483f1233100fe0e3803f01db0cb427582df255e504c2078a7d010203e4934805106ea448c1938395072e0e2c9d28911277a0a5c007801b01da01a46a3826708322fb403181490e3605340c286e101c611bc28082ed05f63c9c7a58f5b2b664d1a17dc093207e3e9c82642ed814a412a133d281030253642f885f708ba1c7410540c7806a0cfc06341c78dd600fc53e8413038d00fe01f820f9556026460f403fa33251c401f820f063a0ecc075420fa33213ac35d808128e21bac70d934f02c646bc102c2bf2332083c82f8f41202242641518204841f0a6c04a8f131e6e099c1d38cbd1a2e0e4c18a8d12840b15ccb0c81218f3e22f201fc6eb233213ac01f8197057e1aeca388e1b00fe006c107893f0e4a130410286430242417c7a08fd503f61ca2107c14b0b12161c15f921d040904868cc803f032e51c4090919909d601fc00d86eb1c361aec15f82050cc2196c1a796a9277a322c36380951e6e3d2c23a870a840b1c84a24941e818f05cc28680c6807f1bac044803f09d6386c35d83dd0876081482f8f4120223f5484c804d02de027c2659432840b022401f84eb0dd6386c35d83dd0876048404a8f131e6e3d640268035013e07ec44f88d7126e3d5a090c0951e0100fe7c88f7d06ae00fc7c88f971f0e04847be41c781120fc20adc4cf0afe082a05cc3130171022603980890cc6056c8cc832d057a50ac9e8827928924b940bb949c82b7022433180730dd6466419682bd065e4f4413c9351284a0c8c25584c1099e5a54164820f191619cc039919912d60ce49e88803286a104426c887d02b63c4c7ac83a708ea05841f18455129a24ba0adc073007a086c1f74131807e07ec1d382a105da027c17d40c7a6b60e8c4a4805f17b1022602791cb038e031c0448f371e4e3d647a580430542130c0b68f5708e214141f48745088e127c7ad8941128e056c8b4883d190a3d8a044c695011238f2063c87d038e02d41028f371eb2031c0988b851eb63d5c8a89341281104c67898161074e0a844cf894122a23d5a063cf3700863c040b9850d067e11d49ad83a31292251c02f890511ba031c0038130840b106c8e541c780e6071c196408980e6115c04484712091071e43e91cb05fa518c26780730d2a1bac22b8f370086107c7ad81c7040a0fe41d38f12883f29f40be80730d2a518c22b8e5d18de3d5c899803b129e024477489430a02190c22542fd90fa133c039841f040a021c17e441fa39601cc227841b1e6e3c047ad833f05fa15fc0bc84871eae0f9ca84853919550bf617e8f12883701cc34a946308ad00ee7898f631eae15c401d40d781da035a20cc2df035a10621f8c695089e0fc220cc4e70b0a504c9de8b78882713ac70d937887f3113c4e2848728c646bc57342fd88763cdc7808eed007e027c1d381fb05420bf21fbc06905be13ac328808128e2504c8f483f384fe07321f8ceed1f3e5a9c22b43ef8d2a113c98f845687db131c9164381a29245cc4a683812d1d0fae7898e591cba113c37584cf038e481c0be89c51eae3d2c28a8513248e46bc2388813074e2b9c3c6865d09090fa630b826e87cf133c1a787b71036172a1f2c16f02ba3efa1f0c4af17da1d321eed37f02c50a2e267820b0afa09fc32f8667190503ae0cb80ea84930a2c12443d98ad6167c2ea8fba879f182c7b143c9a75e52a21e3c033098611d462043c388ae42ea1dac18701d50ea605580a90b150e963f7888110410e264409454870f1d2c5cc82e4870b0dc495a426f8a0a167a106c26f2c8240f2068c203008a01a42c9966f0482083406680d1058d0dfe2758069039647dc41087790f4a0dfc910848b05090e0624b82c927250dfe1208e9122510df66038c030d56))) (q (ReplayFast.packedGroup 6 0x2ec1fb445f9b02040ead1810288a3508c1fb44438e2e00bc5b881cb0883008c11d443f9a72308c6088c12887b011453e841301ba10de2478059245d015e1389039245e015a217c83d0c4e226a20fc53107ed106e3d891fb2a7609dc66e44199c7246b471888611ba105860b08f1c85bb0b74a09883f23e90df61be84190d72579a20ccc970d5e3222209c0450036009c053903904760d141ba8d8125f10fe60228b1106ea4ee498683f7891e119a1f6cffd1e1205cc7b743e98336161403584e31c360514b5493bd02c60acc1d781eb03860ca20ccc6eb1c3606641f683e886730ce468887d51af20f046cb40a9815201141468ce7230a03921eacc65182e0f5462943f3a61e27848d487d110d2378a1f6c2bd06b60b84a9d83eb845e1c821f4c2bd0e42512490480af0651070e13b93b903850f6e1f483db1b120f346ea43db87b60f546ba43e99a1e34fc1e88d1c876b35fc69583db1bf9066605686eb1c360af43909449047a02bc16e8199277e504a057d039127e1792056c6eb1c360af40098027015a02bc11d82432a0609dc81c8d810e9d0eb615e8667045e47ec19442e185ba0b8219cc41126163442189d51b06590b86a09840306410ab6b5d81d28533138c3758e1b05260b741564293aa324ee48e7428d815201ac1a3834526f64fbca4e93b903a61c82125c48119e90816ac990c0839b1ffc1d94163a77a559c1d941118dd6276495c40ed881e5152063c0c71e6e03b404a905e81db031c8e380c7003e546c83740c7818e007c7a98163003e031c7a996d7018e007c0888eb71d6a4de40764111803e031c7a9811102c702548484111803e031c7a9811121aa0ce4b6b801f21b201a41fb815b03d2411c856825b20360a4c86b41118996007c86c81fb054642b412d8b80818f1bac27181110d02322c5cc82051cb2058c77680c712de073478980190046249c23691d7011e3d041258f5b074e0fa2063c163233208140888f4b1eb2138c3408f5722a225044648949123211fc0fd80b502c63bb40258c8b24ae0b249de82a101da031c7809325051a12641d38077076a3c4a0b1c111040a3d2c2718681191620a492b82c900aa542c0b1846d1e823d5c7ac852322a20a644a489411232256c9928499093e083c89f94e7030e178c7ad4205822208140b1919905c2058e34084e300d201540b181e90de10816102831323310de69bd93b08627081408882e194fa138c37586811732322c70d869501da03a422b846f075a4c8cb238e1900324ee433d91231da24bd438d86dc840b044427186eb0d022e646458e1b24ae542ca8282e108de4ef412986bb040e4d3c075820484db5154a09411184da04447a5426d84da0444672426d8222546c074411184da25bc1898f5d1e2609ac1508111092a0faa088c04303f630b41d38110862709b418984c712de546c15a80871a123ebc0ae864b09021a5a136c3791eba120413643eba66e2524482864b0f010de61f5831386f20fb4240809506250fb604a909c87d702d41f5826b090228a21f5d51b28750fa60c78a5087c7025484941cd8dd6386c26781c1039a0cec13f43c78f1a14b424791ce8497138c3758e1b24ae1a0416e8c8b06ce11b442191231b0214b490e86db04961f621c1cf5d1eae1f2c7b1429383f6589c1d388f311de24644a28293092a4d721c0c01f00750ce615082a71e690c7685190991f4e426a176d0f9221a3e9c8804057833e015a163c17323e100fe8f4874880774a8c848401f8dd6007c01d84eb007e083c15e82df14fa0a0e70d8bf8807f007c01f820e838f5a3c80f403f807602042758069003e00fc22782df0ca24abca0991e9081e096c1f981c7012609b679b8f5d1eb23d2c13585de838f40dc827904b1e4e40fc26582a3290500ee196801f807e113c141801f00d213aca38808107de1aec197934f06be00ec267815b051607a4105825b091215f42bd89cd0a76071c133817d245e0b1c04a85a91dea152c84b4267899e082c2b4815b012a3f548419011054e0fb20e3cf411eba3c4c7b1826d074e105466583931b2100ee01d801f09d60a0c1f786bb010251c4197934f06be00fc227825b0ae6081c2c88095038e00c48088a1b054e0bb2103c095038e099c841403b85063d2c01f844f09123d7400f83ef1e8209b47ac831d09d61aec0409471065e4d3c1af8207053600ec05983450b223c4c8d783a702c21e7c6658d6d125e2504927849d22a219946d0403b806e09b47ac8f0126b6252c45d8338803f0a0c01f844f23320af412d8489032a007c26794bf127e00ec1c0817d279e34240ae82a7182d0e06074803b010e3df415383e880bb0a9c02e403b8506466400f82bd032a133ca5f893f26d62f2401f844f0912096c7768381279e00ec1f58f5a87033d8c72e893f10263c040ff8f13074e05645738d9f188607a42dc94551b36218c6d241ff8ce20bfa00fc01f0506466401f844f04b603a401e857309120af437581a9010e3eac15381752b5601c460b8643117a05dc9a88f87074e0e020d4c0871f5606a47be40e990fa3e7a00fd1991dda0a0c7a580371eb20af401f844f0912096c1e3801f1ec6202c0748f130ade05840ff8f56832b0b7420e832481d32e147ad859d0a0a3d5a00fc0b31cba3d2c1788a7d057a06fc37b872b10a610a4a128195064a09dc1388f1305ba) (q (ReplayFast.packedGroup 6 0x1bac05b81f703e2482417b8883047a324c3a6871d036a489a05bc0df043a203c27186eb1102223c649874d03de138c3758e1b019e015c063868702c6489c05b837b99f602e210ec21d00ae033c107837b0306106c20fc1dd0525106e0fa840f832e46621bdc21d09c6015c067820f0dd652c470d81f70842109c12582d72331092eac6824a843b015c0638721091e01641bd821d04560a1c9278c4d07f246621bdc6eb09c6015c067820f091e0164a58837b07bf54048cc437b891e386c05c8cfb02e65634a8494a324c622140f7874d043e065c17240b9891e02e46dc86ad0d6902e628c8c6117fa02e462c43439132227441f92b282e70d0c78381731ed90cde034871d06f606ea0a1c3ab032e0cdc0a143ab8dd6386c40a880f26f6058c4d241b589c61bac06780c70d0e386c207893f016e33ec1be848f00d2138c0e586eb25ea33ec06380551c361a1c8e7824b0a9e13e42c5878d075617cc40a8db9059206d46308c6710ba318a05bc1972b4e050c2c387f3066e02dc18c43cb87be368c6b683cb1b05104e43a887b1bc10ebe0a593bd02c61d341d782e4881f138c10f95e888174ef4ab391ae86f70dec10543eb98e60fac71b88771ba90fb61f6837d22190fe602a84e322f622543a18986861b36341868d8687d721c443788691ba50fa680090cf1ef2567c88d43df98ca310c1e28c3884973a9c7618e791ce2092c75e43d5a79646621e9c05523310f366818cf119d905861ea816118ae0f7c1e98dcc878700f4914434f869e02541e743c18f8e566a1dfc4e32b52348a121c2432ae236ba121c24307a20f146c942439ade0efc6ba40cf89c61bac02b80cf043e090a1dac21f1c365aa41d78162866b0cd41d2cc9304461d3219ac81d074a07d218ac35d040200ac12042ed87823652067c057019e0a4e89f919883d7430405a902921820c547b141b5a066433c18a8f78819f031c02b826d03d6138c3758e1b019e0d149dc829303020b5c1fb9519036a17e464942d781024d3a149c0c704da138c3758e1b068a0334022806b1622123c14940cf818e015c13684e30dd6386c06f8437019d09b61b282d6819f015c27180c705da033ca11822704d9033e06f8057019e068c8cc41c5992606f6172874c819f07ac17680cf018e015c06f81dd03be05dc27186eb1c361a1c19a89ff005606f4a33924b00aa06ec39087af038a226c8c28820868f0f341dd8d70838b138c3a181c509e611b219ac0c7008a138c3758e1b04820e7c100925923310bb6063805703d6037c0bb804509c61bac07194c70036029c055802b06ba0bb417281bd282617e41fb42eda9ce14d460042e19eba0bb485d42dd913a20dc9b042d786b20a1c19a426da49e4eec22841eb89c61bac0f5821f00ae090eaf4919883d7015c0f58331018e0d148cc84e30dd6386c0638243014e0dd49eb86890e95090e03483f8805727fc015828683d7138c37580c700ae09b402b80c709c61bac70d80df05ae27fc0228687130a10dc8408ca11c2e03840818027015646bc12181eb02821c743d781cb0f190b5e27186eb1c36031c0229605048210dcb1c426d843e09b214cc4212c9a100ca09428d82c20502136c35b06d20a1c9dd82e32331087e207840b0e9907ae70d8cc5084e498c015d139005505860f581611edd07ae0ba815d206107163d791e0828318fc61b8c3d077e30d206fc20f00af138c06382bd00ae050406f82e105ba0faa0a0c057018e0c4c15e80fd075a05020e1ca1702ea05bc7f64141857a106c39040df80ae031c18984e30dd6386c53e82bd082610dc1a383452772037c06d8141045e074caa68329284a07ac17b91f70fde2d94102847a828329f427186eb1c36031c1a293b9057a03f49b584ab038a087c247955329463d7485d8db908ad037e53e84e30dd6386c0638057068a4ee41898437057a104c0228687051a037c8d78451020605040e980bb2a9a28ec510880f0fde291c475414194fa138c3758e1b018e0d1415e841309164daa081c92b14e63d62056c3c31eb9015e18980c7057a06540638313057a03f427186eb1c3629f434380570206199c0a0818300d602b49bd81c3276208fc1f48329284a07ac2478a3f076a0666ac980e88283031c15e80fd14fa138c0a08199127e107c60a921b08520b5ca094141857a03f427186eb1c36050449f841f182a40e490d8429033e09b20a0c2bd09c61bacaa695af028210fc2488cfa8283138c70d93bd235e050464981c329fa209a0ccc2bd2b5e0a640cc8cfa883f0af449f84430852305214cc2bd2b5e10fc8d78199815a0512081c057018e0c4c15e80fd09c61bac70d8a7d0e420664a39823d127e060c81c8c150852486ca09841f28a9015e0638313057a03f427186eb1c3629f43438045082610f40bb80570cce10dc071829904ee40e40e193b92a9a114405d8103101e1fbc0ef874d16ca0b247b190c10ae6125a14cc04501c629f411d83290646007421181dd08bd015e18980c7057a138c3758e1b087a05dc53e841301fa4dac39095bd28e608f4260880304e240e402b922f25ae14043d784510206077c0ee81b505320c94236846f05921d0c44d80e9092e3d647ad8f63006e167224bc3151a110f3e7ac83cf1eb512561538f4a892302b40a4448b89560fe223dc48f0fc654dc59989f90ab22c7a235d1850177) (ReplayFast.packedGroup 6 0x2cbc5738b33160229bc5d086b90c79050e27186eb1c350506343811392ca042e8ed867681a726fc8c4823c819f034c0679543209903de6e88d3b060a33aa06fc5811755036e437841281a7062c82a40cf8c26182c82540cd806e25f205ec0871f5502ee90c8328816f26fc91b823c8163065c0a240a9986227fc143913904a21d4202cd0990c16426a02bd593021636e2016c3471b91007668d8d0d0772345200ac057002a02dc00e841f0309007602b8015016e1bac2718971198600b402c80c7008a0ddc05c80bb2ada02a411d801d004602c205dc0c7002a00b437584e300ae02dc0228377017202f44b88e1b00b2515c25582ad018e005401686eb09c6015c05b804506ee02e405e945709562c44ad789711986386c02c86870476038c00e80bb019a25c40bb8431106e1d34400813b0445033620f8180817b033406a40b7802a015c05b8183017a04e414940bd80ae031c02c80bd23b60f4c0e940bd80b2015c05b91db09c6031c34386eb1c361aec333801503064dec11f802d017902de016801509c61bac70d80c700b2199c02b8687008a0ddc067834501a61c5c05b83d50301034e06d80cd01a6031c1a284e30dd6386c02c86670d0e515cad784ab03a64ee45cc821f076a118c0c081a5270207d4a819553108a225431540cf805a015c063804506ee005427186eb1c3601643338687019e1c5c05b81812332476c02a807f03b602c2067c02d00ae1bac05ec0cf067102c6063804509c61bac70d86670d0e1c5c11f825703960ea405d80e2805b005427186eb1c36031c02c866700ae1a1c38d8a7d016e060420f86eb09c6031c34380590cce386c53e871b016e102c00a818303021c6411b8235044a015c8cc91db00aa4d9ca739501041600b4164824307521fe444c834e802b138c3758e1b018e016433380570162005435d91db017a47ec05c80df0e2e00bc11f81cb0476540c00e84f907ed037e06380b1002a016433380bd23f61bac27180570d7602e406a95af019e052467d843e81ab004caf540bd80ae00548ed80c70d76138c3758e1b00b2199c34380bd069a5b3c06a8717047e095c05b81cb041e540c0f784f9091e535492440d5802a016405e96cf16da015c8cc820f29ce07dc1fc862a817b015c37580bd019f138c8cc820f00aa01fc0cb840a817b02c460a40a9868a1bac27189710856325470d93cb2772199c054881d03c60cd2054c6eb09c625c470d94572b5e12ac1a286eb277210b40e980ab19de540a00ac0c7002a0d140588057008a0ddc27186eb1c360f5410740158162015c063804506ee138c3758e1b00b21a1c05480b9047600742358014817330c41c9802a8153031c02c80b100ae01141bb80a909c61bac2058c148153138c3758e1b0cce1a1c9bd80a88163138c3758e1b018e016433380570d0e089411a82370e361c6453e80b7081602e467d91db2762050405883d3005902c627186eb1c3613f45da80b12a06089c1af836b00521fe49e581bc8173031c34380590cce1bac38d8a7d00ae02e405e8e1f23b64ec412480cf07c201541ff82e4819f02e406380590cce02f45f780571c3e1c6434384e30dd6386c38d8a7d016e083c9d8824907c22fb416483ff044607940f581031a9102f602b83d300ae016406382350e321a1c33384e30dd6386c38d8a7d016e102c05c820f046e45dc63a848f051a10dc089846708d20fcc4dd80bd108e14d205cc6eb09c6031c02c86671c3629f411b823500ae083c05c8421086e31d205cc0c700ae016411a87190cce138c3758e1b14fa083c11b919901be31d205bc06b06f1016605c805700b230c405b919313fe031c06786bb09c61bac015838d2332083c02a807f127e065c0c183368173015c02c8c31016e464c06786bb09c61bac015838d2332083c02a807f032e060c07b4059816e033c02b84e3041e016405c8f1703c207b41ca829924fd02e602c8057041e050c05c405980ae083c02c841f00b2015c067820f018e035490482f7047a1c740da919881ab016402b80cf016e138c3758293041e087c0f2842d072e0fb422e840f19f502e602c80b7019e015c8bf80b9091e528c0b9405980ae033c05b820f09c603540c1805905261bac10f819b032e51540f1cc93244e1d3202cc0cf01aa060c02b80b7041e031c375871f0e42129c14b848f00b22db4a518db907d20a4c0ef819b147e460202cc05909c61bac18c93bb239e078c89f83ae83c7065c91391752825035602b80cf016e083c0f781f70c56035405c40f799f6102c0a040b7816e015c27186eb01ee468c1cc8c3106ca00aa07bc057016e083c07b81e1052503de02b80b7041e03dc0a1c1db052503de02b80f723321bac271880f018e033c0b18057041e1a1c0a1837a81ef015c06780b7041e138c3758e1b296246ec12581e301ee123c00d9253239d078e44e96ad06861ef411340f783c605141bd40df89c6015403f808101ee078c1a140b7843a138c37580cf00ae037c05b83ab074a060c1ef841a8757220c2138c93050d0e9605b80df043a138c37581f703de2204649874d00ae0a1c1ac8c3109c61bac70d89ff1afa203c06780c70d0e058c1d5922700aa0cde19b8c14816f037c10e80cf00ae138c06386eb016e0f7c21e81dd2412220c21093bb074910f6067818300ae106a05bc0df043a033c02b84e3018e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac05492c9186208a438f84a3017200ac01d839b112a22749de80e3841e0054375871f0912096c1e584a3003e077c9578743027102a6063818b057a006405480e302b6083c375871f094605ce4b88e1b084e0b5a071c0a9018e00540c582bd0032007c375865f0cce08dc38d8489007601a4275828b0416386c66b90d90ff24dec2c584fd110e338c04280608153031c0c582bd041e007c00a8019018e062c15e80a90912038caa9811ba9460522071c01f002a0a5c06382bd0dd61c7c12d848900762764251827f06324eec03f8197235e0f2c7a9814d03b6060c81681728153031c00a818b057a007c01d84eb041e0054063848903161c6c11b82250032158c15e801f0dd6335c41b950301c613f405490d90076046c442805300c1038e00a801f041600ea054c0c70032158c00a86eb19ae20dca81818b046e08d411282bd003e15ec27a84fd0076046c02880530686038c054418b8316005400c872128ae03cca8b86eb003e096c24490d9037a221c05c8145276a34ba0dec01503161c84063945701e6072c11781bd041d072e9de8338837b007c00a818b0e424364244825b2a2e515c07981bd00c2338c12f8743152506f637595171c36005400f803b279605149de8391003906ee05593968317006437595171c361c840c581bb06524e9419641bb802a069605f86510659062e063801500321c84a2b80f307de10a49de8cdd045e0ce20bbc76521b1058618c8e1682b700541c0414585360a9c79f4143ab8e42b209ec4fb028503ce37584a319ad006600f80150032051412d8489007613ac197820f1ea64f2c079817d04cd03ce06384cf02b6082c0a783cb068a099a00cc015091a0062054c1f503ee04f40c14019831600640a28015003e03cc054840307ea1e0c3908297198a387c5b481b521d102a6079818b018e006400a825b028a007c01d80a909d6225c6628c99086205dc9dd807f03ba0f2a054c6eb0e4e02a41c9838b047902a644b80a908660b5c3e286b11d7103ce0c58019002a051400f80f3233202041079471109a1e0c3478139850a0522079c0c70316006400a825b028a007c0b080f300760cbc1078f5309d64f2c1a2820681e7031c14b801504b6007c01d832f041e13ac040817727960f2c0a680f30456468c09c801b1ea605cc28080e3040d05ce2b983c3215904e610791db037645ec03f81390592077c0b981ea81e74eec079839e82c3007c00a8145018e096c00c818b0dd61c9c0cc81a511b200ec197820f00fe4f2c0cb8160836b3d5487290e71f4e42c20d2c38d015106663158a3f07b5062e00a848d137e031c00c801504b6051400f818b23ce54c401d84eb0102493c9dd917b0e86324466f81488317031c4df8019002a051400f818b072e464c21693bb08020b8c01d418b818e26fc3758019002a096c0a2801f0076083c275818b02ee4eec8bd807f07960b240cb81df03d6090c944805883170e6c054417789d61bac3a38c930d1e1e0c0b14173839205cc8428dca82c305841a2818282e737fc6fe88551bf5006600f8015028a436400c84890dd600ec03484eb06e2335c031871b02e602e4040806082e70054375951719ae479c00f8145018e122412d80190076197c040868f06723244117938f02930f8c7aa4019828a00548f6801f0dd6006438d8355007500660638667002a1baca8b8cd723ce00620a2c0c7057a545c00a86eb0e42335c1b8884d0f0a52fc267801f0912096c3159177230a28fc2998de71bfa37e46fd8def10d2150487140bb97de02ea0a1c1010a75050619c8c91045e4e3c190825d00c1042e7aa8457216100664df8bef067100560638015003229f4271868119161fbc3758b991c36198c343810b06ce20f412286db27061e949dd8c1d0f19042e27186eb0d022e646458e1b0cc6495c343945507122fcc441966b05ba09ec122852f1945006600a80c727a21aec00a86eb018e198c271868119164f445cc8e1b0d0e00641b3883d1086091436d9383277611b4296965704e6466200cc0150dd6031c331871f095653ac271868119164f445cc8e1b0d0e006441b91990d02138c02a827308da494c0dd86db0fb61f5c1ba852f0f1900662718681173221343c2877700320e1c1b78535044d0066271868117320154139846d25a6494c1af81bb12a1005600a810b03d200648ed4113989a10c44e2842c8033138c00a810b03d200641e084cf018e1a1c9b594bf14fa199c40983c68217044c085820e82270c4c085c0c702260054267936b04fe1bac4b7814106b20d9472c826d126a0a1c38f8ec307ca042c2d7837c8283031c08980150dd6050c267936b0282206c38f4141818e050400a4113802a031c34386670286051415e8a7d0225051600a8bc9028a031c33386870292464c0b9842d06c6044a0b9c68706b20e2c4b28677002211020a4c145018e005426784e30dd6107421194bf14fa4ee44099455091e540c64991cf0a5e0dd20a2c0c70cce005434386eb028a0af453e83bf022505160638667002a25bc343814506d60db41b189650cee006424791cf0a6a1e141db848f099e082c0cc8ae715320eec5804145818e199c00a8687028605140a48a7d12c905260858014828b031c00a896f0286123c5e49177099e1a1c27186eb07de52fc53e840b10264b1ca2a95030032473c29790390332) (q (ReplayFast.packedGroup 6 0xec37580231862007c75a801100c213ac0158399071a0064063802d101e058c042825b1032007438e822b041605242448285244254bc1078f532102081a042cc3113fe21fc1cd924f227209443a4403b803e005401680230076122408d403b803e005475a8019002221fc44587c10dd6031c01680231032096c01d84eb13b2324c3a3893f0d1e03445b6823d27761c741058489010a2b5c0c18cfb188630e41dc8c52810b54bc03f8197041d00b637580150022007c75a80190e32031c011802d045e01844ec893f04b6122400e4061802a007c01fc023007500b637580150022031c00f8eb5003200bc38c8023101e122486c803b00d213ac030887f19ad008e06382bd003e005475a80190022205437580231106109401693510e8e504c748831b01cd00b60088023003e005475a801911060bdc06382bd101e1bac0178cd7015212cc27580848047031c15e801705be0c9200bc01f002a03ca008c015003e3ad400c8011017e01a40f480d48023007c00a8eb5003202fc267801705ee031c01681e90022008c01f936b022500fe0f4801f002a3ad400c80c70e3212140a1803f1532042c0a240859d6a096c244810b00c332b40308ce32a060d7410081bb010902fe063801f002a3ad400c80bf00d203d406180e281eb005400f8eb5003202fc06ac0d5018e038e00b80e309d60bdc37580b98912052405c94a281ab1c5c06a40e389d61bac15e82df050502fe00f8015017e00ea061c6eb0cbe199c38b8248817f00b4273801f002a3ad400c801705ee031c12d8489021600fca518285063609c491083330ef2208201fc6eb0cbe199c38b824916662cbc58c869f14de02fc595402d803e005401d80c7057a005c00f80151d6a0064375825b0912042c0169351018625c418d96bc805b005c00f80151d6a006401f9455005a02a605f831b0e9100b600a801f1d6a006400b80c704b6042c24482bd05ee072c03040178152007c00a80c7002e07a486f8989090a050c5808b3310ee2cba00bc0f5003e0054244803b0292031c00f80151d6a006401680a9002e038ca514017937e47943d2823d10421c7400b40f58152139c3758e1b018e0af400f80151d6a03f416f865106520954348827701e903f600a80c7005a0af4244801f04b6042c0618eb500324794071c28524421de43c18820818708f44df94a28153007c00a8eb5003202a401680c70dd6038c267936b01fa01a4275821521be479412d84891862515406140fd805a031c07184cf26d6056a071c01f002a3ad400c80a9005a031c07180fd052e1c7411590df036a0dfc01d40fd81c6007c00a8eb5003202a486f814523ca096c2448c311a62346ca2a88611a65038e00a802d018e1bac15e935104b6122407180fd05be18bc067874d1a5637148f383bb1b35038e00a80a90912096c016801f1d6a00648f2810b0c56038a079d6d71ea5038e51f8df91bf61aac6fb40df85ea0ae466c40a9805a007c00a80a90912528c86c40a9803e005475a9577003100b600f80151d6a006406386eb0cbe199c38b802d09ce092403480a923ca02fc3a58251070e096c2448b330216278c59740a98dd6007c00a8eb500321c5c063865f0cce00b41248069015100760a2801c818707240618418805b005400f8eb5003200b438b803b01ab1bac275820b070a335a061ce3910ce3722016c015005a069400a801f1d6a4e8c00c402d818e005400f8eb500321c6406a822f005a18ac40985b90b56037c1b68ce70185037e063822f0e3224fc60a402d81aa005400f8eb50032479412d84890e32065400a80c7045e1c6400f9455127e437c00e8e390059035600f8015018e0fbc054ceb500321c6466e4019802a031c00f86eb0032139c05480d5107a386c4b88cd719261d1c13f94b101e61c843478783038a0ecc4ea8cc1197603440c2848d02860f2a06ac6eb01aa1c7c06380d5297e006406f815a81ab031c06a80f3099e005424680a9231e096c00c84e7003e062c07140f3857a1c8206ac1d3041e074c06a80c70032005407987c309ce02a40c584cf091a463c12d801f03b60d74030813883b7139c9e541d381aa031c00a801909ce02a40c5871b19a5035606380150032139c054818b0e36123400f815b01aa072e16c832281bf0054063801f01bd062e37580b9057a0c6c13893850e4102a600c84e7002a031c37580a9107a46ec66b8721057a083a071d4a3027103560a1917700c2042a054c015091a031c37580d5003202a403481e9002a096c273801f0e3e1c8425382bd041e04e40c58c3113fe08a4015822b062a0e6c142868f0f121e0c1d981bd1922038c12180db21bd06f60d195728317007c00a80c704b601a40f48721057a04e410794a3137e05de9dd9430827343a484990e502ee202c70740df9d6e0dca06ac0c70cce197c00c80a900d2005427386eb1c36092466b837101be1c6c4218139041e068c06a822f2862006c0c540d581521bac063865f00d2006433382490e36139c70d801519ae210c06f837103d2068c06a94072796006c1a2838f287e060c0f740d581aa062ea1f89cd067104e600a8651017e0ca2054c0c7002a007c054801909ce1bac09c80c7002a08b411781cb19ad02a605487208273031c00a801f0152337201fc36908060ffc01f40a9857a00ea00cc0c703160af400c8015003e) (ReplayFast.packedGroup 6 0x332073c0110201037e008885314fa005403284cf01ca41ec83a907710561d6406f907081cb574c424920f2539037e3e58e49231e1f948c482ef064d03363ac80bd8dd20b4c9c689b50e7502ee1538fa680cb005c4298a7d002a0044074843900ca471c7ac8eed1ec23d6c05bc56b014d02be26f818f0bc2234403b406589fe02f4074885314fa005403291c6814f137c0fd86e905a60a8498d4029805243f2032c2b51f4d01865d88c9718da15645d88bf118da165461d402f9c721064017887910ce3922017c4191c72377c42f8dda802b46640088015241e029c032802f008a0044053881b099e0af407b80f500c21c8c05b84450dda02ac24783291c5a044c0574061808a206c40982bd017603f4a818061015705f4a6e80ab0a2632540724061865208bc079402f802a004405380651036133c15e920f01ee00bc9a88723016e12f4376811100c2482411e8e2d0226123c057c2850159018619480f304ee54ea017c011002a029c03280f710360af4907802f0cbe02ec1d680fd01e6108c09e80af17b63d840308f5a815f204c05780df03fd02be07486430e820f9424082a7048d01862478060814f0af433182791da250d4b4a83232672039a032c0a7002a02bc07b8017057a5124008920f00ca55b495380e9020610e406680311a120f647d68fab0aea3eca032c2bd2b7a48540088064819b3d847ae8f5b1e260e9c3ac882b1b7902be15e80a728920054401811b08461074904823d04e203dcab680cd0bca02bc8f18775104104ae1698eec823703dc00a8011057a0ca48f28065a41e0192066c0e9006e1d0409580e90e823424066815f2af9033604384811f5a3df41ab8faa814f005c33382bd002a00bc38b8713027255b490888210fe6046c95380e90206029c19182c9026a2f6c7ac83cf0199029e3bf841d04e20d2c81c922f014e582a08dc11b002904f63358e2d272d04e633382bd01760044907806501ed03362409591019904d6018821b1a11046e07b880301d200dc08d8bdb02571204230411b81d206a424082a705c1044e23782851b71044640d8459236a0db42038303039d03ce60a85b90e7e38e407940fd902646d449f81790afe0db467340f3861a0d1c17640d7992e217c64d408da1761d6485f4065947e18ac20c40299f4e441200ac01527a2466200bc573016a3d2a00ad1990022005cb19801501ee0af424287210cce2fbc12d80fd0159005615e80170e42197ca8b841d08465534008848f18d24ee400a80d6802f466400b84cf057a1c8439286670052096c24487dd00ca050405640658dde0ecc203962d06da48fc0ff4029802e133c15e87250e42004455e95af2a2e030c1f98205091e00a41908065015900a694a808d08ca386419c850b02f258b200bc0172331007600e8c96802f004400b8123057a1c8432180f30052444c8868fb51ec6430433a804f0ae600f4239933a8053005c01482bd0e4200443338bef2c66044438880ac8223121407ec01104b603f43ac810b9ec204060438fb281fb383470888551c1d00a6014919901860044192956f07e603de7da80871ec5005e0149517002e123c63440f59cba037e0438e6c802f1c8432f9517002e004406f91932a9a107400a40dfa3321c8432f95170022005c211841d2772123c06bc46928f60c8a00bc0170f821f0c1f98ece818f07348d7806b0381005e00b8029857a466200fc4a30961005e00887210cce005c00f808d0331007e3ee8a3f0c560fac85180f705d2037c68e83011a0d005e390865f2a2e0044aa68329011a005419c84050649005611082771c5a40e411881011945004606380150022007c331865d1d6a005c06b802901ea083c41e80690dd6189c0d189d505660caa07ac011018e005400f8eb5002e035c10780170dd6004406384eb002a007c75a8e1b01ea00540638011002e00a433184871b6a4e0c0bb40f584f64f7a014c011002e005400f8eb50dd613ac70d83dd018e035c32e866301ea25c408580fd11062054407888f111a1e34089842b252200a41c9838b047a1c7410584f50b0e13e44d481811e1606dc2ed90e081fb00440638015003e3ad400b80d70cc6042c37584eb01ea25c470d83dd29d6044c2158cc119760e5c9dd862d01fa0442089c6eb0216005400f8eb5002e13ac0b980f482170044375801709d603d44b880c7002a007c75a80d7085a0e4c1cb82fa81fb59ac8bd40f581fa03d40638011002e13ac3758015003e3ad470d83dd01ae083c9ef947104f624fc2439469147e18ac6da8dc51b360e441dc8d7e81eb03d407ec0c70022005c27586eb002a007c75a8e1b01ae083c9ef848704f61f6c6da40f5818e004400b84eb0dd6005400f8eb51c360f7406b8273041e51c49ef827b090e36d4107934f072251a451f862b1b8a37f41e88d7e81e356a4b3940e389720f82032c69500c9035626480f081a7132409540d189ae04d201fc4d7007d032e009813c818745dc06940bf898e0f0a05cc4e9055d00b623c802c80470d9401140a98cbe0c5a042cdb7255901862e786a8807f10eca10403b885231c2016c0330cb100ae2408b8080470dbc065401d8f92247a00cc4df27d9004600f8015007e0054008801f1d6a006400e88830dd613ac66b82f7004602e200ec03b0046007c00a8eb500220064042801d085e083a00ec0150912))) (q (ReplayFast.packedGroup 6 0x1fe40e0401d9832070200ac011157a38d2002c853002206fc00a802900563b0485c9105000a426c3ae805902f215fc0cb897f2cf254247ad8fef07421024263803d082a0ac40b78c552a9e387c1fe842d00f20e5c19f839501ae007403085b118f901667ad90210022441484d84c7007a0ac40ae8071118a246432640058052004488290b90056133c00a932b1eb60a9c8108037098e057431a85b3043601c483a8005059222f473a9367129a440412d899921ad00ae0148015005642e487b8f5b29d2435c15396a321d900ae01490b920423d6c87b80110bba4412014c02900561d7441588530022105401ac2f1059a02bcab78ddf1c3e0bc416694f11ad100ae0158f41005600444298015005220ac01a908301f600f4263843901e500ae01a84cf011a29f4014882b002a0044995805901fa0054008803510a600a4415808d14fa133c9958059016e39d4153802b098e03fc31a901b08ea4074032920f01e90166429805501162f1a015c011006a0054267932b011a00a44158853092a40540158571057a419c05690ad022e42d201ac0351e82016401a90990052039c841403580b20234014882b002a214c0088035016202dc73a86e9016a016c00b8f531eb24dcc5ca880b03861b1205ac4390206039405a80de81cb56442b8901e81bf1ba426d88d5094224648b48f83203e03bc83940b78912096c70893552c66483c64840b1802a00a402c80350ae600c421c84db0aea0a9c86a804d042e43e473a90730c6a407c0cb80b10ad24dcc0e180712866231404d8919043102c60cb81fb054e1ba43f4934b1156231c164809b275a4abc0a684af016100d68568035042e42ea02cc08d14fa00a4415801500aa139406f8059016e426206fc0551056214c0088bc729d2022e9988423109e022a05bc6e90ad626ba045cddf235e022c6de802f07720e446c7408d8052005404680b701be03947a080fd899e4cac7a98f130ae20322072c0150052023405b80df087220ac4298011098e00f407280f3a122136c03486e9054e03cc0bc8529032e25fcb3c802701963f54204816f00e231dc5fb85d9117903ce15386e92022049c2b880fc81cb0054267932b00521d64415885301ca39d4153803d098e133c21c84db1056214c00880ff03f618d480d847501e615a40808071029a0f949d9901d090e183c29280f5241e37fc6fa85b12a1e14e4070835f23a1040646288bd12322534134951281ff0a9c374906f201a15c41d380fd82ba03fa072c2a7099e004437b848904b603f415e831f01ca18d4811817912fe5ac463340fd957a34ca06fc75914fa20ac06f8f4109ca0154034885300222f1ca74933108463c4c7ae884f235e0e9c7688d9910e221ec6e08db10e2a085206fc75914fa037c07dc4c709ca133c21c84db00d21ba415380fb117a234caca856920220704b3c86ef076610149b340fb807a131c038815d2d05037e01e84c709b62f1ca749367059203ec73a8ed1054e00f426384e5099e01a410d900d01be4f0c2b4917303821c549b1879a81f7086c81140f5822e50242b4894d0f35037e26384392b924d2a05bc08d0052005406f80b71e821d647ae8e751eb2136c261856b08723d4c79b847503f60a8407940b781be0234014801510a602dc153831c816f10e401e80b7098e136c73a82a71f4e43548398475009a07ec31a901f01e615a49b981c300e2231445e8919129a09a499740f38dd24c6c9c387310621039e84895bf12824c0484b40df811a10e4014875914fa005406f8f5d1e82136c5e38e7526ce3b441648297002e3d6498e8f3681bf0054046803d098e53a41539367020601c47d382c9038e22f205bc7590aea43e2046c0291056005442980112106023473a9067006a3d2c24a80ad215a42d405b811726aa15c4b3c9014816f42b441590b5090e51a429281171bea15c407d8529202902b6a749367227e405470382c92ade061c1d8815d057e05f462840359cea419c01a90b7015a42b421d85751e9502b673a9067006a53a49b390150592005c10d8f4a811754049b3913f193607946ef83d7077a392c9b78dbc80cb51a42438e1080572af46a84029805200449374029802a004453e90bf214202b483d82a103f63d8426380290056133c88595d701163fd44bf817d204e43ccb0c83a702ba22f4032894d28124372045c2a1011502b600890bf002a00dc15e8e751ec2442c26382a7090200a40568ff512fe05f481383a70436057460982c9182e0ec42f392ae815b0044045d69d21e5019602a84e5178e4cc4104827d022a2ea402f8bfa802b019400a909b011e3eb200ac065015a00543ae882b1672214c0088415015e55bc0458dde815f35a4b198d5a802b02b4032885314fa420c7cb80150872417c02180af00963e5c26d8b39054207ec3748165264e24540c3818f11460c2480840af90a629f400a905f08723e5c84c84c3016d02b60328011158d01960568f5b00223d84776885314fa005479b80650096037c7ab860f09ba07ec37482d305424c9c0578187247e3c4a06fc85314fa005403280ad1dda012c79b8f011e96010c21c80111ec207ec1508131262a3c4c48a82ff0136228a066c3492aa20e2c71c40ad81d202b434a8457010e4aa2056c4ff01d2037c0568faf04d6120451540ad81d2037c07380cd2b2602b2066c4db1056) (q (ReplayFast.packedGroup 6 0x48ac2a540438c9e0adcaf9400180823d5c780803323323bb426f872b00863d6c000942b1e963d7ca5e84390a121b949fa8949128226ccb6d95950ad23c4c0bc950901463d8c3aa80fe814709e42149581064e0bbc08e40019e0200cc0868f371e9614247a580a3000200160028f628003028c19f8e590272013c00040a3867e3d7ca5e864f22ce0adc05d404380823d5c780810d00664664021942b1e9652f428492b7128e237404d963d1e25026e312857902f254240cd936880873d5c7808eed1e963cdc01985090086013e0c488de80870cfc187809b1e25010602780411eb246647938e5d1dda3d5c7ae817d1e9611f40218f370c463c4c24780a3057a19547b1838301861d6470640bd89c215e40e040a3809610e47af94bd0dca1d4c8b7894112864f947ad84e105a6028a021cf571eba3d2c23e84df02fa010c32580bd099e041c32a8f6307061d64025826b0d8626744cd89a11286256c45d93370896019c24985010a8615549038ee31eb5041e32582970dd20b4c14a891512021e0205ec04316be3d7a027c04f00823d643958f011e823c9c7768f571eba137c05e804b021a00cc24181131eb60b4c083818f1e2615fc97e8f63070620ac095826b1e6e0af4061848f1ac255bc709412b8eb2012c03381bd1171044e7ae8f5709060434776804b099e1cac27085790c4a052478982d3074e044c79b82bd027a030c2478383166635846d082c32ad102f67768f5d1eae3c9c7a0872b1ebe1d4c24180bd0c4a18a47ad8f6310560b4c2478c0e817b3d747ab8f0100660434776804b1ebe137c79380bd1eb604ac08381911e2615fca849369030e01dc0ce85091e95067624187530dca233c46689b3116e257c970873900ce1a9c2b285d30acd064677684df0096063e04f8571031e01dc46588ed0a4d041e0a681791e26027c0c79147246902f67ae848300660434776804b1ebe1d4c3728f2709c23d2c8b792df1296250c14b88bb01463bac03340a389be232c4d5807725c2061c414968c80830104027c2f1233101067ac804101661cac7938f411dda3d5c7ae8f5302fa013c23b86751332253c4aa8943115202f47a5848501463cdc15e80450caa0a241c180c31c15028e01b867508ee028c135864b11661d64360844b020e519205ecf531eba3d5c23b8eed009e26644a789431ebe45bc7a5404180824a8c2ae84d72b8e15343ad8190808302f47a58f591ea63d047ae86752b8a3bb47808f572a3e1424020894f1286112c321864b1e6e0af41528f630eb2067205ec1c52b8e3bb47808f57297a3d747a980bd256d071612d90ad1f3e42ec93d90bc837b26cc07f41bb88525094b5b8352813705e431292670336026c92181f0833315c40cc41b7934645cc14841b586d65562097c12f11f506ce40c86290b8506a6aa9824283270e9c0c941a58a0607020abc10d02ad066637293890bc1011e02383fa832b161427481ad0c8a06bc9de92af227e181416d93170765062e2bf93cf27de5a920bbc1b326cd05ce2828163854e02fa00ec4cf0afe05ec00e95da8197032c8a8415b8db61b84340848682b3142408683a2820353a4080414982f218940cd9477248e55b40f940ef81de586207fc6e901fd05165e783c51775044e1358112828745248b9870882830cf40bf413d857a206421482a5113a4484190866705de1f8a077d14b01dd04e63148c6f08525ada09ac19700f9049e1b795e28237206c2e1411583365732089c09f02b20cfc45a4111aafe0a0432240ad802202b2084d52d09ca0154ad4806905ce0d7412e846d24a6084a075c19726e64c4c0754101aafe0b6c07e400b82be15bc00540ff85a64baa005c6e9054e0e9c00591c0818f0ecc3fe80c681fb068ca03801b035e13a42c28645287e4ef43c281bc80fb1ba4992914105920e8403e92af0036586a07dc56f0dd203bc150891900162352069c2a901a503d63ed86cc81e709e46da8b6d12d5039e2c292cc819b0564326857101990396321872681bf124cb0940d78a024a92066c3a72c25032eadf8940818b02bc47e40bda682547a05dc94722c2237400380c4815b02b41659082816f1354a029408816b289c63540b189c65872057c89d0806224a056c2cb014b02547a5408da7ce5622045c1c10a0611b202dc74b043e477a013c027019501661b5811c806b1c549ba402b854e2c8a00ac0150056024c7ad402b800a413400ac015000a083a00ac015000a00d420b84cf0c26214c008802b10560164034805b01260094272802903a23c0408486311bae532c5f0405b802200ac02d82bd01263c4c79b8065ac4e4b64077405b802200ac4158417099e184c429808d00222af402d8dd729b232e40c682a71e250166002832c806b00d400a8017014a016421c816d10163cb202cc01121fa02ec7b04035acba0052015c0931ec1005600288530022414c4158015207a1d741068034802b001481f88530022414c415805900ca136c0458f27099e00448298015057a40dc05e8f8b014201a40159046802b133c00a408d90a618c2032c85300b20044829882b0c620194045c60f20910196793801120a6133c429806100d2028482384e50052019415e90370c6a40140e88fc5019a362a032c2a71a8101861478f2680b72af46a040598022414c82584391e4e00f42ba402b89ca38d4014d5d31092) (ReplayFast.packedGroup 6 0x1e7c789412b9e96419c077901480830104107412580ae123c5e0411180d20d42020c0e500823d640928f011eb23d2c8a8847f19ea251c7899169032e0b1c0888f5a824b3d047b08f4b22a225244a089192b7e193409240418082093a08ec57328fa42da020c175012a420c020817281ff027c1e48c2881cb3ea487980ff009e43c4072812d2091039608e8f56809f013c039c2cf2091013e02780ff025639d415e8f57054e133c03490b51f9a015c247901d074e057468a8247236a0394039412ba0e203fc02790f31eae42d47e684c701de4072027cf5702263d5c07f804f21e204760d090b4809f0a9c07f804f20e239d487790eb21e6132c018817500e222f44a6826521a61394a74879f2039013e7ab804f0227024c824404fa1d643cc85a82a3009e18d4462901d123204d207fcf57012a425a07ec01121e1035600890bc810f05ac0dc4001810e000205ad04f2b1e40f2016c6e701f900067ab8001005a021c7b0409b83424662016c011005901ceb16814f0381012e0b8850702264c1a021d16b01a900b6043807323323d2c23f8f5f023a00b47a594bd1ebe010c7ae82790dce3d2c01b847f1cb2397407f92e30096190c05a809b02b502d621c80ff1eb214148a8880d1282251c97f91691eb62e1478981030b49026e13c92e3008a05f404d938302c20904100922e81374b8c21493090fb618a416c96ca80970aa43738e591cba03f4b258f63101a4c247ac82d902fa48bcac04043805a3d7c3738f4b297a0aa48b78941129a252492a864701fe4b7c38780430ebe200c7a98f63226627747ad4043a2de252492a89410c8e10e472e92df0e1e1d7c4018f6313ba3d6c40684dd2b2a3d643118f12805b3d2c23f8f5f023a3d2c23f8f01021a012c01b8f5f005a252c45d806704c6251c4b088dd129249544a085090dce52f407f812b1eba58f478981390136010c7ad80b51ea504e6780802d128e23740868509006e58f47898941087203fc7ac81c325fe30347ad861513ae3d8a021c68109c61b9c21c80ff0afe010c0bc8f5b2a125b6c09c86430db61f242b285d10acd04e615486e71cb2397407e870f1ec6200c01d93092b020e746c0412b9e9611fc780810d009600dc7af802d129622ec03382630a1252f407f86950c8e123c0958297284a030c1c18e05172237aa095c64708fe04340258037005a252c45d8067128e25844a492551282142421c80ff25be1c3c3af86b910063d8c2b2856713ba3d6c2e896da823b1cdc79b406b80d615fc0e041158afe01ac0e0833d0121041e299950f29b903fe039832c81fb0aa48ab40cb82aa05ac78940a38b1a132c3dd8f5e8003021c6708087014600047ad80cb1e9501b63e58d3100da318a051c1bf00e6021c0514001837e01cc043800080b703e402d40c1ac1e03f205bc43b016d00ce0199426817711fc0ac400b8996002a015c15d0055023e31482d480ef45fc0834075899e06ca013c5cf0029008e1ae8022804300840134043822a066c9de968c8003023c000804301823d0413c80bb0b1a137c3958f4b002e10e4282804b08fe45444a08947119225848b482d30dd201dc46981870ad215bc7898b851e0201d4a15810d1ebe134490580ff0c0e590a07fc4e10e56523c300852308b61fdc2b286f50f9218e436d40c18176163426f872b1e96005c2478057087214148a8894105a61ba4469856f1e262e14780851901821712021c0bb01fe3d0413c804301761cac7a584871ea645444a0894d0b9a19cc03a8b851e261dc47af86630db901d67a59151128e2374282858d1e0214642e28c291e26066c6578075018303046ae40ff9e963d4c7ae93f701fd030617781b502390026a46897712f64f8c46d8009018103ee44d8d731139029e292895312c24faa000c001010e3c9a027c4cb26b1000604380bb238a013c00084df1e96005c21c80a701f615ac092cf13170a3d6a089d16b0225013e04380011e6e013c05d41138b4e124c2d0404f9e020434283804f03860932083c9bf1dea0382000c58d010e000207fc4772a3d02f633a84771a5902ee05181bf0659028e7ac800180023c9a020d09708fe420a000c0410001010e23c847f1e9101067ab847f1e95006600c9408805b1314a3e401992ae22ec0164005a81a511c40d851d09ee0bfa000c041000200648cc8eed000a3d7c05180431e9610e41688f5b09be3d5c72e872b0c0e18a47b1882b03323c4c311923f1ea6121c9f38f93015714946fa4043800a3d7c3728f5b0096137c7ab8e5d0e563d2c168843900863d8c415860f03323c4c3118f53090e26c2021c17d0852010c0c58f1281473bb40028f5f1e6e28c47a5400582fa396472e8c6f0009006677691990af2396472e8019014601140be84cf057a198ca1a93b301564e72051cb851e263d2c312817d0096137c7af94bd0dca010c7b182d305520e9c0db96dc808709e4214912703e60c9c14b8187059209d403b40199e6e18940be8f4b006e10e45c28f130af2012c72c8e5d0146041405d8f6300863d7c26792a52766172428085131006204c90e939d052e07ec0b28019122a245c0c388b7128a228c49981f300ce112c0928411299902ee3128139058a06ea051cf370c4a05f4a438f4b006e15e472c8f571cba07c4ac0819f1ec6010c7af84cf254a1c1c19e93990146328405e40a3890e)))) (q (q (ReplayFast.packedGroup 6 0x1f2c4158077091e2ccc0148e12813700cc09a8061099e0cb4042810b027a026c8e380b3288e260c0a740b38176026c8e380b3006604d403084cf065a0214085813d0c5203dc415833f1306053c2bf81790b960f9c9078c3e817705bc099409baa6a4664019813500c20cb409982bd01d211fc2848c7b00821a540a7848f02f2423c6934061865a018409940298052483c094408582660cb40088061813604aa019c0e902ca0044095803300c254d40b6815880670214002813d0ad60594008812b026605cc0194085806e03a2041c56b01bd01ee0089272807b031c0d580ee805700f426380710436231445e82c912324524015400f84d628aa002c00f2332003c09980050b1a03a40d080e7025500160078135001e04cc312800f00f604ac2678083029e2e140024083801e03a426382a7006218942bc815d00e223044a2953508fe51f405f80d7029101ee007809a80a700dc23a9342801f539c041800900a6497c007808309d206bc98b816a80a7020c4988008801f29f400784e9010600242bc849b0106068c274807b0181003e31381a309d2020c004927d107215e4069800f2cbe01a4a7384290b3650bc0d794ef0a6e54f489b8c2b0f12450c37a82c50382170419c400f94fa003c06994e72a7a068c313965f09d253ba007c0d30346189cb2f808309d250c400d800f00aa014c0288487001214dc2bc914324fa1dec3c287890f16126c4149263022202ec09b9039285e512c37a838f02c24eec2e080850cd102ee3138083034642b485e90bf017642ec29080f481a7189c0d1941b01060022060c2e72afd020e0089419026e03540c090b7210603042c290152862015404180d2818327540088181283213a409b90c101aa420c85b81550992201ca3880c1053e49c480a879f13450606a0c806903d204dc17e417799f23d8a045c5a921a2022a06fc60904dd00e61d3816f00720b3432680df043500aea92802a82d7212c0d8816a8137026c07441738c1254d20b8d44f10a205ae20692ae819705ac02f80cb17cd05ae6808cfd10aa33fa0b3c05503fa11b20b2c58d0011058ead48eb682c301a41304049a40601220adc093004a083a0acc6171819055e16f84eb24d24abc9d280510356309a0aac7630eba035485f40e589ca0af403484cf0586540c222400180020392003c001000d053e0008f86829300047be413d80023eb209ac0011f5504ce0008eec825700047d8412184364f24015411d889a112c26384711ea5040e049905082033fcc7f4801101423fd2004c001001103fe826812d2209039e00080e681df101495740dd8036003c06e40e780220022068c08109d20b7c89d951b274a4abc4ba863b064e4f4c13e868e81972f9442a8be281771b943a980d0814f1d74ae74043a7e615ac990403382ea010a004c0071dda00cc14780071f563df428c80e5001205c47cf8505099631ec23f810d01761a54acf8125091e31640f38c8e806700cc0038eed14f203940038fab1f662e147d684db0ad63e7c37480a68067001c0198fb2808311fc0ab40339dda3e7c7d585dd1f0d00268cc800781ca010400490fd1eb200cc00390d5014203ac7f6810121ee50244a789430239001e86a80a1087642dc00b8006817315c405b4007a03e3d640188103043616cc16480072afe1e8487b40339eb200cca7480868067407c7ac80170065021e049904a806700c40bb4009808203940048033010e028e7938f5f025a3d82043c04101ca024c019800920a215b481f40338012012c01980090146021c7938f01021e185c2838167023201540c28baf175a18b421a81ad05824c4407340a3806600240438f271ec2185c08780b91eb615ac26d86e9002e028c7a540b9802e3d2c05c850508fe00dc8c54087812600cc004808720a5029e26580a3887254e48a840878062583c8268575087240fa025c07d01260092019c00900963c9c78980cb0ade00ca025c0090096003203ed0530142411a025c009030231fc01880870996024c829821b01de0e9c15382c9206e460c15e8c2e80674afc7a5400d801a024c823400d8142024c829400ba09a441400690d68013012c090800929d204040e180a300163c047ad8f0d1ea5002e09181c301460bc401882a700e2231445e88c124aa24644a688db00163fbc881910521ae141c15d8033101a1b9c4168479000e1c3c22a82f927f9012e09081c3001253a4080804b1e023d4c7ad810d08f2029ca04404b854e132ca74803100e2231445e8919129a002c88294e921ae065c03e907504ca39d4880400ba8121c347f440098242070c0c180091e0203fc789400989960024abf81a3035e0b249b486070c4e00c4153821b1f7e40a4405804a8013002409182a700163fd4386910480170a9c0058fbf0e1a4082004c4cb29ce4d9c16480310266132c018812b026a3efc283810d001104d626d800a8267086c813412b84364082021c0432a7d048609080eb020604ac85e90bf1e964054018953f026622f2095c50522a211fc4a081631ebe3c4c0998f608243005c075810302423d8485f95d702e504860958e75026a3d2c80a8031054e002c03884d3024104d68a880371282251c4a5894d22d2231c8f895411eba3d6c13294e71ea504ae095850522a211fc4a0894722d247c409c80bf026a13a47ad4139854e0a8479b4135817e) (q (ReplayFast.packedGroup 6 0x1152024d0fd220a202c153856b0c160272023d5bb250a3c9a01ed13f005100960128028803b002c0288005032e53a47ad8f631eba3d4c8cd82171ec1006e0068028801700a453e800b060e00240148fcd001700a400d801d007a01f4034800b004e03ba01ec02900a2028488940358052014482a808d222500be9b38028803b00a402a84e50036018c02f805114fa01a40008631005e5354236846f0d8e19fc34286cb2cd2035401a803d00c200cc00e80150e423d8c7fb82972d3900f6019806314fa16fc2dd87af0472018422c9480806b01a40288631000226a408c8ee900c100be014806909ca006c02f802f05b600f401a80470a6a1dec3c2805100d2207c00a8d46808f15fc9b780d6807b00a4929857f269a069c06b91b70b7a031a017c02900d2139400d806300be29f406f8535269a1e24017845b008e00f401ac0352cd1011e014805f00d202440798046807b1e143bd8051103d00be01980290036018c53e84e501be460c0d5912300be00042bf9669005e00d411f8060806b0144034863100022d1c2678060805f1dec02f805100d218c400d800100c629f436d87e1072e0c84017959900c100be0198789006a1e143bd881e803700a402882df003601543409183016245d43a4401b805200cc53e82df01f213ac06f805f002215fc028803d003601243a684a900b600bc9e785390c62046411989a900e500be014805b05be014402f857f007a006c024956d0c6200ba02dc02905be13ac028805f0afe00f400d80490e9a1bcc00887a5103d01268f380ed0165006e014803d14fa0b7c07c84eb01be017c2bf805100d6006c040804909521d34974966923ce1b2c9e780b300b60e441cb80d32c7651a43188bbd00fe21ec5e5404980520b7c035801b010200f4275805f00a201e45a38bb306b64e0c063804880f30144318406b80a2351a00dc029007a13ac02f808b003601ac3798beb00520b7c028803d0116017c275801b00d61bcc1fa87490d0615fc53e80f901be02cc0d5896700f20e54024d3cf2cd2034cb1d848728d205145db401b805200f404582df01f213ac02f857f00a212a43a6966923ce0fd405980bf0d6e0e5400d80c10b7a26a404d80491ead03069e7924d0b8d006e01485b7287a006c934408b80a218c404540b3ab6200a201ec03d00bd022e1f580db011621cc4358dda8117036c6ee88791c8d017e034802900be001a031c0c10051017e014808b00a2033c3178a7d09d6004416f80f901be038c03187490d021a0c0598393072a0e5c411805f2cd2437c88884f11ec502ce014805114fa259c1ba83fd2b72051a031c029006613ac008805108061344031405f879a017c5ee80b317bd028605090de811700a40658a7d01160022017c02f1a8d03560148a7d06b60b6c078408b89d60b7c04540bf80521fdc53e84eb25d2211434180d4811b04b4888408b81be466c0d59264810300a41ce80cb14fa13ac06f811e80ff2efc5dc83d117bd01460148a7d00a2002416f80f909d6037c00880f500d218b4934951b233602049d2832501d24f9c0d580d522462f5c301839b091a20dc44e854b03aa4a7c877868f0509014607a80bf000259a4030802901ea032c26780bf000259a423f8a7d00a201f479384e5054e0454b4e8fc480a300a401980f5019620642679669017e0004046857f00d229f408780f709ca01540e081150dde0464049805100fe008c8bd92ed02e23c048ce88950a121f6c045812481ef00a405f80f502b50376a8d802881a700a40088f270092414205dc02901fe440a046c02901ea01a4046817b017e034c272913f02760144014800101a6139402a85ed00464d9cad48a7d233a02ec06e8f271f8a413c15384832d3a59a206ec02914fa000406984e500aa17b49b380232b52467405d809301463d6c40c8611035203ea05fc02914fa13ac00882df0102014407c92af233a06ac05f408d805203d40348a7d01ee069c0d580fd09d60b7c934951b0102023407c80e912ce055c89186031afa0e6c24680dd0a963d5c8248feb20e205a45d340fd805215fca1c80f70356069c07a806914fa03f427295a926ce008c8ce80a30176042eb3480b5812602d207ec02901ea012a07bc02901ea44fc8db801b24d2012a07ac029032e10a48cd800702f218a40f940ef8126028a05ac2f11e4e02d482840e9acce00a206fc02906be0dac0d38c9e81af00a40d395dc81ab00a44b38c9e81a7012c01440cb8052058c05082591d9503060b180a11d9502fe193832520720b1205dc0fb2d6e3292028c02900a2069c03f40b390d2032a021c80b09b6130c021928e813b05d401885a2813703f4000408580d200141074069832a00a201ec0290c8a20bc09f803c80c300a4051856d020500f6014809d035a16140a584e9007a4ef42db82b280831424020402b80520a9c015403380d200a60148005065900a68cc8085000200cc07b809b029200a42808133027a043430780e9098e11fc63d918d28f900ce04d814900521404019813500c2133c1968133103218a4a06814f2a6a0104074409b80521404030832d010a042c0998031027a136c019813502fa03a4a9a8439098e11fc223894101364bf42b4936c8137018400a80f6805300cc09a8061099e0cb4042810b026604f48cc9535013605240be80e92b1611fc63d80f70d2a) (ReplayFast.packedGroup 6 0x1e14a27885100b207d2011c033001a001c00780110012133c53e84af097215ec011871f002a075c3e0803b1d9d008e014800700220024005800d0afa0edc00d804f000620642d585ad0b5e4904013902911d60574622400d800e003c0088009099e29f4031800d09720cec012871e801b00cc014800700220024267800d03821394011400d801a0096003801b0022002440c80270049003601480070dc6004400d8009099e013c0019669054e10e4263847f0f3600b400693e520a500b6001800b18fd003e0078007002200242678019891e010a007c00f003a419c014801b005a15c400780070022002402780192cd242fc85d90ad02fa22cc08b81052b02430200cc029003600b40038011009e00647f890d9013e10ec026940905e6253a00cc0290036001c008804f04d600c486e80191fe900c6014801b005a15c400380110012013c37b8003006204047f494091166045c4ab81051fee56040a682a30dd2064a018c02d1306006a016c00f00164052007c029003a001c008804f0006002c23f802d2046003c806402d891e001c0088009099e010c01480070022013c23f801d000600b4837800f21b100b601480070022013c00184c7003600c4a0483f1129d0076014801b000e004400484cf009e000c005802d091e015c00e8035202a3efc26392b712822534a048043203500d600382bd000600fc2638034807f00a400380110012133c24780430ae2013c00190bf217642b408b803f218201bc15295110179010e014803309ca53545939367227e17d40d24035805215c40038011009e000c018843900823fd47f884db0dd200fc4b18fe911ea246c2728055024100b60148007057a00440048e750cc60a9400a8025801a415200ec029003a0114003801b0022013c00590232216153c24781f90dd202e486c401d8052011400382bd00221a5424781f90512008c014800700221a540fc804f0906006c004817d003a041c32a90dd222601dc04440238052001c008804a803b00a400380110d2a07e4027848300360024001817d020e195403b8df100da437a00dc029000e0044004804f0006002c8109105217257440068041209a3fbc0be801b008a0af473a865501864404247910703f21f2c86b82891835006e003800b204242e40088003220a18d483a40078006001c00d801d000a068485c401d800e000c00680252091006e001802d0226006c00e8003000e1334011401b805a006c0069046805b001c00181a10036007426690ad216a008e37380b8803700a400e857114fa000c00384cd005a546c0d08bc7227e00040048187217e006c15590c113ce18a40118fda805b000c00380dd000200962b69668803b002c0038003203a15b480a4007a17a000c08180290006026c00590251d8e001c26386bf000a2f1c9ef910321b6443c2b886e9016d001e014809b003a000c26386bf0872002c1b0835d06b6409487d80411fe600348288005084605f49179103290e56040f785710c0e44440c3845321b6546c88784db000d008e0be9486803b0074011800b2049008e00280030062057ca6b809b0106440a00ec103000500360498002800f20aca42400380520034011802505be13ac7938f531eae11e40038f5f00163c4c72e8a7d255e061c00e80031ec603447ad4023801a3d4c7ab80051eb650244a784d500163c4c2b8843b000e3d7c1689400803b4a0420b88090552054c0a1892e801b00a427280071ebe002c7898e5d14fa546c89f936700463d84051818724b20b24372800508463d6c2b880091eae003400d8f6301f60e741cd81f7284a05340be829702a23c0200dc0290dca0154272882b0eaa183c4d7400d805200147ad86e500aa139430386291ec620ac3aa89ae800f00a40088007005a12bc00d8f53009a10ec0058f13001a00147ad8571003a3d8c9ca92fd057a05f479b81311e0100b6014801b1ea6133c0058f13001a00147ad8571002200747b1842926ca05c441d8016803b3d6c00880c91ec1006e014800d14fa2f1c2118011000a133c27280552662005c9b280151ec5005e01988510fee0c2a006c0290016397453e800d1ec6005c07384cf02c220648a18141282d005e0148f2700163c4c7ad818d001a3d8c00880251ec2002402788191e9611fc9db8f0100ca3cdc02293d1068100360068029002e061c00880251e4e002c7898e5d14fa002402784cf02c2043c30d8f4b08fe4edc780833d25024f1c1d3841701ca076409c812e802f00a4008913f004900360138f5a8017003400e800b0022009401e8029001a002c02880351ec5002e0068f4b006e002c7ae848100a23d8c7af864700590036005800d0022042c5078028801b00a400d800d1f9a070c00b800b29d2096c00280510092010c85d90bf215a430410b90b880933fdc153805a8087017445e88c1129a25149ad805f21f90036014800d2cd2002c05a803d005201ac01ac1ad0029006e01480350036065cb348063001629f402184e5016a011e2678114808700a400d8197001900d601a801b0052065c02381ad2cd2061c02480610086021a030c029032e06b400a80ba806b00a400d819701ce00d200dc061005244fc00d406181d600a200ec01d0051016e024803100e222f44a6805f1016016a02fd0f904ca435202dc8c322d222f44a68123251e096c86b91010cea))) (q (ReplayFast.packedGroup 5 0x144007809300460014012802b090e02aa001c00300663d4c04a800e800729f400c803d2cd200fc02684cf0022001c0198063008e00d400181270bea017c2f5852d067a046c9cf404d803259a4073803e8033016c004806702fa00640028015009a012c53e808e809b29f4008800902fa0064019806318de4b0200cc0670032039a021c015258100660218031007e133c0198019001d010e02180332511011614e8f268087123c03384cf008500ce022800d0066269a022c033009d00de005805c806700a4035803300d200fa019c17d006601b40228005089e11e40838487006e1404033801100ae01ac0268f5b1e2615c4037404d800a113c0088123009a131c0298525012a0092033c03f00d5015e31485130a2a05f401992fd103215f41db83cb068a270403b854a806f05f4035803f2b1600fc0088075007e133c0be85cb1026113c0368045000a041c9c093b30022048c01b848708f2013402b8a7d22e24e7ca818203015219cc22a8957117601c413180670e460414b2d407184824e0ca5180150dc24432036c04d000a113c014803302fa01ac01f803708ea1bdc0088487013601e4a048525129e255c4a188bb00e201cc280958b01c20414a878067195601b42498571089208448064073800a113c01f8011024611d401b804d00a653cc08e84931cb23cdc037864b011e3d72038c06b007e1bdc2278029013601e42928487000a0044091817d009a0cc4039850116ea0364029849300e218a404795530a9501e600292c5004901de1989553011e1f8203ac56900d901ce014806b007e05f4ac58061800a00540304071807e0044036c06d012a01be0028f5b1ec2045c7b1406d800a00940168117009501ae052803080d31bdc04d402980b60022001c00302ce00a2032c00324e600a2031c16300510186001817680bf0584014405d800601ec014405b800602b202cc003021200a202bc003065d0156001820e80a3000c04b404f8006094a025c00321450126b3c8028807f00a40018136807714a401440358006488c014403392fe00a2018c003210500b600190a08057000c84b402780063f52012c0032135008e001903c803b000c808401b800610c2007c003212100360018f40801713a4014400789ca00a2001c007000a000c0058c7f000e0014b348029000e0014001800b250213a40154007800e00440048003001600740068819002a430481491130c6a41f2006c029001a008c003801d0036004400484cf009e000c0058015218240a4889907d0872131c23f82a30dd24f943cd400d80460034003800f0022002453e808f085218a403a803b02fa4d9468c87db0a3a) (q (ReplayFast.packedGroup 3 0x44001915506b60bac002800f0031001600388192581000e003800300aa00140214003800618a402a40039032000c00884cf015e224c0058017000a00dc0bf8ca6801720640018011099e002c257801f018a170c3d996088033001c20a8f610032029c7ad401d8132001a00cc005000e02647934013808a001a007c095000d00360018f008013000c7e24007806200fc0088009006200340018027000e0074020802a800f00c401f8011001e001c0178065006200fc006801114fa024c0118049007610140098058801f15fc018803f001a0044016809300460014024803b02f200949aa802125fa012c4158031001a) (ReplayFast.packedGroup 2 0x2900ce00740088001000e01e47938009209a414c01c80852009000600185cf000e004400a8001000a18a49604005acd23c9c009800908fe5a72001c0030022001c267800f1ec20034793940d019a3c4a001c8190006018400d40039032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39879 : (runProg 6 (evenMask 217) (s39879,get4 s39879 0) p39879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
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
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h40 h68 h70 h85 h98 h104 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39879 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3155,Z7289,(R u1 Z5 1)⟩,⟨(R u65 Z859 65),Z4096,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1585 91),Z5081,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2432,Z5774,Z2432,Z2432⟩⟩,⟨⟨(R Z349 u72 72),Z3293,Z7563,(R Z349 u72 72)⟩,⟨Z1037,Z4296,Z1037,Z1037⟩,⟨(R u4 Z1834 4),Z5176,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2626,Z6276,Z2626,Z2626⟩⟩,⟨⟨(R u91 Z558 91),Z3491,(R (R Z7808 u40 40) u104 104),(R u91 Z558 91)⟩,⟨Z1210,Z4514,Z1210,Z1210⟩,⟨Z2117,(R Z5414 u120 120),Z2117,Z2117⟩,⟨Z2767,(R (R (R Z6909 u40 40) u70 70) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z3752,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u27 Z1399 27),Z4686,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z5611,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2936 121),Z7049,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3207 u94 94),(R (R Z7372 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z913,Z4142,Z913,Z913⟩,⟨Z1642,Z5099,Z1642,Z1642⟩,⟨(R Z2461 u40 40),Z5814,(R Z2461 u40 40),(R Z2461 u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3319,(R (R Z7665 u40 40) u104 104),(R u1 Z415 1)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4346,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5192,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2653,(R (R Z6462 u40 40) u104 104),Z2653,Z2653⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3543,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R Z1249 u120 120),Z4556,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5461,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z2801 u120 120),(R Z6934 u70 70),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z758,Z3800,Z758,Z758⟩,⟨Z1447,Z4726,Z1447,Z1447⟩,⟨Z2352,Z5669,Z2352,Z2352⟩,⟨(R u57 Z2955 57),(R Z7133 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3247,(R (R Z7446 u98 98) u108 108),(R u1 Z44 1)⟩,⟨Z933,Z4180,Z933,Z933⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5127,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2537,Z5860,Z2537,Z2537⟩⟩,⟨⟨Z481,Z3375,(R (R (R Z7747 u40 40) u98 98) u104 104),Z481⟩,⟨(R (R Z1143 u85 85) u94 94),Z4404,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z1905,Z5322,Z1905,Z1905⟩,⟨Z2671,(R (R Z6612 u40 40) u104 104),Z2671,Z2671⟩⟩,⟨⟨Z656,Z3632,Z656,Z656⟩,⟨(R u30 Z1325 30),Z4600,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2226,Z5493,Z2226,Z2226⟩,⟨Z2849,(R (R (R Z6974 u40 40) u70 70) u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u8 Z779 8),Z3835,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1505 30),Z5012,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2375,Z5707,Z2375,Z2375⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7182,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3271,Z7506,(R u8 (R u4 Z159 4) 8)⟩,⟨Z985,Z4244,Z985,Z985⟩,⟨Z1808,(R Z5153 u120 120),Z1808,Z1808⟩,⟨Z2578,(R Z6080 u70 70),Z2578,Z2578⟩⟩,⟨⟨Z508,Z3432,(R Z7777 u108 108),Z508⟩,⟨Z1193,Z4464,Z1193,Z1193⟩,⟨(R u101 Z1995 101),Z5377,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2699 u120 120),Z6696,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u30 Z681 30),Z3668,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1382 91),Z4652,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2243,Z5548,Z2243,Z2243⟩,⟨Z2872,(R (R (R Z7014 u40 40) u70 70) u104 104),Z2872,Z2872⟩⟩,⟨⟨Z809,Z3884,Z809,Z809⟩,⟨(R u30 Z1521 30),Z5041,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2406,Z5750,Z2406,Z2406⟩,⟨(R Z3101 u108 108),(R Z7252 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u30 Z3173 30),Z7302,(R u1 Z16 1)⟩,⟨Z885,Z4112,Z885,Z885⟩,⟨(R u91 Z1592 91),Z5085,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2436,(R Z5779 u120 120),Z2436,Z2436⟩⟩,⟨⟨(R u8 Z355 8),Z3300,(R Z7648 u98 98),(R u8 Z355 8)⟩,⟨(R Z1041 u68 68),Z4308,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5180,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2639,(R (R Z6317 u40 40) u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z576 4),Z3509,(R (R Z7812 u40 40) u104 104),(R u4 Z576 4)⟩,⟨(R u8 Z1215 8),Z4528,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2132,Z5431,Z2132,Z2132⟩,⟨Z2775,(R Z6916 u70 70),Z2775,Z2775⟩⟩,⟨⟨Z726,Z3757,Z726,Z726⟩,⟨(R u27 Z1404 27),(R Z4696 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),Z5636,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2942 121),Z7062,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3211,(R (R Z7376 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z920,Z4152,Z920,Z920⟩,⟨Z1652,Z5106,Z1652,Z1652⟩,⟨Z2477,(R Z5839 u120 120),Z2477,Z2477⟩⟩,⟨⟨(R u65 Z437 65),Z3326,Z7683,(R u65 Z437 65)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4360,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u101 Z1892 101),Z5215,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2657,(R (R (R Z6540 u40 40) u98 98) u104 104),Z2657,Z2657⟩⟩,⟨⟨Z628,Z3572,Z628,Z628⟩,⟨(R (R Z1253 u72 72) u120 120),Z4568,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2188,Z5465,Z2188,Z2188⟩,⟨(R Z2805 u120 120),(R Z6940 u70 70),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z763,Z3818,Z763,Z763⟩,⟨(R u30 (R u21 Z1456 21) 30),Z4909,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2356,(R Z5676 u120 120),Z2356,Z2356⟩,⟨(R u121 Z2975 121),(R (R (R Z7145 u40 40) u104 104) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨Z88,Z3258,(R (R (R Z7461 u40 40) u104 104) u108 108),Z88⟩,⟨(R u27 Z941 27),Z4188,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1735,Z5132,Z1735,Z1735⟩,⟨Z2554,(R Z5870 u120 120),Z2554,Z2554⟩⟩,⟨⟨Z485,Z3382,(R Z7762 u98 98),Z485⟩,⟨Z1148,Z4420,Z1148,Z1148⟩,⟨(R u37 Z1913 37),Z5333,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2677,(R (R Z6622 u40 40) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z669,Z3639,Z669,Z669⟩,⟨(R Z1354 u94 94),Z4612,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2230,(R Z5499 u120 120),Z2230,Z2230⟩,⟨(R Z2854 u120 120),(R (R Z6992 u70 70) u98 98),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z787,Z3859,Z787,Z787⟩,⟨(R u30 Z1509 30),Z5016,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2379,(R Z5713 u120 120),Z2379,Z2379⟩,⟨Z3052,Z7199,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3275,(R (R Z7524 u98 98) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u4 Z1003 4),Z4264,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1814,Z5158,Z1814,Z1814⟩,⟨(R Z2588 u98 98),(R Z6100 u70 70),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z512,Z3439,Z7793,Z512⟩,⟨(R Z1197 u85 85),Z4476,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1999 101),Z5388,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6885 u70 70),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u30 Z685 30),Z3716,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1387 91),Z4662,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,(R Z5583 u120 120),Z2276,Z2276⟩,⟨(R Z2883 u40 40),(R (R Z7021 u70 70) u108 108),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z816,Z4052,Z816,Z816⟩,⟨(R u30 Z1526 30),Z5057,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2414,(R Z5757 u120 120),Z2414,Z2414⟩,⟨(R u57 Z3106 57),(R (R Z7257 u40 40) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3187,(R (R Z7335 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z898,Z4124,Z898,Z898⟩,⟨Z1606,Z5089,Z1606,Z1606⟩,⟨Z2442,(R Z5785 u120 120),Z2442,Z2442⟩⟩,⟨⟨(R u8 Z361 8),Z3309,(R (R Z7652 u40 40) u104 104),(R u8 Z361 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4320,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1873 37),Z5184,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2645,Z6326,Z2645,Z2645⟩⟩,⟨⟨Z588,Z3517,(R (R Z7816 u40 40) u104 104),Z588⟩,⟨Z1219,(R Z4538 u120 120),Z1219,Z1219⟩,⟨Z2140,Z5441,Z2140,Z2140⟩,⟨Z2779,(R (R Z6922 u70 70) u98 98),Z2779,Z2779⟩⟩,⟨⟨Z748,Z3776,Z748,Z748⟩,⟨(R u91 Z1424 91),(R Z4710 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2336,Z5653,Z2336,Z2336⟩,⟨(R u57 Z2947 57),(R (R Z7087 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3233,Z7387,(R u4 (R u1 Z36 1) 4)⟩,⟨Z925,Z4162,Z925,Z925⟩,⟨(R Z1656 u94 94),Z5113,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z5847 u120 120),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z455,Z3341,(R Z7737 u98 98),Z455⟩,⟨(R u30 Z1109 30),Z4372,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z1896 101),(R Z5273 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2661,(R Z6556 u98 98),Z2661,Z2661⟩⟩,⟨⟨(R Z640 u5 5),Z3601,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4576 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,Z5470,Z2214,Z2214⟩,⟨Z2813,(R Z6947 u70 70),Z2813,Z2813⟩⟩,⟨⟨Z770,Z3823,Z770,Z770⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z4917 u120 120),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2367,Z5692,Z2367,Z2367⟩,⟨(R u121 Z2979 121),(R (R Z7149 u40 40) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3263,(R (R Z7465 u40 40) u104 104),(R u65 Z125 65)⟩,⟨(R u91 Z967 91),Z4206,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1773,Z5137,Z1773,Z1773⟩,⟨Z2561,(R Z6040 u70 70),Z2561,Z2561⟩⟩,⟨⟨Z495,Z3390,(R Z7767 u98 98),Z495⟩,⟨(R u21 Z1163 21),Z4436,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z5358,(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨Z2687,(R Z6630 u108 108),Z2687,Z2687⟩⟩,⟨⟨Z673,Z3645,Z673,Z673⟩,⟨(R u27 Z1364 27),Z4626,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2234,(R Z5505 u120 120),Z2234,Z2234⟩,⟨Z2858,(R (R Z6998 u70 70) u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u8 Z794 8),Z3863,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1513 30),Z5020,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2383,(R Z5734 u120 120),Z2383,Z2383⟩,⟨Z3075,Z7213,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3279,(R (R (R Z7539 u40 40) u104 104) u108 108),(R Z272 u5 5)⟩,⟨Z1016,Z4276,Z1016,Z1016⟩,⟨Z1820,Z5163,Z1820,Z1820⟩,⟨(R Z2593 u98 98),(R (R Z6202 u40 40) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u27 Z531 27),Z3446,(R (R (R Z7800 u40 40) u104 104) u108 108),(R u27 Z531 27)⟩,⟨Z1201,Z4490,Z1201,Z1201⟩,⟨(R u57 Z2083 57),Z5402,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u101 Z2738 101),(R Z6895 u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z689,Z3727,Z689,Z689⟩,⟨(R u91 Z1391 91),Z4670,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),(R Z5594 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2916 57),(R Z7027 u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4068,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1559 27),(R Z5069 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2418,Z5763,Z2418,Z2418⟩,⟨(R u121 Z3136 121),(R (R Z7268 u40 40) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3198,(R Z7358 u98 98),(R u65 Z24 65)⟩,⟨Z908,Z4132,Z908,Z908⟩,⟨Z1626,Z5093,Z1626,Z1626⟩,⟨Z2451,Z5793,Z2451,Z2451⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),(R Z3314 u120 120),(R (R Z7661 u40 40) u104 104),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u21 Z1096 21),Z4330,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1880 37),(R Z5188 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2649,(R (R Z6370 u40 40) u104 104),Z2649,Z2649⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3524,Z7836,(R (R Z613 u68 68) u108 108)⟩,⟨Z1229,Z4546,Z1229,Z1229⟩,⟨(R (R Z2165 u98 98) u108 108),Z5452,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2797,(R Z6927 u70 70),Z2797,Z2797⟩⟩,⟨⟨Z753,Z3787,Z753,Z753⟩,⟨(R u91 Z1428 91),(R Z4718 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2345,Z5662,Z2345,Z2345⟩,⟨(R u57 Z2951 57),(R Z7111 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3240,Z7408,(R u1 Z40 1)⟩,⟨Z929,Z4172,Z929,Z929⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5117,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2519 121),Z5851,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z472,Z3357,(R (R (R Z7743 u40 40) u98 98) u104 104),Z472⟩,⟨Z1114,Z4392,Z1114,Z1114⟩,⟨(R u101 Z1901 101),Z5297,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2665,Z6588,Z2665,Z2665⟩⟩,⟨⟨Z645,Z3614,Z645,Z645⟩,⟨Z1307,Z4588,Z1307,Z1307⟩,⟨(R Z2221 u108 108),Z5487,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2829,(R Z6956 u70 70),Z2829,Z2829⟩⟩,⟨⟨Z774,Z3829,Z774,Z774⟩,⟨(R u30 Z1501 30),Z4984,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2371,Z5699,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7162,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3267,(R Z7473 u108 108),(R u65 Z130 65)⟩,⟨(R u91 Z977 91),Z4230,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1797,Z5148,Z1797,Z1797⟩,⟨Z2567,(R (R (R Z6070 u40 40) u70 70) u104 104),Z2567,Z2567⟩⟩,⟨⟨Z501,Z3413,(R (R Z7772 u40 40) u104 104),Z501⟩,⟨Z1181,Z4448,Z1181,Z1181⟩,⟨(R u37 Z1971 37),Z5366,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2694 u120 120),Z6660,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u30 Z677 30),Z3661,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1378 91),Z4640,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2239,Z5535,Z2239,Z2239⟩,⟨Z2864,(R (R (R Z7010 u40 40) u70 70) u104 104),Z2864,Z2864⟩⟩,⟨⟨Z800,Z3875,Z800,Z800⟩,⟨(R u30 Z1517 30),Z5029,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2395,(R Z5739 u120 120),Z2395,Z2395⟩,⟨Z3093,Z7232,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z343,Z3283,(R (R Z7543 u40 40) u104 104),Z343⟩,⟨Z1028,Z4286,Z1028,Z1028⟩,⟨(R u4 Z1827 4),Z5172,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2616,(R (R Z6262 u40 40) u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u91 Z548 91),Z3465,(R (R Z7804 u40 40) u104 104),(R u91 Z548 91)⟩,⟨Z1206,Z4504,Z1206,Z1206⟩,⟨(R u121 Z2102 121),(R Z5408 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2754,(R Z6901 u70 70),Z2754,Z2754⟩⟩,⟨⟨Z701,Z3743,Z701,Z701⟩,⟨(R u27 Z1395 27),(R Z4678 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),Z5606,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2932 121),(R Z7033 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z830,Z4082,Z830,Z830⟩,⟨(R u27 Z1571 27),Z5074,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2427,(R Z5770 u120 120),Z2427,Z2427⟩,⟨(R u121 Z3143 121),(R Z7272 u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3158,(R Z7297 u98 98),(R u1 Z9 1)⟩,⟨(R u65 Z866 65),Z4098,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),Z5082,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2433,(R Z5775 u120 120),Z2433,Z2433⟩⟩,⟨⟨(R Z350 u72 72),Z3294,(R (R (R Z7644 u40 40) u98 98) u104 104),(R Z350 u72 72)⟩,⟨(R Z1038 u68 68),(R Z4300 u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u4 Z1838 4),Z5177,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2627,Z6280,Z2627,Z2627⟩⟩,⟨⟨Z560,Z3493,(R (R Z7809 u40 40) u104 104),Z560⟩,⟨(R u8 Z1211 8),Z4516,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2122,Z5415,Z2122,Z2122⟩,⟨Z2768,(R (R Z6910 u70 70) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z3753,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u27 Z1400 27),Z4688,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),Z5615,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2939 121),Z7053,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3208 u94 94),(R (R Z7373 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z914,Z4144,Z914,Z914⟩,⟨Z1649,Z5100,Z1649,Z1649⟩,⟨Z2464,Z5820,Z2464,Z2464⟩⟩,⟨⟨(R u1 Z424 1),Z3321,(R (R Z7666 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R u21 Z1101 21),Z4348,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1889 101),Z5206,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2654,(R (R Z6464 u40 40) u104 104),Z2654,Z2654⟩⟩,⟨⟨Z618,Z3563,Z618,Z618⟩,⟨(R (R Z1250 u72 72) u120 120),Z4560,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2170,Z5462,Z2170,Z2170⟩,⟨(R Z2802 u120 120),(R (R Z6936 u70 70) u98 98),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z759,Z3810,Z759,Z759⟩,⟨(R u30 (R u21 Z1449 21) 30),Z4728,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2353,Z5670,Z2353,Z2353⟩,⟨(R u57 Z2956 57),(R Z7134 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3251,(R Z7447 u98 98),(R u1 Z45 1)⟩,⟨Z934,Z4182,Z934,Z934⟩,⟨Z1726,Z5128,Z1726,Z1726⟩,⟨Z2541,(R Z5863 u120 120),Z2541,Z2541⟩⟩,⟨⟨Z482,Z3376,(R (R Z7750 u98 98) u108 108),Z482⟩,⟨(R (R (R Z1145 u70 70) u85 85) u94 94),(R Z4408 u120 120),(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,⟨(R u37 Z1910 37),(R Z5323 u120 120),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2673,(R (R Z6614 u40 40) u104 104),Z2673,Z2673⟩⟩,⟨⟨Z665,Z3633,Z665,Z665⟩,⟨Z1331,Z4604,Z1331,Z1331⟩,⟨Z2227,Z5494,Z2227,Z2227⟩,⟨Z2850,(R (R Z6975 u70 70) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z782 8),Z3840,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1506 30),Z5013,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2376,Z5708,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7192 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3272,Z7509,(R u8 (R u4 Z160 4) 8)⟩,⟨Z989,Z4252,Z989,Z989⟩,⟨Z1811,Z5154,Z1811,Z1811⟩,⟨Z2580,(R Z6084 u70 70),Z2580,Z2580⟩⟩,⟨⟨Z509,Z3433,(R Z7781 u108 108),Z509⟩,⟨Z1194,Z4468,Z1194,Z1194⟩,⟨(R u101 Z1996 101),(R Z5378 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2700,Z6698,Z2700,Z2700⟩⟩,⟨⟨Z682,Z3670,Z682,Z682⟩,⟨(R u91 Z1383 91),Z4656,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2245,Z5550,Z2245,Z2245⟩,⟨Z2874,(R (R (R Z7015 u40 40) u70 70) u104 104),Z2874,Z2874⟩⟩,⟨⟨Z810,Z3885,Z810,Z810⟩,⟨(R u30 Z1523 30),(R Z5051 u120 120),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2408,Z5751,Z2408,Z2408⟩,⟨(R Z3102 u108 108),(R Z7253 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u30 Z3174 30),Z7303,(R u1 Z17 1)⟩,⟨Z894,Z4116,Z894,Z894⟩,⟨(R u91 Z1596 91),Z5086,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2438,Z5780,Z2438,Z2438⟩⟩,⟨⟨(R u8 Z356 8),Z3302,(R Z7649 u98 98),(R u8 Z356 8)⟩,⟨(R u21 Z1044 21),Z4312,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5181,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2641,(R (R Z6318 u40 40) u104 104),Z2641,Z2641⟩⟩,⟨⟨Z578,Z3510,(R (R Z7813 u40 40) u104 104),Z578⟩,⟨Z1216,Z4530,Z1216,Z1216⟩,⟨Z2134,Z5432,Z2134,Z2134⟩,⟨Z2776,(R Z6917 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z727,Z3762,Z727,Z727⟩,⟨(R u91 Z1421 91),Z4700,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2325,Z5637,Z2325,Z2325⟩,⟨(R u121 Z2944 121),(R (R Z7074 u40 40) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3219,(R Z7378 u108 108),(R u65 Z33 65)⟩,⟨Z921,Z4154,Z921,Z921⟩,⟨(R Z1653 u94 94),Z5108,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5841,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z3327,Z7685,(R u65 Z441 65)⟩,⟨(R u21 Z1105 21),Z4362,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1893 101),Z5221,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2658,(R (R Z6542 u98 98) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z631,Z3574,Z631,Z631⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4570,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2193,Z5466,Z2193,Z2193⟩,⟨Z2806,(R Z6942 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z764,Z3820,Z764,Z764⟩,⟨(R u21 Z1461 21),Z4911,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2358,Z5678,Z2358,Z2358⟩,⟨(R u121 Z2976 121),(R (R Z7146 u40 40) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3259,(R (R Z7462 u40 40) u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u27 Z945 27),Z4192,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1736,(R Z5134 u120 120),Z1736,Z1736⟩,⟨Z2557,(R Z5871 u120 120),Z2557,Z2557⟩⟩,⟨⟨Z488,Z3384,(R Z7763 u98 98),Z488⟩,⟨(R u21 Z1151 21),Z4424,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1914 37),Z5353,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2681,(R (R Z6624 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z670,Z3641,Z670,Z670⟩,⟨(R Z1355 u94 94),Z4616,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2231,Z5500,Z2231,Z2231⟩,⟨(R Z2855 u120 120),(R (R (R (R Z6993 u40 40) u70 70) u98 98) u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u8 Z788 8),Z3860,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1510 30),(R Z5017 u120 120),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2380,Z5714,Z2380,Z2380⟩,⟨Z3069,(R Z7205 u98 98),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3276,(R Z7525 u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u4 Z1005 4),Z4268,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1815,Z5159,Z1815,Z1815⟩,⟨(R Z2590 u98 98),(R (R Z6138 u40 40) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u27 Z518 27),Z3441,(R (R (R Z7797 u40 40) u104 104) u108 108),(R u27 Z518 27)⟩,⟨(R Z1198 u85 85),Z4480,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2000 101),(R Z5399 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2729 101),(R Z6887 u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z686,Z3718,Z686,Z686⟩,⟨(R u91 Z1388 91),Z4664,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),Z5587,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2884 u40 40),(R Z7022 u70 70),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z819,Z4056,Z819,Z819⟩,⟨Z1553,Z5065,Z1553,Z1553⟩,⟨Z2415,Z5758,Z2415,Z2415⟩,⟨(R u57 Z3111 57),(R (R (R Z7265 u40 40) u104 104) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3192,Z7337,(R u65 Z21 65)⟩,⟨Z901,Z4126,Z901,Z901⟩,⟨(R u30 Z1620 30),Z5090,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2445,Z5787,Z2445,Z2445⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),(R Z3311 u120 120),Z7656,(R u8 (R u4 Z364 4) 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4322,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1875 37),Z5185,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2646,Z6328,Z2646,Z2646⟩⟩,⟨⟨Z592,Z3519,(R (R Z7817 u40 40) u104 104),Z592⟩,⟨(R u8 Z1220 8),(R Z4540 u120 120),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2150,Z5443,Z2150,Z2150⟩,⟨Z2784,(R (R (R Z6924 u40 40) u70 70) u104 104),Z2784,Z2784⟩⟩,⟨⟨Z750,Z3783,Z750,Z750⟩,⟨(R u91 Z1425 91),(R Z4712 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2339,Z5656,Z2339,Z2339⟩,⟨(R u57 Z2948 57),Z7091,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3234,Z7394,(R u4 (R u1 Z37 1) 4)⟩,⟨Z926,Z4164,Z926,Z926⟩,⟨Z1657,Z5114,Z1657,Z1657⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z5848 u120 120),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z459,Z3351,(R Z7738 u98 98),Z459⟩,⟨(R u30 Z1110 30),Z4380,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z1897 101),Z5276,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2662,(R Z6564 u98 98),Z2662,Z2662⟩⟩,⟨⟨(R Z642 u5 5),Z3602,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4578,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2217 u108 108),Z5472,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2815,(R (R Z6949 u70 70) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z771,Z3824,Z771,Z771⟩,⟨(R (R Z1495 u85 85) u94 94),Z4939,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2368,(R Z5694 u120 120),Z2368,Z2368⟩,⟨(R u121 Z2980 121),(R (R Z7150 u40 40) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3264,(R (R Z7466 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R u91 Z970 91),Z4212,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,Z5138,Z1787,Z1787⟩,⟨Z2562,(R Z6044 u70 70),Z2562,Z2562⟩⟩,⟨⟨Z497,Z3403,(R (R (R Z7769 u40 40) u104 104) u108 108),Z497⟩,⟨(R u21 Z1164 21),Z4440,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1958,(R Z5359 u120 120),Z1958,Z1958⟩,⟨Z2688,(R Z6636 u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u30 Z674 30),Z3647,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1372 27),Z4628,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2235,Z5506,Z2235,Z2235⟩,⟨Z2860,(R (R (R Z7001 u40 40) u70 70) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u8 Z795 8),Z3864,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u30 Z1514 30),Z5021,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2388,Z5735,Z2388,Z2388⟩,⟨Z3076,(R Z7228 u98 98),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z300,Z3280,(R (R Z7540 u40 40) u104 104),Z300⟩,⟨Z1019,Z4278,Z1019,Z1019⟩,⟨Z1821,Z5164,Z1821,Z1821⟩,⟨Z2594,(R Z6206 u108 108),Z2594,Z2594⟩⟩,⟨⟨(R u91 Z541 91),Z3447,(R (R (R Z7801 u40 40) u104 104) u108 108),(R u91 Z541 91)⟩,⟨Z1202,Z4492,Z1202,Z1202⟩,⟨(R u121 Z2093 121),Z5403,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2740 101),(R Z6897 u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u30 Z690 30),Z3729,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1392 91),Z4672,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2294 37),Z5596,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2929 57),(R Z7030 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4072,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1560 27),Z5070,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2420,Z5765,Z2420,Z2420⟩,⟨(R u121 Z3137 121),(R (R Z7269 u40 40) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3201,(R (R Z7362 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z909,Z4134,Z909,Z909⟩,⟨Z1631,Z5095,Z1631,Z1631⟩,⟨Z2454,Z5799,Z2454,Z2454⟩⟩,⟨⟨Z406,(R Z3315 u120 120),(R (R Z7662 u40 40) u104 104),Z406⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4332,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u37 Z1882 37),(R Z5189 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2650,(R (R Z6372 u40 40) u104 104),Z2650,Z2650⟩⟩,⟨⟨(R Z614 u108 108),Z3525,Z7839,(R Z614 u108 108)⟩,⟨Z1232,Z4548,Z1232,Z1232⟩,⟨(R Z2166 u108 108),Z5454,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2798,(R Z6928 u70 70),Z2798,Z2798⟩⟩,⟨⟨Z754,Z3793,Z754,Z754⟩,⟨(R u91 Z1429 91),(R Z4720 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,Z5665,Z2348,Z2348⟩,⟨(R u57 Z2952 57),Z7112,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3241,(R Z7424 u98 98),(R u1 Z41 1)⟩,⟨Z930,(R Z4174 u120 120),Z930,Z930⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5123 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2525 121),(R Z5853 u120 120),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z475,Z3359,(R (R (R Z7744 u40 40) u98 98) u104 104),Z475⟩,⟨(R u30 Z1115 30),Z4396,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u101 Z1902 101),Z5310,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2666,(R (R (R Z6602 u40 40) u104 104) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z647,Z3616,Z647,Z647⟩,⟨(R u30 Z1318 30),Z4592,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2222,(R Z5490 u120 120),Z2222,Z2222⟩,⟨Z2830,(R Z6957 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z775,Z3830,Z775,Z775⟩,⟨(R u30 Z1502 30),Z4992,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2372,(R Z5702 u120 120),Z2372,Z2372⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7167,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3268,Z7474,(R Z139 u68 68)⟩,⟨(R u91 Z979 91),Z4232,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1799,Z5150,Z1799,Z1799⟩,⟨Z2568,(R (R (R Z6071 u40 40) u70 70) u104 104),Z2568,Z2568⟩⟩,⟨⟨Z504,Z3415,(R (R Z7773 u40 40) u104 104),Z504⟩,⟨Z1182,Z4452,Z1182,Z1182⟩,⟨(R u37 Z1972 37),Z5373,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2695 u120 120),Z6668,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z678,Z3663,Z678,Z678⟩,⟨(R u91 Z1379 91),Z4644,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2240,(R Z5538 u120 120),Z2240,Z2240⟩,⟨Z2866,(R (R (R Z7011 u40 40) u70 70) u104 104),Z2866,Z2866⟩⟩,⟨⟨Z804,Z3880,Z804,Z804⟩,⟨(R u30 Z1518 30),Z5033,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2401,(R Z5747 u120 120),Z2401,Z2401⟩,⟨Z3096,(R (R (R Z7249 u40 40) u98 98) u104 104),Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z345,Z3284,(R (R Z7544 u40 40) u104 104),Z345⟩,⟨Z1030,Z4288,Z1030,Z1030⟩,⟨(R u4 Z1828 4),Z5173,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2618,(R (R Z6264 u40 40) u104 104),Z2618,Z2618⟩⟩,⟨⟨(R u91 Z554 91),Z3470,(R (R Z7805 u40 40) u104 104),(R u91 Z554 91)⟩,⟨(R u8 Z1207 8),Z4506,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2106 121),Z5409,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2755,(R Z6902 u70 70),Z2755,Z2755⟩⟩,⟨⟨Z704,Z3745,Z704,Z704⟩,⟨(R u27 Z1396 27),(R Z4680 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),Z5608,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2933 121),(R Z7043 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4084,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1572 27),Z5076,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2429,Z5771,Z2429,Z2429⟩,⟨(R u121 Z3144 121),Z7279,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u30 Z3168 30),(R (R Z7299 u40 40) u104 104),(R u1 Z10 1)⟩,⟨(R Z878 u85 85),Z4104,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1590 91),Z5083,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2434,Z5776,Z2434,Z2434⟩⟩,⟨⟨Z352,Z3296,(R (R Z7645 u98 98) u108 108),Z352⟩,⟨(R Z1039 u68 68),Z4302,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5178,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2630,Z6286,Z2630,Z2630⟩⟩,⟨⟨Z565,Z3495,(R (R Z7810 u40 40) u104 104),Z565⟩,⟨Z1212,Z4520,Z1212,Z1212⟩,⟨Z2128,Z5417,Z2128,Z2128⟩,⟨Z2771,(R Z6911 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z3754,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u27 Z1401 27),Z4690,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z5616,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2940 121),(R Z7058 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3209 u94 94),(R (R Z7374 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z916,Z4148,Z916,Z916⟩,⟨Z1650,Z5101,Z1650,Z1650⟩,⟨Z2465,Z5821,Z2465,Z2465⟩⟩,⟨⟨Z429,Z3323,(R Z7667 u108 108),Z429⟩,⟨(R u21 Z1102 21),Z4352,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1890 101),Z5211,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2655,(R Z6536 u98 98),Z2655,Z2655⟩⟩,⟨⟨Z619,Z3564,Z619,Z619⟩,⟨(R (R Z1251 u72 72) u120 120),Z4564,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2175,Z5463,Z2175,Z2175⟩,⟨(R Z2803 u120 120),(R Z6937 u70 70),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z760,Z3813,Z760,Z760⟩,⟨(R u30 Z1450 30),Z4732,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2354,Z5671,Z2354,Z2354⟩,⟨(R u121 Z2973 121),(R Z7136 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3252,(R Z7448 u98 98),(R u65 Z69 65)⟩,⟨Z935,Z4184,Z935,Z935⟩,⟨Z1729,Z5129,Z1729,Z1729⟩,⟨Z2551,(R Z5865 u120 120),Z2551,Z2551⟩⟩,⟨⟨Z483,Z3378,(R Z7755 u98 98),Z483⟩,⟨(R (R (R Z1146 u70 70) u85 85) u94 94),Z4412,(R (R (R Z1146 u70 70) u85 85) u94 94),(R (R (R Z1146 u70 70) u85 85) u94 94)⟩,⟨(R u37 Z1911 37),Z5324,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2675,(R (R Z6616 u40 40) u104 104),Z2675,Z2675⟩⟩,⟨⟨Z666,Z3635,Z666,Z666⟩,⟨Z1347,(R Z4608 u120 120),Z1347,Z1347⟩,⟨Z2228,(R Z5495 u120 120),Z2228,Z2228⟩,⟨Z2852,(R Z6976 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z785 8),Z3854,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1507 30),Z5014,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2377,Z5710,Z2377,Z2377⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7194 u40 40) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3273,Z7510,(R u4 Z161 4)⟩,⟨(R u4 Z992 4),Z4256,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1812,Z5155,Z1812,Z1812⟩,⟨Z2582,(R Z6088 u70 70),Z2582,Z2582⟩⟩,⟨⟨Z510,Z3434,Z7783,Z510⟩,⟨(R Z1195 u85 85),Z4472,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1997 101),Z5379,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u37 Z2703 37),Z6700,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u30 Z683 30),Z3708,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1384 91),(R Z4658 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2247,Z5552,Z2247,Z2247⟩,⟨Z2877,(R (R Z7016 u70 70) u108 108),Z2877,Z2877⟩⟩,⟨⟨Z813,Z3886,Z813,Z813⟩,⟨(R u30 Z1524 30),(R Z5052 u120 120),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2409,Z5752,Z2409,Z2409⟩,⟨(R Z3103 u108 108),(R Z7254 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u30 Z3178 30),(R (R Z7312 u40 40) u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z4120,Z896,Z896⟩,⟨(R u91 Z1597 91),Z5087,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2439,(R Z5783 u120 120),Z2439,Z2439⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3303,(R Z7650 u98 98),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4316,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5182,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2642,(R (R Z6319 u40 40) u104 104),Z2642,Z2642⟩⟩,⟨⟨(R u4 Z580 4),Z3512,(R (R Z7814 u40 40) u104 104),(R u4 Z580 4)⟩,⟨(R u8 Z1217 8),Z4532,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2135,Z5433,Z2135,Z2135⟩,⟨Z2777,(R Z6918 u70 70),Z2777,Z2777⟩⟩,⟨⟨Z728,Z3763,Z728,Z728⟩,⟨(R u91 Z1422 91),Z4704,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,(R Z5647 u120 120),Z2329,Z2329⟩,⟨(R u121 Z2945 121),Z7083,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3220,Z7383,(R u65 Z34 65)⟩,⟨Z922,Z4156,Z922,Z922⟩,⟨(R Z1654 u94 94),Z5109,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z5843 u120 120),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z443 65),Z3337,(R (R (R Z7733 u40 40) u98 98) u104 104),(R u65 Z443 65)⟩,⟨(R u30 Z1106 30),Z4364,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1894 101),Z5248,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2659,(R (R Z6544 u98 98) u108 108),Z2659,Z2659⟩⟩,⟨⟨Z637,Z3575,Z637,Z637⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4572,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2207,Z5468,Z2207,Z2207⟩,⟨Z2811,(R Z6943 u70 70),Z2811,Z2811⟩⟩,⟨⟨Z765,Z3821,Z765,Z765⟩,⟨(R u21 Z1467 21),Z4912,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2361,(R Z5689 u120 120),Z2361,Z2361⟩,⟨(R u121 Z2977 121),(R (R Z7147 u40 40) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3260,(R (R Z7463 u40 40) u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u27 Z954 27),Z4196,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1737,Z5135,Z1737,Z1737⟩,⟨Z2558,Z5872,Z2558,Z2558⟩⟩,⟨⟨Z491,Z3385,(R Z7764 u98 98),Z491⟩,⟨(R u21 Z1152 21),Z4428,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1915 37),Z5354,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2682,(R (R Z6626 u40 40) u104 104),Z2682,Z2682⟩⟩,⟨⟨Z671,Z3642,Z671,Z671⟩,⟨(R Z1356 u94 94),Z4620,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2232,(R Z5503 u120 120),Z2232,Z2232⟩,⟨(R Z2856 u120 120),(R (R Z6995 u70 70) u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u8 Z791 8),Z3861,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1511 30),Z5018,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2381,Z5715,Z2381,Z2381⟩,⟨Z3073,(R (R Z7207 u40 40) u104 104),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3277,(R Z7528 u98 98),(R u8 Z261 8)⟩,⟨(R u4 Z1008 4),Z4272,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1817,(R Z5161 u120 120),Z1817,Z1817⟩,⟨(R Z2591 u98 98),(R (R Z6140 u40 40) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u27 Z522 27),Z3443,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u27 Z522 27)⟩,⟨Z1199,Z4484,Z1199,Z1199⟩,⟨(R u57 Z2067 57),Z5400,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2732 101),(R (R (R Z6893 u40 40) u70 70) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u30 Z687 30),Z3725,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1389 91),Z4666,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2284 37),Z5588,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z2885 u40 40),(R Z7023 u70 70),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z822,Z4060,Z822,Z822⟩,⟨(R u27 Z1554 27),Z5066,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2416,Z5760,Z2416,Z2416⟩,⟨(R u57 Z3118 57),(R (R Z7266 u40 40) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3195,(R (R (R Z7354 u40 40) u98 98) u104 104),(R u65 Z22 65)⟩,⟨Z904,Z4128,Z904,Z904⟩,⟨(R u30 Z1621 30),Z5091,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2447,Z5788,Z2447,Z2447⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),(R Z3312 u120 120),Z7658,(R u8 (R u4 Z365 4) 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4324,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1876 37),Z5186,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2647,Z6332,Z2647,Z2647⟩⟩,⟨⟨Z603,Z3521,(R Z7822 u108 108),Z603⟩,⟨(R u8 Z1221 8),Z4542,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2162,Z5444,Z2162,Z2162⟩,⟨Z2788,(R (R Z6925 u70 70) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z751,Z3784,Z751,Z751⟩,⟨(R u91 Z1426 91),(R Z4714 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,(R Z5659 u120 120),Z2341,Z2341⟩,⟨(R u57 Z2949 57),Z7092,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3236,Z7399,(R u4 (R u1 Z38 1) 4)⟩,⟨Z927,Z4166,Z927,Z927⟩,⟨(R Z1658 u94 94),Z5115,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2490 57),(R Z5849 u120 120),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z463,Z3352,(R (R (R (R Z7741 u40 40) u98 98) u104 104) u108 108),Z463⟩,⟨(R u30 Z1112 30),Z4384,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u101 Z1898 101),Z5283,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2663,(R (R Z6570 u40 40) u104 104),Z2663,Z2663⟩⟩,⟨⟨(R Z643 u5 5),Z3603,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4580,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2219 u108 108),Z5479,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2824,(R Z6950 u70 70),Z2824,Z2824⟩⟩,⟨⟨Z772,Z3825,Z772,Z772⟩,⟨(R Z1496 u94 94),Z4965,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2369,Z5695,Z2369,Z2369⟩,⟨(R u121 Z2981 121),(R (R Z7151 u40 40) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3265,(R (R Z7467 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z4220,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,(R Z5144 u120 120),Z1788,Z1788⟩,⟨Z2563,(R Z6056 u70 70),Z2563,Z2563⟩⟩,⟨⟨Z498,Z3408,(R (R Z7770 u40 40) u104 104),Z498⟩,⟨Z1173,Z4444,Z1173,Z1173⟩,⟨(R u37 Z1969 37),Z5360,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2689,(R Z6640 u108 108),Z2689,Z2689⟩⟩,⟨⟨Z675,Z3649,Z675,Z675⟩,⟨(R u27 Z1374 27),(R Z4636 u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2236,Z5507,Z2236,Z2236⟩,⟨Z2861,(R Z7005 u70 70),Z2861,Z2861⟩⟩,⟨⟨Z796,Z3866,Z796,Z796⟩,⟨(R u30 Z1515 30),Z5022,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2389,Z5736,Z2389,Z2389⟩,⟨Z3077,(R (R Z7230 u40 40) u104 104),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3281,(R (R Z7541 u40 40) u104 104),(R u8 Z308 8)⟩,⟨Z1022,Z4280,Z1022,Z1022⟩,⟨(R u4 Z1822 4),Z5165,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2600,Z6210,Z2600,Z2600⟩⟩,⟨⟨(R u91 Z544 91),Z3449,(R (R (R Z7802 u40 40) u104 104) u108 108),(R u91 Z544 91)⟩,⟨Z1203,Z4496,Z1203,Z1203⟩,⟨(R u121 Z2096 121),(R Z5404 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2748 u85 85),(R Z6898 u70 70),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u30 Z691 30),Z3739,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1393 91),Z4674,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2296 37),Z5601,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2930 121),(R Z7031 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4076,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1565 27),Z5071,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2421,Z5767,Z2421,Z2421⟩,⟨(R u121 Z3138 121),(R (R Z7270 u40 40) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3205,(R (R (R Z7370 u40 40) u104 104) u108 108),(R u65 Z26 65)⟩,⟨Z910,Z4136,Z910,Z910⟩,⟨Z1640,Z5096,Z1640,Z1640⟩,⟨Z2458,Z5805,Z2458,Z2458⟩⟩,⟨⟨(R u1 Z408 1),(R Z3316 u120 120),(R (R Z7663 u40 40) u104 104),(R u1 Z408 1)⟩,⟨(R u21 Z1098 21),Z4336,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1883 37),Z5190,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2651,(R Z6454 u98 98),Z2651,Z2651⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3536,Z7849,(R (R Z615 u68 68) u108 108)⟩,⟨Z1238,Z4552,Z1238,Z1238⟩,⟨(R (R Z2167 u98 98) u108 108),Z5457,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2799,(R Z6931 u70 70),Z2799,Z2799⟩⟩,⟨⟨Z755,Z3794,Z755,Z755⟩,⟨(R u91 Z1430 91),Z4722,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2350,Z5666,Z2350,Z2350⟩,⟨(R u57 Z2953 57),Z7116,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3245,(R (R Z7426 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z931,(R Z4176 u120 120),Z931,Z931⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5125,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2529 121),Z5854,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z478,Z3372,(R (R (R Z7745 u40 40) u98 98) u104 104),Z478⟩,⟨Z1134,Z4398,Z1134,Z1134⟩,⟨(R u101 Z1903 101),Z5315,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2667,(R (R Z6606 u40 40) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z648,Z3619,Z648,Z648⟩,⟨(R u30 Z1319 30),Z4596,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2224,Z5491,Z2224,Z2224⟩,⟨Z2845,(R (R Z6972 u70 70) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z776,Z3832,Z776,Z776⟩,⟨(R u30 Z1503 30),Z5002,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2373,(R Z5704 u120 120),Z2373,Z2373⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7178 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3269,(R Z7502 u98 98),(R u8 (R u4 Z147 4) 8)⟩,⟨(R u91 Z980 91),Z4236,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1800,Z5151,Z1800,Z1800⟩,⟨Z2571,(R (R (R Z6072 u40 40) u70 70) u104 104),Z2571,Z2571⟩⟩,⟨⟨Z506,Z3417,(R (R Z7774 u40 40) u104 104),Z506⟩,⟨Z1183,(R Z4456 u120 120),Z1183,Z1183⟩,⟨(R u37 Z1973 37),Z5375,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2696 u120 120),Z6676,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u30 Z679 30),Z3665,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1380 91),Z4648,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2241,Z5542,Z2241,Z2241⟩,⟨Z2868,(R (R (R Z7012 u40 40) u70 70) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z806,Z3881,Z806,Z806⟩,⟨(R u30 Z1519 30),Z5039,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2403,(R Z5748 u120 120),Z2403,Z2403⟩,⟨(R Z3099 u108 108),(R (R Z7250 u98 98) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3290,(R (R Z7545 u40 40) u104 104),(R Z347 u72 72)⟩,⟨Z1033,Z4290,Z1033,Z1033⟩,⟨Z1832,(R Z5174 u120 120),Z1832,Z1832⟩,⟨Z2621,(R Z6268 u108 108),Z2621,Z2621⟩⟩,⟨⟨(R u91 Z555 91),Z3473,(R (R Z7806 u40 40) u104 104),(R u91 Z555 91)⟩,⟨Z1208,Z4508,Z1208,Z1208⟩,⟨(R u121 Z2109 121),(R Z5412 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2764,(R Z6905 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z710,Z3746,Z710,Z710⟩,⟨(R u27 Z1397 27),Z4682,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),Z5609,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2934 121),(R (R Z7045 u40 40) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4088,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1580 91),Z5078,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2430,Z5772,Z2430,Z2430⟩,⟨(R u121 Z3149 121),Z7282,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3172,Z7301,(R u1 Z15 1)⟩,⟨Z883,(R Z4108 u120 120),Z883,Z883⟩,⟨(R u91 Z1591 91),(R Z5084 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2435,Z5778,Z2435,Z2435⟩⟩,⟨⟨(R u8 (R u4 Z354 4) 8),Z3297,(R Z7646 u98 98),(R u8 (R u4 Z354 4) 8)⟩,⟨(R Z1040 u68 68),Z4304,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R Z5179 u120 120),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2632,Z6288,Z2632,Z2632⟩⟩,⟨⟨(R u4 Z574 4),Z3508,(R (R Z7811 u40 40) u104 104),(R u4 Z574 4)⟩,⟨(R u8 Z1213 8),Z4524,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2130,Z5424,Z2130,Z2130⟩,⟨Z2774,(R Z6913 u70 70),Z2774,Z2774⟩⟩,⟨⟨Z724,Z3756,Z724,Z724⟩,⟨(R u27 Z1403 27),Z4692,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),(R Z5634 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2941 121),(R (R Z7060 u40 40) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3210 u94 94),(R (R Z7375 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z918,Z4150,Z918,Z918⟩,⟨Z1651,Z5103,Z1651,Z1651⟩,⟨Z2471,Z5838,Z2471,Z2471⟩⟩,⟨⟨(R u65 Z434 65),Z3325,(R Z7668 u108 108),(R u65 Z434 65)⟩,⟨(R u30 (R u21 Z1103 21) 30),(R Z4356 u120 120),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u101 Z1891 101),Z5214,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2656,(R (R (R Z6538 u40 40) u98 98) u104 104),Z2656,Z2656⟩⟩,⟨⟨Z621,Z3570,Z621,Z621⟩,⟨(R (R Z1252 u72 72) u120 120),Z4566,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2181,Z5464,Z2181,Z2181⟩,⟨Z2804,(R (R (R Z6938 u40 40) u70 70) u104 104),Z2804,Z2804⟩⟩,⟨⟨Z761,Z3816,Z761,Z761⟩,⟨(R u30 (R u21 Z1455 21) 30),Z4908,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2355,Z5673,Z2355,Z2355⟩,⟨(R u121 Z2974 121),(R (R Z7137 u40 40) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u98 98),Z3257,(R (R Z7453 u40 40) u104 104),(R (R (R Z87 u68 68) u70 70) u98 98)⟩,⟨Z936,Z4186,Z936,Z936⟩,⟨Z1734,Z5131,Z1734,Z1734⟩,⟨Z2553,(R Z5869 u120 120),Z2553,Z2553⟩⟩,⟨⟨Z484,Z3380,(R Z7756 u98 98),Z484⟩,⟨(R (R Z1147 u70 70) u94 94),Z4416,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u37 Z1912 37),Z5328,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2676,(R (R Z6620 u40 40) u104 104),Z2676,Z2676⟩⟩,⟨⟨Z668,Z3637,Z668,Z668⟩,⟨Z1353,Z4610,Z1353,Z1353⟩,⟨Z2229,Z5496,Z2229,Z2229⟩,⟨(R Z2853 u120 120),(R Z6979 u70 70),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u8 Z786 8),Z3858,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1508 30),Z5015,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2378,Z5711,Z2378,Z2378⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7196,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3274,(R (R (R Z7523 u40 40) u98 98) u104 104),(R u4 Z165 4)⟩,⟨(R u4 Z1001 4),Z4260,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1813,Z5156,Z1813,Z1813⟩,⟨Z2585,(R Z6092 u70 70),Z2585,Z2585⟩⟩,⟨⟨Z511,Z3437,Z7787,Z511⟩,⟨(R Z1196 u85 85),Z4474,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),Z5381,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6884 u70 70),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z684,Z3713,Z684,Z684⟩,⟨(R u91 Z1385 91),(R Z4660 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2249,Z5574,Z2249,Z2249⟩,⟨Z2881,(R (R Z7017 u70 70) u108 108),Z2881,Z2881⟩⟩,⟨⟨Z815,Z3891,Z815,Z815⟩,⟨(R u30 Z1525 30),(R Z5053 u120 120),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2411,Z5754,Z2411,Z2411⟩,⟨Z3105,(R Z7255 u98 98),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3186,(R Z7333 u98 98),(R u65 Z19 65)⟩,⟨Z897,Z4122,Z897,Z897⟩,⟨(R u91 Z1598 91),Z5088,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2441,(R Z5784 u120 120),Z2441,Z2441⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3306,(R Z7651 u98 98),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4318,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R Z5183 u120 120),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2644,(R (R Z6320 u40 40) u104 104),Z2644,Z2644⟩⟩,⟨⟨(R u4 Z583 4),Z3515,(R (R Z7815 u40 40) u104 104),(R u4 Z583 4)⟩,⟨(R u8 Z1218 8),Z4536,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2137,Z5436,Z2137,Z2137⟩,⟨Z2778,(R Z6920 u70 70),Z2778,Z2778⟩⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,⟨(R u91 Z1423 91),Z4708,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2335,(R Z5649 u120 120),Z2335,Z2335⟩,⟨Z2946,(R Z7085 u98 98),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z35,Z3232,Z7385,Z35⟩,⟨Z924,Z4160,Z924,Z924⟩,⟨(R Z1655 u94 94),Z5112,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2485 u104 104),Z5845,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3339,(R (R Z7734 u98 98) u108 108),(R u65 Z450 65)⟩,⟨Z1108,Z4368,Z1108,Z1108⟩,⟨(R u101 Z1895 101),Z5268,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2660,(R Z6548 u98 98),Z2660,Z2660⟩⟩,⟨⟨(R Z639 u5 5),Z3598,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4574 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2211,(R Z5469 u120 120),Z2211,Z2211⟩,⟨Z2812,(R Z6944 u70 70),Z2812,Z2812⟩⟩,⟨⟨Z768,Z3822,Z768,Z768⟩,⟨Z1489,Z4914,Z1489,Z1489⟩,⟨Z2365,Z5691,Z2365,Z2365⟩,⟨(R u121 Z2978 121),(R (R Z7148 u40 40) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3262,(R (R Z7464 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R u91 Z964 91),Z4204,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,Z5136,Z1765,Z1765⟩,⟨Z2560,(R Z6038 u70 70),Z2560,Z2560⟩⟩,⟨⟨Z492,Z3388,(R Z7765 u98 98),Z492⟩,⟨(R u21 Z1161 21),Z4432,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1939 101),Z5356,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2683,(R (R Z6628 u40 40) u104 104),Z2683,Z2683⟩⟩,⟨⟨Z672,Z3644,Z672,Z672⟩,⟨(R Z1358 u94 94),Z4624,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2233,(R Z5504 u120 120),Z2233,Z2233⟩,⟨(R Z2857 u120 120),(R (R Z6997 u70 70) u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u8 Z792 8),Z3862,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1512 30),Z5019,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2382,Z5716,Z2382,Z2382⟩,⟨Z3074,(R Z7208 u108 108),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3278,(R (R Z7531 u40 40) u104 104),(R u8 Z263 8)⟩,⟨Z1011,Z4274,Z1011,Z1011⟩,⟨Z1818,Z5162,Z1818,Z1818⟩,⟨(R Z2592 u98 98),Z6174,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u27 Z528 27),Z3445,(R (R (R Z7799 u40 40) u104 104) u108 108),(R u27 Z528 27)⟩,⟨(R Z1200 u85 85),Z4488,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2080 57),Z5401,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u101 Z2734 101),(R (R Z6894 u70 70) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u30 Z688 30),Z3726,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1390 91),Z4668,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z5591,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2915 57),(R Z7026 u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4064,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),Z5067,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2417,Z5761,Z2417,Z2417⟩,⟨(R u121 Z3132 121),(R (R Z7267 u40 40) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3196,(R Z7356 u98 98),(R u65 Z23 65)⟩,⟨Z906,Z4130,Z906,Z906⟩,⟨(R u30 Z1622 30),Z5092,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2448,Z5789,Z2448,Z2448⟩⟩,⟨⟨(R u8 Z367 8),Z3313,(R (R (R Z7660 u40 40) u104 104) u108 108),(R u8 Z367 8)⟩,⟨Z1095,Z4328,Z1095,Z1095⟩,⟨(R u37 Z1879 37),(R Z5187 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2648,(R Z6362 u98 98),Z2648,Z2648⟩⟩,⟨⟨(R Z612 u68 68),Z3522,(R Z7826 u108 108),(R Z612 u68 68)⟩,⟨Z1228,Z4544,Z1228,Z1228⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5450 u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2796,(R Z6926 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z752,Z3786,Z752,Z752⟩,⟨(R u91 Z1427 91),(R Z4716 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2342,Z5661,Z2342,Z2342⟩,⟨(R u57 Z2950 57),(R (R Z7110 u40 40) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3239,(R (R Z7403 u40 40) u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z928,Z4168,Z928,Z928⟩,⟨Z1659,Z5116,Z1659,Z1659⟩,⟨(R u121 Z2516 121),Z5850,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z471,Z3353,(R (R (R Z7742 u40 40) u98 98) u104 104),Z471⟩,⟨(R u30 Z1113 30),Z4388,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u101 Z1899 101),Z5296,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2664,(R (R Z6572 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨(R Z644 u5 5),Z3613,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4584,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2220 u108 108),Z5481,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2827,(R (R (R Z6951 u40 40) u70 70) u104 104),Z2827,Z2827⟩⟩,⟨⟨Z773,Z3828,Z773,Z773⟩,⟨(R (R Z1498 u85 85) u94 94),Z4981,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2370,(R Z5698 u120 120),Z2370,Z2370⟩,⟨(R u121 Z2982 121),(R Z7152 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3266,(R Z7471 u108 108),(R u65 Z129 65)⟩,⟨(R u91 Z973 91),Z4228,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1789,Z5146,Z1789,Z1789⟩,⟨Z2564,(R (R (R Z6069 u40 40) u70 70) u104 104),Z2564,Z2564⟩⟩,⟨⟨Z499,Z3412,(R (R Z7771 u40 40) u104 104),Z499⟩,⟨Z1180,Z4446,Z1180,Z1180⟩,⟨(R u37 Z1970 37),Z5361,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2693,(R Z6648 u108 108),Z2693,Z2693⟩⟩,⟨⟨Z676,Z3651,Z676,Z676⟩,⟨(R u27 Z1377 27),Z4638,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2238,Z5508,Z2238,Z2238⟩,⟨Z2863,(R (R (R (R Z7009 u40 40) u70 70) u104 104) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u8 Z797 8),Z3868,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u30 Z1516 30),Z5026,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2392,Z5737,Z2392,Z2392⟩,⟨Z3089,(R Z7231 u108 108),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3282,(R (R Z7542 u40 40) u104 104),(R Z326 u5 5)⟩,⟨Z1026,Z4284,Z1026,Z1026⟩,⟨Z1826,Z5171,Z1826,Z1826⟩,⟨Z2606,Z6234,Z2606,Z2606⟩⟩,⟨⟨(R u91 Z546 91),Z3460,(R (R Z7803 u40 40) u104 104),(R u91 Z546 91)⟩,⟨(R u8 Z1204 8),(R Z4500 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u121 Z2100 121),Z5405,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2753,(R Z6900 u70 70),Z2753,Z2753⟩⟩,⟨⟨Z698,Z3742,Z698,Z698⟩,⟨Z1394,Z4676,Z1394,Z1394⟩,⟨Z2299,(R Z5604 u120 120),Z2299,Z2299⟩,⟨(R u121 Z2931 121),(R Z7032 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4080,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1566 27),Z5072,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2424,Z5768,Z2424,Z2424⟩,⟨(R u121 Z3142 121),(R (R Z7271 u40 40) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3206 u94 94),(R (R Z7371 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z911,Z4140,Z911,Z911⟩,⟨Z1641,(R Z5098 u120 120),Z1641,Z1641⟩,⟨(R Z2460 u40 40),(R Z5812 u120 120),(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨(R u1 Z411 1),Z3317,(R (R Z7664 u40 40) u104 104),(R u1 Z411 1)⟩,⟨(R u21 Z1099 21),Z4344,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1885 37),Z5191,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2652,(R Z6456 u98 98),Z2652,Z2652⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3539,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R Z1248 u72 72),Z4554,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2168 u98 98),(R Z5460 u120 120),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R Z2800 u120 120),(R Z6932 u70 70),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z757,Z3799,Z757,Z757⟩,⟨Z1446,Z4724,Z1446,Z1446⟩,⟨Z2351,(R Z5668 u120 120),Z2351,Z2351⟩,⟨(R u57 Z2954 57),(R (R (R Z7129 u40 40) u98 98) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3246,(R (R (R Z7445 u40 40) u98 98) u104 104),(R u1 Z43 1)⟩,⟨Z932,Z4178,Z932,Z932⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5126,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2532 121),(R Z5857 u120 120),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z480,Z3373,(R (R (R Z7746 u40 40) u98 98) u104 104),Z480⟩,⟨(R (R (R Z1142 u70 70) u85 85) u94 94),Z4400,(R (R (R Z1142 u70 70) u85 85) u94 94),(R (R (R Z1142 u70 70) u85 85) u94 94)⟩,⟨(R u101 Z1904 101),Z5317,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2670,(R (R Z6610 u40 40) u104 104),Z2670,Z2670⟩⟩,⟨⟨Z650,Z3620,Z650,Z650⟩,⟨(R u30 Z1324 30),Z4598,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2225,Z5492,Z2225,Z2225⟩,⟨Z2847,(R Z6973 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z777,Z3833,Z777,Z777⟩,⟨(R u30 Z1504 30),Z5005,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2374,Z5705,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7180 u40 40) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3270,(R (R Z7504 u40 40) u104 104),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u91 Z982 91),(R Z4240 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1801,Z5152,Z1801,Z1801⟩,⟨Z2574,(R (R Z6076 u70 70) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z507,Z3418,(R (R Z7775 u40 40) u104 104),Z507⟩,⟨Z1184,Z4460,Z1184,Z1184⟩,⟨(R u37 Z1974 37),Z5376,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2698 u120 120),Z6692,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z680,Z3666,Z680,Z680⟩,⟨(R u91 Z1381 91),Z4650,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,(R Z5547 u120 120),Z2242,Z2242⟩,⟨Z2870,(R (R (R Z7013 u40 40) u70 70) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z807,Z3883,Z807,Z807⟩,⟨(R u30 Z1520 30),Z5040,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2404,(R Z5749 u120 120),Z2404,Z2404⟩,⟨Z3100,(R Z7251 u98 98),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3291,(R Z7550 u108 108),(R Z348 u72 72)⟩,⟨(R Z1036 u68 68),Z4292,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u4 Z1833 4),Z5175,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,Z6272,Z2623,Z2623⟩⟩,⟨⟨(R u91 Z557 91),Z3488,(R (R Z7807 u40 40) u104 104),(R u91 Z557 91)⟩,⟨(R u8 Z1209 8),Z4512,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2112,(R Z5413 u120 120),Z2112,Z2112⟩,⟨Z2766,(R (R Z6907 u70 70) u98 98),Z2766,Z2766⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z3750,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u27 Z1398 27),Z4684,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),Z5610,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2935 121),Z7047,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4092,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1584 91),Z5079,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2431,Z5773,Z2431,Z2431⟩,⟨(R u121 Z3150 121),Z7286,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39879 ok39879)
