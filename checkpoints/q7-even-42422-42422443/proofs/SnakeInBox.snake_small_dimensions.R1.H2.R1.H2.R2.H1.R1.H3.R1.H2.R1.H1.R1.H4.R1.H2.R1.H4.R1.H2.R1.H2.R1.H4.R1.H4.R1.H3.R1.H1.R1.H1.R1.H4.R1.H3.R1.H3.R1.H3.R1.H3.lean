import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s13222 : Store4 := (node (node (node (node (node (lf 155655) (lf 126457663258823) (lf 3178761) (lf 84667764604954)) (node (lf 51129505521677) (lf 1008923978503880856) (lf 3277149) (lf 1071977664975962180)) (node (lf 126455515512999) (lf 123709958095008) (lf 5369126924) (lf 126455515512999)) (node (lf 93696104730989123072213014) (lf 2056437) (lf 108860241657864) (lf 93696104730989123072213014))) (node (node (lf 147336437276682) (lf 1925327) (lf 3408153) (lf 999887084515360800)) (node (lf 34636831121423) (lf 16846151899) (lf 3309935) (lf 34636831121423)) (node (lf 26941055082509) (lf 16711999717) (lf 1071955129416925232) (lf 26941055082509)) (node (lf 16845873339) (lf 16443416757) (lf 4563697676) (lf 16845873339))) (node (node (lf 2080579607) (lf 13893165199) (lf 3473719) (lf 1071965570347876388)) (node (lf 122606218043535) (lf 9298167940976811344028) (lf 1135001673762045996) (lf 122606218043535)) (node (lf 97318524477583) (lf 2056427) (lf 5368807432) (lf 97318524477583)) (node (lf 4362592287) (lf 2072701) (lf 120952453726220) (lf 4362592287))) (node (node (lf 50029725442067) (lf 1810645) (lf 3162443) (lf 999895880608383024)) (node (lf 8264866511433774596240) (lf 9371954918371161129118) (lf 9372081002112122585152) (lf 8264866511433774596240)) (node (lf 797232803100295312) (lf 1076488969238724782) (lf 5369004040) (lf 797232803100295312)) (node (lf 869299194305118384) (lf 1148555360443547838) (lf 891790796914212878) (lf 869299194305118384)))) (node (node (node (lf 9518817198302440800262) (lf 44535120453701) (lf 3178765) (lf 1071941381092147226)) (node (lf 121506840682651) (lf 6376104027) (lf 3277151) (lf 999907975236288582)) (node (lf 26940786647049) (lf 1876069) (lf 16576937996) (lf 26940786647049)) (node (lf 1466535) (lf 2056403) (lf 8590589960) (lf 1466535))) (node (node (lf 9961593097067773902854) (lf 5436465223) (lf 3211553) (lf 990879887542419488)) (node (lf 52228882882575) (lf 1810525) (lf 3391859) (lf 52228882882575)) (node (lf 33538124849165) (lf 136354878750888) (lf 135802974240838) (lf 33538124849165)) (node (lf 1548349) (lf 2089207) (lf 96761587040268) (lf 1548349))) (node (node (lf 1253401) (lf 1513262256791076936) (lf 3350935) (lf 130849266335780)) (node (lf 8191210140077751713934) (lf 69825498701915) (lf 9298167911833444024360) (lf 8191210140077751713934)) (node (lf 131403519221903) (lf 7181475885) (lf 78069889089544) (lf 131403519221903)) (node (lf 12819325087) (lf 8389369917) (lf 120954869743628) (lf 12819325087))) (node (node (lf 102265185861787) (lf 12618104422856248672278) (lf 3211601) (lf 103359462277180)) (node (lf 2617548835) (lf 53332690051105) (lf 9298276029010826690656) (lf 2617548835)) (node (lf 483379) (lf 1056879) (lf 891809487940616200) (lf 483379)) (node (lf 55531042054213) (lf 8658083937) (lf 1071934784022380558) (lf 55531042054213)))) (node (node (node (lf 4764852231) (lf 1646791) (lf 3293453) (lf 87969520451616)) (node (lf 12684894365) (lf 6376087579) (lf 3359079) (lf 999920069864292432)) (node (lf 12416589993) (lf 16376439010) (lf 87968916832288) (lf 12416589993)) (node (lf 4362543129) (lf 7852564565) (lf 999877188910170124) (lf 4362543129))) (node (node (lf 927837191354318991) (lf 6375989319) (lf 3309861) (lf 96762392346660)) (node (lf 122606352326811) (lf 68725718605853) (lf 3252619) (lf 122606352326811)) (node (lf 12685025453) (lf 1925227) (lf 130853897093200) (lf 12685025453)) (node (lf 95509714816837451367415836) (lf 2039993) (lf 103358656905228) (lf 95509714816837451367415836))) (node (node (lf 1261038684137005078) (lf 6107619411) (lf 3195205) (lf 122054381387812)) (node (lf 35736342749209) (lf 69825364451359) (lf 9298167915131978907694) (lf 35736342749209)) (node (lf 8781505959783715618958) (lf 7449960551) (lf 84664811470856) (lf 8781505959783715618958)) (node (lf 1581121) (lf 139105000128700) (lf 6493974567954688507918) (lf 1581121))) (node (node (lf 119859250970779) (lf 14967038103) (lf 3490133) (lf 1071960072789819452)) (node (lf 10773348923201055662114) (lf 70925010313297) (lf 98418102239240) (lf 10773348923201055662114)) (node (lf 1532083) (lf 1056849) (lf 1071960072789655560) (lf 1532083)) (node (lf 1630279) (lf 8658067521) (lf 7305631313796454940698) (lf 1630279)))) (node (node (node (lf 1188989886728839174) (lf 1695949) (lf 3244303) (lf 87969520713760)) (node (lf 1302559) (lf 14832853203) (lf 3539303) (lf 122054381387856)) (node (lf 128655344124076) (lf 15504007367) (lf 16576544804) (lf 128655344124076)) (node (lf 12953526425) (lf 16980549861) (lf 84667764260876) (lf 12953526425))) (node (node (lf 11812348046) (lf 6375989263) (lf 3522863) (lf 103362683437092)) (node (lf 87421577519247) (lf 139103322218701) (lf 3416479) (lf 87421577519247)) (node (lf 61026049777679) (lf 8255299691) (lf 130850474541107) (lf 61026049777679)) (node (lf 9298023808194401632412) (lf 16980598971) (lf 122052099473420) (lf 9298023808194401632412))) (node (node (lf 1515673) (lf 64327672045637) (lf 3342661) (lf 96765613735984)) (node (lf 10625756950164884652056) (lf 140202699612375) (lf 9298185939426093072448) (lf 10625756950164884652056)) (node (lf 106114751783057) (lf 110621361574202983892762670) (lf 792721498568917000) (lf 106114751783057)) (node (lf 106115691421873) (lf 140204578824415) (lf 78070694838286) (lf 106115691421873))) (node (node (lf 33537051025421) (lf 15101255833) (lf 3473751) (lf 120952453726276)) (node (lf 3154452519) (lf 12987084341976450695200) (lf 12013142024) (lf 3154452519)) (node (lf 16443187381) (lf 1657395038999150640) (lf 8590491656) (lf 16443187381)) (node (lf 98531217821735768159698950) (lf 3162371) (lf 891797393312612378) (lf 98531217821735768159698950))))) (node (node (node (node (lf 286727) (lf 126458200129735) (lf 3211529) (lf 891797393983979546)) (node (lf 51131384602653) (lf 1117015867253227672) (lf 3342685) (lf 120954869743684)) (node (lf 1384489) (lf 6913040483) (lf 12013142028) (lf 1384489)) (node (lf 1564857) (lf 2007251) (lf 120952453726216) (lf 1564857))) (node (node (lf 147337511018506) (lf 1925339) (lf 3162395) (lf 1071944679627030560)) (node (lf 52229017165839) (lf 14967070875) (lf 3441009) (lf 52229017165839)) (node (lf 3288703013) (lf 16711999689) (lf 12013142084) (lf 3288703013)) (node (lf 138001394393243) (lf 974951) (lf 5369004044) (lf 138001394393243))) (node (node (lf 5838675991) (lf 16040845519) (lf 3522871) (lf 108860241657892)) (node (lf 122608365592719) (lf 9298167940976408625308) (lf 6346382606463792283672) (lf 122608365592719)) (node (lf 131403519221927) (lf 876645) (lf 130849265778696) (lf 131403519221927)) (node (lf 4228243487) (lf 8658067549) (lf 122052099571724) (lf 4228243487))) (node (node (lf 50029859659795) (lf 2007253) (lf 3195211) (lf 1071953475720052784)) (node (lf 8265006124671624773784) (lf 1843297) (lf 9298167929425630068808) (lf 8265006124671624773784)) (node (lf 864788446912544912) (lf 1144045712696787118) (lf 122052099211272) (lf 864788446912544912)) (node (lf 869299194305118368) (lf 1148553160883421374) (lf 8191246159524894654478) (lf 869299194305118368)))) (node (node (node (lf 1006706695) (lf 40136939708425) (lf 3195149) (lf 84670985928730)) (node (lf 12684861595) (lf 6241869851) (lf 3318163) (lf 1071965570347958342)) (node (lf 31338833158153) (lf 6778806341) (lf 806241099852414990) (lf 31338833158153)) (node (lf 1564823) (lf 2056371) (lf 130850474541064) (lf 1564823))) (node (node (lf 9961593105863866925062) (lf 6376005711) (lf 3277089) (lf 999887086797176864)) (node (lf 52231030431759) (lf 53332555817045) (lf 3424627) (lf 52231030431759)) (node (lf 4094009381) (lf 126459139653800) (lf 120958292295760) (lf 4094009381)) (node (lf 35738222026805) (lf 2023655) (lf 96762392346636) (lf 35738222026805))) (node (node (lf 18143619768329) (lf 5839167571) (lf 3408193) (lf 8590589988)) (node (lf 1318945) (lf 53332690034719) (lf 9298276000423524368428) (lf 1318945)) (node (lf 16040452239) (lf 827437) (lf 78070694395912) (lf 16040452239)) (node (lf 17114325179) (lf 139105067049149) (lf 122054381387788) (lf 17114325179))) (node (node (lf 119857371906203) (lf 14967038163) (lf 3244369) (lf 990895278289092668)) (node (lf 6644080675) (lf 70925010329681) (lf 9372063005305799114848) (lf 6644080675)) (node (lf 417827) (lf 909393) (lf 96762392346632) (lf 417827)) (node (lf 1459212463588810818) (lf 8658083905) (lf 78073916162062) (lf 1459212463588810818)))) (node (node (node (lf 40134926082057) (lf 876623) (lf 3326221) (lf 792721499911225376)) (node (lf 14832378013) (lf 6107586587) (lf 3408231) (lf 1071977664975962192)) (node (lf 12550791341) (lf 1892455) (lf 5369126948) (lf 12550791341)) (node (lf 3825541145) (lf 7852433461) (lf 1071934784021839884) (lf 3825541145))) (node (node (lf 113261375897743) (lf 7449731143) (lf 3375401) (lf 96765613572132)) (node (lf 88521357582479) (lf 12839366271999406669852) (lf 3449251) (lf 88521357582479)) (node (lf 12617908397) (lf 909419) (lf 130849870561360) (lf 12617908397)) (node (lf 106115557187741) (lf 17114833147) (lf 103359462211596) (lf 106115557187741))) (node (node (lf 1261038684137005064) (lf 119861130461395) (lf 3227973) (lf 130850474541092)) (node (lf 53328528793625) (lf 105784551419033653416149022) (lf 9150593972437638709312) (lf 53328528793625)) (node (lf 1450033) (lf 7449960495) (lf 84667764260872) (lf 1450033)) (node (lf 70922862567457) (lf 139104999932092) (lf 78070694576142) (lf 70922862567457))) (node (node (lf 1286173) (lf 14430036119) (lf 3359063) (lf 103362683600956)) (node (lf 10773348927599370608674) (lf 53332555735073) (lf 16576446472) (lf 10773348927599370608674)) (node (lf 1482805) (lf 1056817) (lf 103362683437064) (lf 1482805)) (node (lf 56630687899719) (lf 8658034785) (lf 720660608143589402) (lf 56630687899719)))) (node (node (node (lf 106507) (lf 1794253) (lf 3260687) (lf 891800692518862880)) (node (lf 18144022454287) (lf 16846135515) (lf 3244397) (lf 130850474541136)) (node (lf 15704998060) (lf 16040911047) (lf 8590352420) (lf 15704998060)) (node (lf 9150449853405299277976) (lf 16980549845) (lf 84670985486348) (lf 9150449853405299277976))) (node (node (lf 11812470929) (lf 7449731087) (lf 3391797) (lf 5369266212)) (node (lf 122606218076311) (lf 123709890863261) (lf 3383707) (lf 122606218076311)) (node (lf 11142328850567662002214) (lf 16040943843) (lf 130853897240686) (lf 11142328850567662002214)) (node (lf 9298023808193998979228) (lf 17114816747) (lf 8590491660) (lf 9298023808193998979228))) (node (node (lf 12416458905) (lf 1531287651155091538) (lf 3162439) (lf 891809488611885104)) (node (lf 10625756967207516225564) (lf 140202699579551) (lf 9371972915721065496640) (lf 10625756967207516225564)) (node (lf 106114751766697) (lf 140203773485287) (lf 87966299193352) (lf 106114751766697)) (node (lf 106115557171377) (lf 140204578824383) (lf 990869989521653774) (lf 106115557171377))) (node (node (lf 51129237069837) (lf 16711868569) (lf 3539287) (lf 122052099571780)) (node (lf 6912548903) (lf 15101321437) (lf 7986610184) (lf 6912548903)) (node (lf 16443220149) (lf 811091) (lf 108857020432392) (lf 16443220149)) (node (lf 127008023060679) (lf 3195139) (lf 84667764342810) (lf 127008023060679))))) (node (node (node (node (lf 286739) (lf 126458200178887) (lf 3227913) (lf 990876586591518746)) (node (lf 51131384569869) (lf 1117015867118911640) (lf 3162463) (lf 130850474541124)) (node (lf 22542605918217) (lf 7181492323) (lf 7986610188) (lf 22542605918217)) (node (lf 1515671) (lf 2007219) (lf 122052099571720) (lf 1515671))) (node (node (lf 1206988891270258698) (lf 128657491869900) (lf 3277083) (lf 87969520812064)) (node (lf 34636696870927) (lf 14698569883) (lf 3482023) (lf 34636696870927)) (node (lf 33538393350157) (lf 16711999657) (lf 16576544836) (lf 33538393350157)) (node (lf 12819325083) (lf 974935) (lf 122052099211276) (lf 12819325083))) (node (node (lf 5838725143) (lf 14966972559) (lf 3277117) (lf 120952453726244)) (node (lf 8191075032088930599054) (lf 1826911) (lf 9298023787849274884120) (lf 8191075032088930599054)) (node (lf 105015240155279) (lf 1024107) (lf 8590032904) (lf 105015240155279)) (node (lf 12953575583) (lf 8658067517) (lf 130849266335756) (lf 12953575583))) (node (node (lf 85232590831888008332066826) (lf 1761367) (lf 3342667) (lf 96765613834288)) (node (lf 8265006124671624773776) (lf 53332690051153) (lf 9298167937122211463254) (lf 8265006124671624773776)) (node (lf 864788446912512144) (lf 1144045712428351662) (lf 130849265975304) (lf 864788446912512144)) (node (lf 565315) (lf 8658083965) (lf 990869989521752078) (lf 565315)))) (node (node (node (lf 4764803079) (lf 44535120453641) (lf 3244301) (lf 87966299226144)) (node (lf 14832345243) (lf 6376087635) (lf 3490145) (lf 108860241739846)) (node (lf 10920724719606218145828) (lf 7852564549) (lf 720660606197432346) (lf 10920724719606218145828)) (node (lf 9076653869361316282518) (lf 1859795) (lf 78067741605900) (lf 9076653869361316282518))) (node (node (lf 113260302041231) (lf 7449747535) (lf 3457315) (lf 846773490995822628)) (node (lf 86441664369572614550798358) (lf 53332555816989) (lf 3473779) (lf 86441664369572614550798358)) (node (lf 3020201997) (lf 136354878521512) (lf 122057803939920) (lf 3020201997)) (node (lf 95507501207548606221221916) (lf 2023639) (lf 1071953475719790604) (lf 95507501207548606221221916))) (node (node (lf 31338296188937) (lf 6107603027) (lf 3547567) (lf 120954869743652)) (node (lf 18144022470681) (lf 53332690001951) (lf 9372062976718496792620) (lf 18144022470681)) (node (lf 131403384938639) (lf 1639378441198141484) (lf 78073915621384) (lf 131403384938639)) (node (lf 17114325167) (lf 139104664395965) (lf 130850474541068) (lf 17114325167))) (node (node (lf 981886983952629915) (lf 14430134471) (lf 3342673) (lf 103362683502652)) (node (lf 10699552943005363372067) (lf 53332689952801) (lf 9372081019704308629600) (lf 10699552943005363372067)) (node (lf 417811) (lf 909361) (lf 96765613572104) (lf 417811)) (node (lf 1459221259681833026) (lf 8658067577) (lf 720660605190799386) (lf 1459221259681833026)))) (node (node (node (lf 1188972293469052934) (lf 876635) (lf 3162383) (lf 792721500716531744)) (node (lf 121508719763613) (lf 8255135771) (lf 3424615) (lf 120954869743696)) (node (lf 12483674284) (lf 13208400242012121219110) (lf 12013142052) (lf 12483674284)) (node (lf 12953526453) (lf 16980582645) (lf 78073915621388) (lf 12953526453))) (node (node (lf 97317584773263) (lf 5302181903) (lf 3506473) (lf 891816085010481188)) (node (lf 105014166282383) (lf 12839492374438441861148) (lf 3187075) (lf 105014166282383)) (node (lf 1433647) (lf 876643) (lf 135805658841168) (lf 1433647)) (node (lf 139100906021045) (lf 16980599019) (lf 103362683437068) (lf 139100906021045))) (node (node (lf 1253527) (lf 1744981) (lf 3260741) (lf 96762392510512)) (node (lf 53328528777241) (lf 105785658228184424664121374) (lf 9298167925027583557696) (lf 53328528777241)) (node (lf 26941189365801) (lf 7449927727) (lf 84670985486344) (lf 26941189365801)) (node (lf 70922862534689) (lf 139104597278908) (lf 78073915801614) (lf 70922862534689))) (node (node (lf 18143888236557) (lf 9076798001593970114710) (lf 3408215) (lf 108857020432452)) (node (lf 10773348927599370633253) (lf 70925010313249) (lf 108863664209928) (lf 10773348927599370633253)) (node (lf 11363716799950966136882) (lf 663601) (lf 5369266184) (lf 11363716799950966136882)) (node (lf 98530627489893313900199942) (lf 8658034753) (lf 8781370839695903424538) (lf 98530627489893313900199942)))) (node (node (node (lf 122891) (lf 1925325) (lf 3326223) (lf 891800695740088352)) (node (lf 52229017165851) (lf 14832853147) (lf 3309933) (lf 999920072146010204)) (node (lf 15704998062) (lf 16040911015) (lf 8590909476) (lf 15704998062)) (node (lf 1531963) (lf 16980549813) (lf 87966299193356) (lf 1531963))) (node (node (lf 116560313417880) (lf 14966972615) (lf 3359031) (lf 8590491684)) (node (lf 105014032031887) (lf 121510330736797) (lf 94567664214060) (lf 105014032031887)) (node (lf 11879702671) (lf 16846282987) (lf 2416017416) (lf 11879702671)) (node (lf 4362592315) (lf 17114816699) (lf 108857020432396) (lf 4362592315))) (node (node (lf 1269787) (lf 14832804051) (lf 3211591) (lf 891809491833110576)) (node (lf 88521357631633) (lf 9371954918371161194702) (lf 9298276011418640646208) (lf 88521357631633)) (node (lf 106114751766673) (lf 1144045712696983758) (lf 103358119837704) (lf 106114751766673)) (node (lf 106115557105825) (lf 140203773386943) (lf 999877188910612494) (lf 106115557105825))) (node (node (lf 51131384569883) (lf 16711852185) (lf 3178845) (lf 130849266335812)) (node (lf 6912598055) (lf 15101321377) (lf 16576544776) (lf 6912598055)) (node (lf 1098981675520925874) (lf 111830139851395718072385586) (lf 999907975236206600) (lf 1098981675520925874)) (node (lf 1035945575865450695) (lf 3252619) (lf 84670985568282) (lf 1035945575865450695))))) (node (node (node (node (lf 548883) (lf 1646665) (lf 3326217) (lf 999883785980477466)) (node (lf 10805813403) (lf 1794139) (lf 3211615) (lf 990900775847329862)) (node (lf 26940786663433) (lf 15504023779) (lf 16576544780) (lf 26940786663433)) (node (lf 1564851) (lf 2023651) (lf 130849266335752) (lf 1564851))) (node (node (lf 1171471) (lf 1802445) (lf 3440927) (lf 8191345248612301635616)) (node (lf 52228882915343) (lf 16846119067) (lf 3359091) (lf 52228882915343)) (node (lf 3288702989) (lf 136354878750920) (lf 108863664291910) (lf 3288702989)) (node (lf 9224227824150620029082) (lf 2040055) (lf 8590229516) (lf 9224227824150620029082))) (node (node (lf 14429708439) (lf 16040714383) (lf 3309885) (lf 122052099571748)) (node (lf 8191210140627843104910) (lf 53332690034775) (lf 8264916051025648255006) (lf 8191210140627843104910)) (node (lf 131404458762415) (lf 876589) (lf 78067741605896) (lf 131404458762415)) (node (lf 17114341567) (lf 70926889361469) (lf 8590589964) (lf 17114341567))) (node (node (lf 85232590957989897477251082) (lf 52232641372183) (lf 3178833) (lf 1071953476928258096)) (node (lf 8265006124671490523280) (lf 70925010329693) (lf 9298194964217533874272) (lf 8265006124671490523280)) (node (lf 434227) (lf 9372022478413690945710) (lf 8590229512) (lf 434227)) (node (lf 581699) (lf 8658083961) (lf 999877188910710798) (lf 581699)))) (node (node (node (lf 1543626759) (lf 44535120437257) (lf 3260685) (lf 1071944679626670112)) (node (lf 121508719730843) (lf 8255168603) (lf 3514795) (lf 8781650087062056714310)) (node (lf 11879653543) (lf 6778560549) (lf 720660610760835098) (lf 11879653543)) (node (lf 4362543157) (lf 9224480056518695862450) (lf 78070694395916) (lf 4362543157))) (node (node (lf 113261375783055) (lf 5436465167) (lf 3227941) (lf 891809487940616228)) (node (lf 88521357615247) (lf 68725718605909) (lf 3506547) (lf 88521357615247)) (node (lf 4094009357) (lf 136354744303784) (lf 130849266335795) (lf 4094009357)) (node (lf 95509714830349899919622172) (lf 2040053) (lf 96765613572108) (lf 95509714830349899919622172))) (node (node (lf 1261025489527685128) (lf 5704933395) (lf 3178821) (lf 1071978764487606308)) (node (lf 53328528793629) (lf 52232909938719) (lf 9372080991117006307372) (lf 53328528793629)) (node (lf 131404458745999) (lf 1957999) (lf 720660604922314760) (lf 131404458745999)) (node (lf 17114325151) (lf 139105000128732) (lf 5903651735997144842254) (lf 17114325151))) (node (node (lf 119859250954395) (lf 14967038151) (lf 3391829) (lf 891816085681651772)) (node (lf 55528088969251) (lf 70925010329633) (lf 9372081032898448162936) (lf 55528088969251)) (node (lf 1482931) (lf 8657952849) (lf 103359462211592) (lf 1482931)) (node (lf 1459221260487139394) (lf 8658067553) (lf 6493974574551758274586) (lf 1459221260487139394)))) (node (node (node (lf 1188989885655097350) (lf 12175328519692063621130) (lf 3211535) (lf 87966299488288)) (node (lf 14832607389) (lf 14967087323) (lf 3457383) (lf 1071978764487606352)) (node (lf 15704899756) (lf 16040911075) (lf 7986610212) (lf 15704899756)) (node (lf 16711622837) (lf 16712114357) (lf 720660604922314764) (lf 16711622837))) (node (node (lf 10738606222) (lf 7449862223) (lf 3440943) (lf 103359462211620)) (node (lf 122606352326799) (lf 12839492372788973043740) (lf 3219847) (lf 122606352326799)) (node (lf 61026184060943) (lf 1007723) (lf 12013535312) (lf 61026184060943)) (node (lf 139101174472885) (lf 16980599003) (lf 5369266188) (lf 139101174472885))) (node (node (lf 1319065) (lf 51132995625029) (lf 3293509) (lf 1071953475719954480)) (node (lf 10625612834976808796184) (lf 140202833862815) (lf 9371954901322555981888) (lf 10625612834976808796184)) (node (lf 97318524526737) (lf 61030076833839) (lf 87963346403336) (lf 97318524526737)) (node (lf 96718788228421268288241712) (lf 70927023726687) (lf 792711605111881742) (lf 96718788228421268288241712))) (node (node (lf 51129505521691) (lf 16711950551) (lf 3424599) (lf 108860241657924)) (node (lf 2751782947) (lf 70925010214945) (lf 135802974158856) (lf 2751782947)) (node (lf 12685090997) (lf 8657707057) (lf 130849266237448) (lf 12685090997)) (node (lf 98531217785703672605851654) (lf 8657838145) (lf 720660611364814874) (lf 98531217785703672605851654)))) (node (node (node (lf 221195) (lf 1794255) (lf 3375385) (lf 990879885126402080)) (node (lf 18144022421519) (lf 14967070931) (lf 3285391) (lf 18144022421519)) (node (lf 1417261) (lf 15503777959) (lf 98418102501424) (lf 1417261)) (node (lf 12685107355) (lf 16443547829) (lf 87969520418828) (lf 12685107355))) (node (node (lf 1677910035) (lf 16040714439) (lf 3424567) (lf 108857020432420)) (node (lf 122606218076303) (lf 8265136760400524181660) (lf 711654512695427100) (lf 122606218076303)) (node (lf 16040468655) (lf 1958123) (lf 4563501064) (lf 16040468655)) (node (lf 4362592303) (lf 16846250171) (lf 108860241657868) (lf 4362592303))) (node (node (lf 50029859676187) (lf 1745107) (lf 3227975) (lf 990888681219424304)) (node (lf 123705863954577) (lf 8265145767599913156766) (lf 9372062987713613070400) (lf 123705863954577)) (node (lf 864788446912544936) (lf 1144045712696983726) (lf 108856349065224) (lf 864788446912544936)) (node (lf 106115288670369) (lf 1148555360443678942) (lf 78073916063758) (lf 106115288670369))) (node (node (lf 33537319477261) (lf 16711753881) (lf 3195229) (lf 8590590020)) (node (lf 15503532199) (lf 15101304993) (lf 98418102239244) (lf 15503532199)) (node (lf 466967) (lf 2023669) (lf 1071965570347876360) (lf 466967)) (node (lf 117661570236615) (lf 3383707) (lf 792718202181648410) (lf 117661570236615))))))
set_option maxRecDepth 524288 in
private def p13222 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1afe36c81ec8007000c00c434184160d0235bc6bf01e10586081816086831adc187829a85430a841a04743861e07ba3a0c011046a00a239fc27303fd04de11d81368e2b0844257470384220e920e4c1c900dd19be20e848286830d04112466981361a7a061c2370859030606080c303190ace17482b28c6f0234037456f8e06100a07ac049002603d2259c18d07620cba255c56f0cd212cc33784af095516ce04e806585220192259c4b30b6511c605e871485270a4c14a837d84b611c41be45b38c6e16ca23ac0fb08e611ba063c24b04d2096c0638474884b0a2c04d842500c91cf634786ba8e77016402a818c88f7110c23d47398472028c014473784d6094a39ac011046a026c03a873380521aac01046698cd216ca398c00b002d1b4e36980208cd3081c31bc669091618da397c33f0d750cae18d832a84070c7c10146e5848e1b92396c26100791bb612386ec8da71b4c0f6472b882e102c011472983ea04d4391c31306c107a612a81e901eb03d401e4487842e121a25bc2390e450536152838e816700d425b8149029a02d405986e30d42077c0b24727815e1b72392c1210d6e1c340114723814e00a2257c23f095d125e20b840b0049037601780dd0065060624b818085670a24159471b88260082385c40900411c0e205802089830e0426046ef882a00a2212c425083600a235dc2430d75124e1fb82b485370a6c0f6446388c6124a36ec08700d51b5618e83608d97108c1458065000e10b2357c33f0d4f08fc377469f801600a2338c127004512e611f81fe896f00d40a48247006112d6005802a8967082c3344485848200ca080c31d020100060538485000200a2258c211040112be18d8200895b090401644ab8ce20da433944a98016102420a802a894b08f414b86ae893b006c36a448f803e1272245c1e50e350f7612183dc890b007c36e446f87461a7a1d2c23d0d950c561d1831483d707940f541ef83ca07ba0f6c1e503d909a61d2826883f30e9435341f783ce07e2033c01f00cd07d60f381f680cb007c0324029803a00a20ebc1e703e906f60de81d68043006c010402580360092226c0870e1508b6116846e8893091c381422d845208b221cc44d08711106259844087f712cc1fd441d8892107210bc4b7042d002625b800888e3123c23840ed894a03b2231c4b90951111e245844688bf12c422f442d896a10b21fcc4b507f1118625a848486fb12bc1be444189560df221fc4ad06f9085e2318216885b118410b4181888206021fdc43f030103b621680ec80130fec00443f987f20022356c235003a1ab2366c3a90d990f7e1d483de87c70ea41f14275875a09d20a6c24702991ac601a849f84821ac2244c49f09110a6e228840285330a6c14c47218432087c15f44a18916128238fc24702920d82375c2470dd51c7607c84328e3704b418783fc8867006400b8193086504ee0c0843f096610dc09d447388e60432203c449080d1c6619f813f022d1c5e1e482b4829b053401747158172063214cc299071d11be237823104661a5a221c181089a110a389c3730d351c461b985c68e1f0dcc1ba868c8e1b100c205c4b70815069e0b881a68903120424f84548e1702bc1e9470985ea0ad224ac4b309291c1e19f811881cb0394070819903c112a6254837c8e0b052c3794477896611da381c14b0df11a3e19e833b071d11be116868b046e1a22116c22d04561a3a210c42108dd0f761ee82e08e030b9c15a40f582e603d237fc255056d1bf61518070888b127c22244138892104a215c49f08551bee0ce86f288ff12dc23f46f9867e0d8a37bc6c505691bd619f82248de70cfc08e46f1875a0ea416e46ef86360d82376c0350dd7052401746e7816e1b9a374c19f00d9109624f8424893b1274245841100411b9e0a580328dcb052c01746e3816602d40c6469f81f61a7a1dec48b0939072e1d481cb07790f861d483e0819306140c180c888cb119410b46e18046092436fc413089211b221dc023081a0064202c4b1080905d621d81748dbb0a4405380648db71b4c01146d9882e114625b84508daf108c20446d5804207ac369c41308921162368c45f09621062367c3a30d3d1abe13782de839b07341b04433821a0604357843282eb059c0ba44a787520ecc1ef40c7897211ba062c0c50316031a214c40b096e10a223cc479092f129424b442189721082225c41f00a10ffe1ff84a706f910ee22584b908750ef61de83e0887b0ffc21e8180897701440c086af083d12461d481cd07c20f8c1c58143031905f60b7817c88e7124425d843287ab10cc25d847281cf0bfc02b809301cd0f4e14e806a87030f541c083d2816302c403546cd838e0f82365c26f03fd126e24d84538962114a364c13f06c10ff6011840d07fa114c0f646c7881e1b1624f84808d87079418781ec8d830e641c746bf88ae10c624584308d7b0a7c1c74137826e00aa35dc2a3044910be21780228d730f241a640238036008a35bc1090d6b082c359c00d003100ae00e802a8d6304f4017445b896a116a357c4bb08791ab6008802a8d57102420ac4b50829108e25a84228d5312742458410885f03c420684b1085d1236247848c8d4f092c13440ff875603fc0c641a783960ef40d346a5848e00ca351c35501fa04ea350c111021e06320ebc18f0356075a34fc3030629) (ReplayFast.packedGroup 6 0x1c0c33087150cc608dc19984b10626104420484a101861eb4216865f0bfe0a1c17f80af01121214036813506b20b2416880b6820f0a2c14941018086000c38886310f42122a01dc043000600ec3cd40dd825a18c2001c36d0006010c38a8712816f044c263402f85fe098416040038e22000c021879d09161eaa001c03b048e0d3c3888127008619c4208840d0862114c06e8367029602dc293863f005e000a05bc7110ce210342028409024e006c0f2820b06821ad41fe86db0a26145c08380b7061a0034105845b042608543ae824b03e9038e02b82ff01260b04071876b007902de05b80330c8e02bc118869d0bf503763888671081a114c2088431024e010c27e84f90ac2122c017c74300ae0954103814b048e00bc06e8033050a07a41d8810302021b8a01dc03b0dc90b1e118869c851f11c424242518c921ebc2fd417f80ea05fc128426986720a3c216425180ea16ca021c3750dde1c54021820906ea0dc432e40438e220dd41b58371090e199c245801b03ca1ea43dc834b068e07b438a844f08b2114c317845b085a101c23585b50d6619b43ae877901f6064c02182c704a204341ea82688f530dc438a87a88f73008c1b8836b08ea1c5432e47b7845211d2327c6410e06193a3dac09305811ece04a82c08f6306540c647af86661eb611b869c8f570db432440b7848a02dc01947a7889e1b0a377c36b06e2199a373c09909591ade0bb819a89630904258449b848a1b9a181c6ef00790a7e0f6849b069908ce38a863e834306841c741f583ca116c216830303e9048e19982330859000e361830f0246042422c86b7080e000a12fc25f053d1c463d3871088e711a422881ed08d61014233845b001a1b5c336801908df11bc07d804d08e51ea6114865c890f0dc42b64367848e0ea41d5814b06cd0b4e00f8291090e0b4a3d3c37506e216ba3d2c08b00dd1e8e23881b089ef083c10484f6840b0904102479d8f3a082c1b685868f4315ac105865a8edf1dbc37947118e2216aa3cfc31d06591e761b6868a8f37198c1b486648f330ef41a642d3813a0a44169469d803e1a722d6c37506d616b231bc29d0c6d1e5e17a80db83a6036a3cac07f010a187a0ddc1dd037508161d583ad040918ae0ee857287170e2c1f042d785ae0b6c14142e585ca0bc431542b381020aca34ec2910859019e148809d00cd111617682f70d3906b6012844503591e4e14e83b4829b0a9c0a64773817e06c2018c245016e00c20bec39f02f90ca61d58328892b08e424a442580ee1092365c01f0d951d7e114875e8edb083c3b64169825e05a20ebc23503ad1cde097871c8c5b049c31640ed82d603b2161c235058502d612380b4853f0a7c39b476b836e1dca339c28905a514e61da819f0262088c08d435d827e04620e6c1cd06b914be29783710a71059e0b5816701e50f4e0f2849c836302341e9416982d2059c04283c9036119b6006876a8b6b08a410686d68ae716d42b9463984121b0a2dac5b50cda18e410786728c7319b424586388f2308ac1728248897309bc10884b88f1308ac3c4478f80161ce20b0c13502c11b2619f86c88f1b0cfc38f478b83ce0a24118842c81630a8c05846b78d6e07b23c4c2ed0491075e10581d686cb09bc140435f847200a2061c289018508861b2822106bd1e1e13882de8f030b340294773832a1bbe1ce817c8adf1bbc0104397801615bc00c41e3838a078a0cbc197072e05f2394c2350e511116222840e8dd30f341c7408f853a023c37443b581160ed2363c2390ee50d9e19f8366847b09bc11e409f896a03e40058029002e01040e18780801f003c04f802888db11b400b40df8d8e0092017c03301be00ba3c2c0a10d3d04660cf8118890308d424047298022105422d872900551c6e04182e905121c5a231c20f03d50c0e181833708c61b3a240c45b082a00440eb802904ca120236bc00d03e907e615a871b090505fe36b802080a701140fc404f80a605fc02742dd8002102211ec297047a0b723c1c20f001608bc204840d082a1014015802900321dac02081c301f21e060c984ba8e9f1d3c00b477f801a082c00b477d848207fa3bdc19903c51de610782488eef08d40eb407380e600f23bac22f04911dce053869e8ee3002c23680188edf069c1b1476d85361daa21cc43909311dae10780168ed308bc01540018846105411c80008c5b04bc096862c8ecf19ec05385d88db71b6c0f547658446087c3b1c3ab07520d723b0c00b00311c7603c802487fb07941fe41fb84ea07ec14246ef80161bbc204448181320b7a1ebc2890456085a161c01103e90b06160821b05850b561eb82d483af00440eb42b789020ada0aac00b096a00a400c8017038601040aa871c8ebf08243a6475d801a075a1dbc07b00410ed60cf806e829f0ed41db8224816b053c05a80308eb70824124475983ca083c1fe475787660f3a3aac241005d1d1e1d983e08e030a243804495803a029c1488747005111d6206840b08a61b0c23a81ec88ef04b4011437b892a11dc18a837b04d111d6006840308ba005c00c81f5032611d20e4c1c900d51d4e11182be8dbf1d4436f874c8ea30204010474f8e960922236c6ef080102c604380b086530e9c194441d883a11b23a6c2f304911d2e203846c8d531aa40114749882a1d023a3c41d08c91d1611a820b0d3e)) (q (ReplayFast.packedGroup 6 0xb8c2ab856505da158c12184b90902157a07bc48b005604bc08f85570aba0dac2b2833f02260d742af87350aa1025608e807382a6006c0f2848b012a08bc005807301ee1d6418d80230db60dc4370843b03261024209834301f2043420a8465086a00a4155848d0596034c17c40f7812a066c245802b045e03dc0be86df019a0dc43c486430c9a194439a8297076a17f20cdc36b06e2044c1ea40cd845e11a4233846b0816105420280210d3e0334398417d86e218420b3c48b080d04761b8854c812b122c19c4073845e08fc018c4a9004500ae0158035012a1d540188073016b02d4346820b0b1102d6104820f0b0100c601586ed00e60f5404a80b5005600d43aa8031045a04720b1c3a706220c9a0adc08500f2181208ec33300e600ac0f2811d061e1b0c1b5844f05621a643d68695089a182a08ec36b0c9502d6097811f00e600ac01a80950c56058a04ac13d005501ce015807306d2025408e820b0d6202d208ec58709f213f405940b58d1614a429380b2812b0da4039802b0d62083c104857f09ee13d40594073805600d41b4811d02ce056c0a48247016a0254198833b067a0f8411083ab01660e141888073061e0a7c1e283f107ca0dc425581dd09b501ce0ad802b06e201ca0adc3690916056a0b3c02b025a1bb40adc3710c910476030802a81e30c3c14f4095806a052401880b50ec60d8c1c580b280e7146428a80b280c300d402dc13d0061013e11c842c80570a6404a802b009e162410581130d19013e030802b012a0a6416481bb06ca1044206840f077a10c422384530d8a059c3a1811300b6040c08880f101d601cc38c815b026212ac1a483c5069a085419b804e80e70a6404a81bb0056082c09f833f0e3204c4255817d078a0d3410a811c80b700ac0dd809505320b240308365082210c420684530e86103c3628447077a081c03983a109560f141a68215066a0cdc09f805b03a2077c1a486fb035d016e0b3805b0692013e27d80cb00ae0c0c2c1838104b2095c15a83ff07ee107c02784c480e700ac0dd809505320b2403083650822103422987430226095420786c50812105422383bd041617841d084ab078a0d341098215066212d409a807303be04740bec4ab010a0c0c34340738416081c02d819b02fa01cc08ec4ab06061a1c08e82b5033a0d9a0cdc32f032e01cc181819a80e7015c039419b87021a1c24984d880b70ec402d832f03ea0e7c0cd43a183ba04fc098815e86cb06ec011434989560214181858280c30a6404a802b0ac2082c03042c9840e0c3c2b0820b095e18fa157c1310e310a66015820f04120254089825d86e2160204ac09502620a6401581bb04ba0aba14cc02b0376025409881a104bb081c107820b0956097434d86490bd21a2c1e2830f0d52002c011834d081210342078213042a105422986c500521d0c04c825500ae038c34980850e020ad434b82e306c90976107833304ba0c3c354834d06d20f242f586950016008c11d8409081a105422980290e86026412a80e2812b025414c82af8b0e0da42c44299812a06861b583710b1503d61b4868c812b00ac0dd820b041e006c0f280230822102420683bd08a60a64187874301ea12ac15780950d1503d612a80230822102420a83bd01ea1a6c2f483c5069a084c19884b5026a045a07ac02308220ef4199834d07820f141e4869505fe1ed204ac1bb00461034229802b040e083c20883bd05321d0c12a830f0862102400d81e5055e14c429a80950d26024429c805701ea182403d84c2812b025417f81a10e420c6410042af84aa0ccc1a683c106d210cc34a85eb055e08ec21642998c9209761b4864a8377047c38c812f069212ac1a4802b041e04bc16441b987120f3a0d0c09503ba0a640dd843303720e8412e81a085330f2c1e68299071e0ea612e826d04a50d26015812d069200ac09683a90ace0da42b243a9825a0794107800b0416192431f83330a7217ec24a87030c8d0d262e9820f0a8d0a56049802e849b002c236424b87520882015c48b068e00ac14a824b00bf122c02f823b046a1924030c1130c7d017e09784ab0916145c289801b03ca01842058451004207b40f5830d06160d2410b824d00bd0a562458155880e158207bc12f01db0dc42b940618806105c0aa405f8016145c2898217050e0ed42fd805f00c20a543b88009087e03dc076402b891600ac1a3c5d306730dc42ea402b8046103420283fd0612122c0a9834706e215842898517001600641ac802b02060cae19583390c7d10ce17f87b2880f0dc42b343d58916194a1a3c0cb068e008c24585670a3a146c3c1430380ae024c1308303005d0cae108832a86cf0fdc0d7424b825e0dc4315824a86b3008c24585130a2e00ac32443478916192a19cc23508e90c6e011870d0e6107a6011802b8476002c204840d082a1014014802b03d2005a183c48b0ba50ac600d8457089e11641de842d08260d34158802485a304fc0af414d829a01c2164c36b0ae10a6e0fa8399065d0a4e19286c88497002c08f823f026a057c081801906960a6a11fc22f096a0d2c35f41f5865e0cb4183831083d301040e181390865052e1188474822708fc18d86c882030164131828481bb0f0c38440b789161582021c1a70e0900ee04b82c080071c44021800301ba00ec080804300061c4400d81e50046) (q (ReplayFast.packedGroup 6 0x1b720abc72b0e7100a6117809b084a00a40038157082d0c1e117844f08a6105422d846b0e821ddc1668248827f04fc38341ef861e07ba17ac21d0ea5078636180f108aa085437b41c58cca16bc32c82f5091618ca0dbc741083a064a0cac12f0049024e049819481ef01d400080f6832b015c0b0829505fe039c07081b7032a07140f042b1801a0ac217cc2230e510bd6107856c83df04b40f742dd876e01ec16e42f387d613b2172c789083a1ce2084c1090d650b1e0f382c681c7098407142d585e60b92169c2a5075109de19f8276859710a401042b5826a1aba091c1e7024508b6104822c81db03b425542b1845208343a7427984161ca213bc13106b9093e1fa824e84db0f9c1f583e509b9093e1f884ee83df07bc0124201813e00620ffc29d011a0afa0fac4130ea102de15380b6837b09d4141402f81ce024c0b0876b005d06ae0018038831f079400d828b031d068e20b845d02cd063e2168409076d062604d8740830f061c0c484d307d613aa0c4c3e907ee137a0c3c3f507e60f9c26b412580f2049401240cd841a033408f807282f3083411486de82ef002c1af417586e20dac069853a82c3024c02b872c810f021c034415180921cb208ac5210a16041e0b88704819f06240c38171022a046c19f8150819b08bc1068037019a041c12480cf0041055e23f822f003a0bcc03b828b042e0d1415a40d382e2034a08ec7490811041e1178409081a105420281608203063c0d58175037902561b5809481eb083c00b409584b6025407a40b783461e9204ac0b70b6e07942818241040a0ccc38184b10422170c18f81ff046e099413981070b320ac4080805902220ec42e080950956076c35b409585d208dc38d847d08c20254339410785960b4a080c261048208440ff826d04e612c418c831f0b6e140c102808d036218dc3d180bd00b2168c01e830f02ee041c0bc85c709560c441c781d3078a0ee426c40c382ae121205bc70300360ccc05b82270202093c0108409081e030c36286070d220a2c06e82f482030404010802300fe047c08e84aa820302dc20786c50666006c2048201060212c418f8205048208440ff827305620ec4136831902020e3c1538225077e1e94255836903e9030e21182f904ee030c302427788460be43d642018a5a148c29581e5018507d634a871b0d3102de15481f50042008c03a812d016d07d6120821103fe08041b48261040a0ccc20482d504ee09e429b82f5063e02343d1803d022205e40fa42f983ca001c2d9860085ab084416a42f585ea1a6216ac36906660b5434c840905eb08dc33f860b03ca1a7216ac261011a0b04102863702e206c405e824103fe09cc100831f0d420a6c1d887a2812b026404a42cb85de171a164c69905d21a52158c471031a051401942ab8416005a146c209002d096e1b5825a817f02fc01941ef83de10320a5c13d029509a60ce807084b7096c134828c85330a2c03b80dc851b07c42a0801706d202d2134c20b002e0da42e3425b86d219fa08cc13d0262046208ec13d023909461b885cc83df114c0f7424f80ea0204302424d87961ba211fc2f3088908ce17a8690822f04c408b419384521d6a028c193001612d401480f900a108c61e38700845b008c206845303da102c234840908b6105436d81df0ee9014602081c3097500fe127803f04b6108402841c78ec6071a0efc16703bd035615183b4819f033c06a824c82c31d840b084b4844308ec14880a705a907a6051874082fb10540be41df85861ddc3a086ad01fa1b3c23c8780838f06340a38165038e0d8a0a3c143028d06ee045806a83370eac1d3832c82fb06c40b7c0990e81051e0a3818c82cf1ab41aa82c2829704c408e410d8d4212ca083c16f0f61034e09f86f2816f04bc25586450f2617ea039c023081611a42048415045e0c6c34f80d30ee9017e09f86f8802f005c039802b0ab6059c2b086c308b2104c012807f00ea020425585530f26160a00bc05f00e604f42458017016e05f432340b780e602dc0b380230916017c09e8017090a18fc204815300360794083814b021a0ccc06181b10c8905f61228032820f059c011848b00e6054c1a7814b0465005e24580730a3214540b38023081a101436d825500be054c0838649048e1b242248233063a003423a80170462012432382d707620302083c0b7091601cc0b380230a26145c20483fd06160c3436d805f03ca0ccc0be81070c8d05f600d8237018610b4134828d06f9059e039805f016e047c38c848b027a19240b382450066041e24585170a26006c0f280bf0e0617ec31f80750da6008424e830d06161024083812282cf04bc255811f09160794323810d023b0ed41118118821b17ec12880f780ea1c2a05bc0730056122c3064095827a1212039c16700e6122c1b5815300461edc04a83710c8502560398023081611a404a878902a60dac3db848b0e2a193a04ac36b091600ac38a860e80e704bc2458153033601cc1b580b70c82025431a40b7891608a400684730f6e1de4010834b01aa1db204ac11f09160cfc1ae85f900ea0d2c3694073823e122c015836b0e32183a02fc073016e01cc183805f0016008c20684050032040c1fe83090916054c289851706b207a419540738056006c0f280730916025411780f706d60ff401186e10812104c1a18465050e) (ReplayFast.packedGroup 6 0x241ce80ad03e200a4066810906d6032c0a9800d00c2164c1b881e8801307c4056802901960334059810900120e740a98167001b002410686c3089e105422d8741008a07e4031801e80130074006820d0452079c18381ed0012105422d816b020a1ab43a086d70eba064c05580a9074603f4167846908d6085c202835700321b3c08581808013083418381ed08c60e4400e800d03ce1004233866d0032064c3c8810b01de077c01f800882cf0dbc2e54109815a06ca082c41508b60b343a040b386d60e740f880ad005204141b88153013e173428480b2820b02b41d040cd85c602b61ce828d021205e40b3839d02a608a40f883c5041a03341078105023e04a40e1820904921e44178862b03461a14056810305a102b61cb86b300f602b420041a3841a006c11481e70346102c01082ad042e0d4c1a886ad0da21b5a104c01b073e0c120e1c1290cd61a0c1b782af0d0105e60b381c304520f141068179025a08b437041c382ce0e740f8820f025a070c106822900461024205845b08d21b5c189836b06e21a1436482470486176c3c885dc8387054c04f854909e60dac1584167825a059c0f8820f073a070c06683c48387008c204845b02ce07c4107839d0452070c37082f70af21b5c18982090f1a177a104c25b0d09070e10683c482cf082413241058022006c0f38023063610ec20481670216041420a845b02d61ab43a082c3038601041d1813a8413082423b426584ca0a82172c149049602ca158c0b30aed09961ce8035005d010e0218448846309c41404209881210543a0809901c507de042823081d70f2426040e986e21a12056c41508b60112052c19d027d007e008801f03ce18e4227841508b60fe43a086ad058603ac07480a503ed01163a086ad05861ddc0e180fd008a02b41bd842683f3007c11481e70c72113c20a845b085a1d0435682c3066a029407e81f78d4610e418a41df882e11740ef40c981c6032418140bf848a02fa050c2470de900a6107802904a202840d941b7882a116c3a086ad013204d416f82650e4607da0d9c3710b7502860d982ed05ee169c1ba81b703d202842c841e983f216520dbc5450006091c1d641b384120d3c0c9846908ce114422d86390366163400882e5036e1ddc2d2809904ca0a5c12182fb05bd06ce0c9846b080a119c22d846908a2000c29e8153056104261b8863c8053083c08483cb04a20f441bb802907aa083c0d982770b6207a42dc43d5867e089c35d4029802200a41b8859a86ef0f2c1e8820f03660dda1e8c3710b4d09461b58250821304241d0c3710b29042610783cb02120f42171c3710a89042608482e30a7a06cc29f42e3848e0e8417143d18b5a096c12843cd86d6150a084c00302110f2e1b885c885430dc42ef4225867e090c150822481430dac0088229041218e4172844f082a116c3a086ad001e0b0c3bb80a101fa1a8c1bd843683d307a4337871a878b0dc42bc43bf8292092a1dcc2430eca1bc2158c209001a0ac42da801908de07b21d4c45f03ad06ce3af846908a218e2084c1090b5101ae0d9806a86ef16a41bb85ba844b090c3b186bd044908b617b8682821314fc2d082e30e960422107c22d041d0be603d8072845b0ee41d483b9077e0f1411681270ab108b6001822d05f10ea614683a8878b0dd430943c185aa18a20d3c1a700bd07e610481f90c710efe1df839c87430e8423343bf877203d41d443b986e2167a1d6c639089e0e8622d83a0860b00340f3846702d6119c182845b074616d21d4c3710c31092e1d5824a874316d418986c8859b0b343ae439f841a059c2334305803a0034114820d03ce11a4233846b082a116c20286ad0e8216d43ae801901fa070c022810b07f6110c2138499062a0c1410b83d7051602b2060c0c100650e761ba810686cf021438b420f86e218720b6c24300bd05ae0b5816d07f107061b3865b041e15a20c8c1910382112a084c20d02110e5603a849703110e2e14e806e869702041a5437d86fa0824107857c86fb0df434443858022049c0ab437d841616121b3c20b041215aa195c0030655033606580cc849f0fac127436585f61292066c02701990256065809486bf020c3cb435d814e01ca0dac39d077206d41e84359872a1d5a1aac37106d219f21a5c0a30e65059e20a845b02cd0d260088156838301040e0843c868b04a4011433d8aa60dc42aa41fd875a0eac0fe41378ce21aac09b42f986ea1742171c229041a1d32110c2ef044107e6121844f05f208242278453090211ac171819280e717cc03981f90bdd01ce2f980730a9d045e3798117034d01ce2cb85ed025a11dc039820d0be2044c1b585f480e7102422d850d0a1e0dac2fa833f022617c42da807306261c7c2e741f986ee17da0bac3c903f1013e00e804e82e3082c36b411588ee033e3558176813f027c0678175013d033e29b8369019d034e03a809b097d033e0698530813f0cf41a7851f09e2033c08f8171068a1bcc08a8409026a002c04f4345804613fa19ec51f06d6148216dc26d049e1382067c51f06d6033c290410786e20712067c107019d027e20a8768808f0b6c0e7804707c20e2413a4073801608bc0118073013e10ea19cc5c906e21702197c6a1065d0cae195865706d61952195c37506da19f204fc40d080a102420a809e83eb07d4241430b8132)))) (q (q (ReplayFast.packedGroup 6 0x12e107823f075a0d2201fc22d03f20704047400d8626085c0f38341045d0026004800d036a06cc1aa87030095002601f8153013e003417e80b100ae06d40ef80f101da044c19c8227001202dc12a812b84861bd4364816d062e0b6411283af0505044e17e805702c2098414a80e3032e1dac16b8187068503c60ef81ab036a00fc0a9809f001a097c1218057012200f4066868f0e0608cc13c820b0f4d032610680a786e60852006c387036a00fc182800d055e03b406680c900120ce40ef812b0792029c12b825906de0d9c0a9834f022608cc10580f103c20cdc19a82e70882128c19340c9804e0322006c305007e033429c819b067214e407683c903be0c3c09587150466082c14f86c30662113c20a8729001a05da0cdc30500ae058417f82610362065c04c81df050a05dc10383a28313007c18d403f807e06d2063c2b1045a0c4c12881c5031219bc14c404b84660d040ef403f807e0d5416f8353044e12e4119872f03360d4201fc35505be0d4c01f82fb05520b1425c823306b6082c13587450e82113c025830d083207ac06383a885bf0d4c1aa82df0609066e105819a85bf1e3c20b84510e2a08cc10582de870f007c0d9419b8312105c22882de82df0a5c20a816f03350e0e1e182da86b7090c10583aa85c312e41e180b485bf1b0c0ef426b8486082c3bf83ab0801066e12182fb03360f743c386a08337090c14b82fb0902081c20a87410132066c121829705f60b840db82df07b20cec1ad826b071e0ebc196421b843a086c10c82fb036f004411a81b684d309a41c3401f86e6007a0dcc38303710eb60968154875712041118278874f0cfc13c40f786d60a3407b82c887471b6436143a181a60cf21c0c28f072a0bb2152c53901d9013e03f804e80ef01dc040835084d3026c13440cd87020d52020c041019902de09580b684a70a9412940ad810602b2060c24501810e7e1b6836903890e7603d8024872f0db4189439186da0832014c099036200a21c3c02905ed0e0601582f084d3028c134403f8132026c0d883508013002401f437b80121e521bcc0090ecd0dde004853286eb002427c4371801213f21b7c0090a010dae00485c486cf0024282435f8012188a1aec0090a610d5e004851086ab00242a04353801216721a8c0090b310d0e00485c68653002429a432780120de218dc0090ca90c5600486628627002432f430b80121a52183c0090d210c1600485c28607002434c42f780121882179c0090b090bc6004857485db002433a42eb801219e2171c0090cf50b6e004867e85ab002430b42d180121762167c0090a450b3600485248593002434b42c38012161a15bc0090d250ad6004869a8563002430a42ad80121892150c0090c3d0a3e0048600851b0024304426d801217ea134c0090c0d0996004860484c70024305425d8012180a128c0090bfd093e004868a84930024344423f801215ea11ec0090c7d08ce00485bc845f0024343422d8012196a115c0090a5108a6004868c842f00242c1421580121622107c0090ab50836004856a8413002431d41fd8012191a0fcc0090c6107c6004864a83d3002430641e7801219120efc0090b45070e0048648836b00242db41b3801216aa0d5c0090a0d069e00485e8834b00242f341a3801217820d0c0090a95064e004858e820f00242f540f58012175a067c09b0e6502be1bf838706220ca2004c375001202bc067825c815f0dd407a402d815e1c9c10f802c819f041c07a80cf0326044c1e64193802e081c25781a082f718dc14a81b502c1046e0cf811a81eb041c06780f50012064c089817a8327033c07a8250819f033c08340e987ca0f9c26540cf819e03a20c8c29d014103a61b580e883030bec11e40df825e037a0bdc3710b7d04761aa8684819f002408983710ced02de1e480a7861e1d0c0538457042a1e62053c2b70e85023e3618481089d02261c080b7079d018e19f876e807b05ec01e404f823a009200fc1c506ea19fc1ba80030bd6007c0c086250b121e3c20b840b0ce2171a00fc181009e0bfc00185eb0b1206ac2e38127019e0264053860b01120a74047801e809f0dd42e386950cfe06040938023009e0794001801b0812104c0318343016a0ff2031c2890f16018c232404f86ea060433f80030b8e19fc338840903221624144836d082a07942f58239096a013c09a83310d4e1a6a0c8c4150b0617941b68239096a0ad4349407d847201f206fc08501be0d9a0c0c1c506ea1a620bcc3ab074e0c9a077c0ef05e613520b5c23b0cd1030e06184ac815702ac03f82ca819f033c011416780361054216835309690426108810882b7081414740ef87e203ba01dc2610075018e031868904721782085c20f0c35036e06d810b02b608cc310410587de0412084c1fd0211036e06d82c90c49056e17782e70c3d042e17b82d505d6189a084c73f031904161f983f709b903f607e84e907ea135207ec3f107de0fb426940ef87ca0fbc26b403d84c600f201fc4ab02b600fc2e040e584da0b6c12783ed09bd036e11f83c0819b03440c840b3839e1d1a056c3c706be074c04c8269035d02ae051807f008902a613b80ec80fb002c1a5406d834e04fa031c22b045e178a022c2ef01b500fe03e85988053028c1ae401f80da06940724019876e1d44039400d843e0c2a004c0ad07a2) (ReplayFast.packedGroup 6 0x5c1078207074a08fc39a833d0a7206c40768099025e013a005c015001e08ec005804b0812105434f809903620a3c04d80e305a9002e00c800b040e084400b803e8017000400c83a500160aac01f400b801e002c00c8015047608b4015810b003a15bc06780990362097200ec10b00fe01d401d80ec80330db40074015802a0e7c0074015801e02dc00a80af001d005600a802b000202c4007801d051e0a2c1db840902461c0c1764015801e0ccc11d80150032102420a801f02d6063c16a401f86d2098a00ac027006e002c007823b00020354076837b079204bc0ca856f006210442068099026a04e422384050dfa05a40ce81af03a20594081801501a20d5c020400f80120b0c1bb852f015a003c1278029046a082c1af801f081600ac3388314801f0004004800f056e0bec130832906ba09bc0c08365039e0844101873b050100a606580010012003c15b82fb04c202b4161824f0e6a0a340ff821905560122007c0ad00120b0c297837700020b14014875101021024206841508b6101401c824f046a082c3a081d70efe1ad43c2800f02e20f4c029804d01f611ea01cc703000100a60568009058614bc1bb800106be02c414680510e06093a00fc00b0806105c1004001804e01f400f8039005e000401e80690d8e105c2058055014603b4013801f007201f401480c5012e034c33882b080ab009c00f803900d2000401e86c7082e102c03e802903f200bc09280c503d203b404b80d2803f01a4000803d003e022c363841b0912002c0f8822103d200ac02a408b80d2000401e808b0d8d028e094871c807b01f40348029000209b401e81148117022c20b407d80d200a4000800b003e028c132807d00e60a3c09b802b04a1028e00080690d8e0b7420b81e70117102c23b4069803e0da4181403d8132038c13440298002007c11d802901da022c1da819f044601a408d8099023e1cac34f4029805200f4183801f03fa02140108411077a0b8c18780ba807b00a4000801f04760a740d880990d3e07f420b83b508160d1407640298002007c11d803d02f600a40bb841708161e4c076856f068a01fc0f4403d803e02ac01e82eb00560e5a01ec0ab0002007c11d82a10f1e028c20b840b007a03b401181e7024214e418940ab815603b4000801f047602140108409081e1b140fb828905b607940b340ab8a720e7c00f400185e6031c107800101da02ac10a400185e6031c1078027006e030c1068539067a03141d080750002025c2048751042d031e06180cd0419030e0a98391003f002400f82b70186002401382c9023a08e4063835f005203dc2b7879300fe03b2063c02f005600e200fc0c30012002c164811d04720d2c1af802b003e0c52028c3b7081a10142048415046a1dfc39a80510d69030e00482c281770ccc09786b8816f0da418540af86d20852056c0090239029e1a9809506d5029604a82c28127052c076409186d6096c119408f86be096c08540878132030a031c2c904b6092202cc6e705d9015e09880a480ab12dc20b840b009711dc10440098e2a0022024c29705f6012424084090ce200fa024c20b0382083c3388735081205f419e403d80fe15ba01dc53904b9004604082f8801b015402c873b028e1b52004c009004e004401d8057007200f412180b105fa024c00682f106360bb4175828f0016049c11a807b0e6600c404c813501c20244031400d8012004401d8027007200f4049804901da18b4006813301d50126004802700720bf402b809101c2026401f8671081210543a0870e807f070401f403d802206240048011007900fe24581f880770044004803b007e0b5418d82ed024e0e04397822704361024338403f80760044004803f044e1cbc12180c70ce21c3c20483a7014d00fe01d801100120a5c17d804904c20bec14b8243012e0afc01f86710812086c3874049848618b40118409067e06dc387822c8077004400481890076122c0fc81e9047a0e140fe403d8076122c00f81f88077007c0e040118012054c04f801100ae00ac10482ed08ee102420784150d8a1d0404c80e3044e0bac01d80b105fa0e0c147828b00f61bfc095403b8132009c1bc828f010e1b740e5821f00bd00460a9809f001200ec16a82cd04120bb4096847700220e042088409081e111c20a842b0e721d04171809902de0a8c17581bb05b602b4076403b8012005c103804b007603b4097802308121034202803d011e040c1218153013e0bec13083b902de08fc005801500920a4c142403d8012009c00b8207009600ec01b8153013e02bc01e808f844e1cbc078403d84be0a5c17d8261007a015402c814702ca1dec0f183dc807b090c142828107620ebc138868f028e1b540e3403b8012005c103804b02a6027c01e8111021e00ec11380f10546022c0dd86bb039202ec19d86a101fe0dfc0b1403b84be090c14b82fb04c2025c01d86f105ea093418b8361039a023a01ec009002e081c025825f02a6027c05780b7044e03c4151808b0e7a072401e83af0f3e1cea078c0f1047e08f4085822f04ba002c096830f01020b8404d8733091e084c1a640f18416083c1d68395067900f612f808b007a1cf205bc0af04be090c17d8261012e00ec17a829b049a0ec418b8361039a050c047c1470e7608c2025c009002e0df4025800b041608f4085812d02ad)) (q (ReplayFast.packedGroup 6 0x103c21584110862054c096830f03de03cc21783930026017406b82ef0201008e04a8000803f1c0c006801100360164047401b800200ec0a9809f0292006c19f871f063a030200dc00d0022006c1038016803700040888149003e057c08f800d0022008c20786c5081a114c1d88183030a1c0c0a9809f0076002c004832d065e0c5c18481ed016a082c12e810b053208bc17d80470035007e00081db048a00940ae800900d900660a482470012011402f400d80020024006801f012100360008031006a1c540534009800200b40148009001a093c008800100aa029a006c0290012023c12d8018801300a40218001004e1d540198153013e12c418f8241009a04241d8870300520f8c00482110efa0c6400682d3007200dc02480a703b606640ae804b03f6010407484cd07da133a025c12f01d90126072818700830ae4020404380020ab404a82b48067098400640298e2a0004006829d005200cc0218448808f0e641884043839602cc0384033800200a40a9809f0292091c019800d053a011c0218049043a0d8c38f81cb063a0c841918071017a00da024c00103220032023c0570021010e000800d053a02840008029008605241258247001a0a7410e836303961b340388063008e0664024838b057a0a0a024c29d057601ba021c00d00960392014c001029202fa00dc10501f90036000800d054600a400680010e06023c05380590021003600080510072003406d8153013e016c02480a70512037c07681d903b6010c027801b063e12c200dc001014e016c04780950035013e000804f031a11c410f806b00a500e601c80008087000406d8049014e016c14480df01da076c0a9809f02820564021803b08e10146000800d00a2112202bc22900aa0d0a028c1cb004a057409f40258dd60002006c00d060a016c38a8249003b0154008400d800200ec006830102a6027c00e8715096208443be8273063e01341f1818d07620a1412a818706860c2c01282ac809b00040a9809f030605140ad401d81b6007418582ad04520a2412d8050803b00ec00680db0602054c04f801d030e03f425381b90e8e0ecc02b818b073606f200ec0010076054c04f83af003a072c02683df07c2015c05e838d029901361ac81cb076200ec1c482a70776014c248827500c600040478153009a0254030406380020eec0a9809f048e1c7c18e804e809b000419180110e3e023c02c80a6803b0ebc18080db011203ba006c001027a000401d806500d209ec006827f0efa023c031804d003a096c00d80a680d3000406d830101fa061c05986a5094d019606d830b055a0c0c144806500a30ad41a1808100a101960008153013e096c1148485096202f418f873a803b0074000406180021df406d8301056e0d7c297837705920ad41e184d109aa1394271824f03aa06fc0f982670276139c07c832509910036000827d04f6094c01d8153013e091c1d7868f00ae0d8c1ed800c80330064000405d8596036202dc01500010166000809500aa093a02bc001071e1a3c18b871e80ab0aac0054033800202e4019401b8002020414482e902ea03b43a884090036093c3c583310231010e00080a7095a018c047804d00860a2404081750549014e00080b900e101460ba80a8809f00042388032809b0adc12d822e809300041508095056d00ee000804904b60efc19440398092096c194403782f20432018c49f000100a611380a0804f04f4000c027006e000401880288003000401c82ab0e2a00ea005c0c9019a002a020c14f0d81002e005820e807b013401b80010056013401b8029007a1c0c01d403d800200e4392803c804f009c020403186e600c2026c49b00c20caa021c06305d2023a01fc03f0056000a012c1f50565002e064804301da002c01c80a506e20dd402682f3008603b400580250f260cf2026c261012e0bec12f82f505821c7c18b824c804b032401c804301da02941aa83ad00ea0094204842300ae019a021c04302a90126102822a80870124005835500fe0654207842b0252010c19e8637036202340ce8099035a035c0b98150808700e406480a500ba00e40d480428093074c10a4011836a001e16d800706e60c6a003c0010022001c04a82d4800f01241478011000200d4199804f01da04bc03c87370812013421180010f5a0b1c00384bd05da021c032404f8022000401a8049051e077403082e3009e039c175404f852208dc199801b000201ec1db84090246016436540498022000404a804905a9013602d82e280930004016c0350059004608e8001029200442248045867e045a008c153023a012400082cf05ca004416a8023081e10ac13b81b10ee603b404c82e300fe011416d404b839618da008c00100220baa024c12d0411000600082d0808300040d3403f8002069201ec001068d00ee00081a2807300040d040378002064a018c001020d00a600080f4804f00041b48106803f1c64098804280230b5418d8011036a089c04a8751023a103c05086c5050e037416d401180220d4c03b8083012500460428093002100760478019812a093a00ac2f7012a0b22007c305002e1c541be400b8002085c0d082f100060d5411380cd041e029404083ad01420094143840f0d8a037410a4009830a062c0844001801200041b583690685000600c800b041a005400082f1019a) (q (ReplayFast.packedGroup 3 0x40034003836a00060008003000200143768001000a1ac40048005001a00ac1044009800a003401582ed001a0014015800b023a0004006812d000a00ac01a800906660a3c01782c705d610241ce400b800a00f4006803f05c50016002800b05ee006c381808e801700240028073001a002c1af800f03ca0042007c3330f5a102423b81e8801700640004005800a0024011828d001a1c5400e825c800b004c00680050e2a007411e4005801a01d401084090846003c033817f000a02740058010801f006c0078010802700040068075004600842048423003e004400a809d02fe019c00281c30017003400b800b0042) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13222 : (runProg 5 (evenMask 217) (s13222,get4 s13222 0) p13222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h38 h54 h56 h66 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s13222 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1814 u67 67) u97 97),Z3351,(R (R Z7354 u98 98) u104 104)⟩,⟨Z686,(R u108 Z2271 108),Z3746,(R Z7757 u98 98)⟩,⟨(R (R Z985 u67 67) u81 81),(R (R Z2485 u104 104) u128 128),(R (R Z6069 u70 70) u104 104),(R (R Z985 u67 67) u81 81)⟩,⟨(R u27 Z1377 27),(R u121 Z2931 121),(R (R Z6855 u68 68) u128 128),(R u27 Z1377 27)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R u101 Z1896 101),Z3433,(R Z7463 u104 104)⟩,⟨Z732,(R u101 Z2316 101),Z3824,Z732⟩,⟨Z1107,(R u116 Z2675 116),Z6486,Z1107⟩,⟨(R u85 Z1482 85),(R u121 Z2982 121),(R (R (R Z6949 u70 70) u82 82) u98 98),(R u85 Z1482 85)⟩⟩,⟨⟨(R u27 Z518 27),(R u101 Z1997 101),Z3577,(R Z7537 u82 82)⟩,⟨Z768,Z2378,(R Z4811 u8 8),Z768⟩,⟨Z1180,(R u101 (R u85 Z2746 85) 101),(R (R (R Z6723 u68 68) u70 70) u104 104),Z1180⟩,⟨(R u27 Z1559 27),Z3158,(R (R Z7010 u70 70) u104 104),(R u27 Z1559 27)⟩⟩,⟨⟨Z625,(R u108 (R u74 Z2156 74) 108),Z3661,(R Z7662 u104 104)⟩,⟨Z825,Z2432,Z5752,Z825⟩,⟨(R Z1250 u120 120),(R Z2855 u120 120),(R (R (R Z6798 u68 68) u82 82) u104 104),(R Z1250 u120 120)⟩,⟨(R Z1654 u128 128),(R Z3260 u128 128),(R Z7137 u104 104),(R Z1654 u128 128)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1819,Z3372,(R Z7375 u104 104)⟩,⟨Z701,(R u37 Z2278 37),Z3754,(R Z7771 u104 104)⟩,⟨Z1001,Z2541,(R (R Z6100 u70 70) u128 128),Z1001⟩,⟨(R u91 Z1384 91),(R u121 Z2940 121),(R (R (R Z6862 u68 68) u104 104) u128 128),(R u91 Z1384 91)⟩⟩,⟨⟨(R Z322 u8 8),(R u37 Z1959 37),Z3470,(R Z7478 u128 128)⟩,⟨Z742,Z2329,Z3835,Z742⟩,⟨Z1112,(R (R u116 Z2695 116) u120 120),(R Z6572 u104 104),Z1112⟩,⟨Z1500,(R u121 (R u91 Z3038 91) 121),(R (R Z6972 u70 70) u98 98),Z1500⟩⟩,⟨⟨Z565,(R (R Z2033 u8 8) u38 38),Z3613,(R (R Z7544 u82 82) u104 104)⟩,⟨Z776,Z2385,Z5401,Z776⟩,⟨Z1184,(R u54 Z2760 54),(R (R Z6738 u68 68) u98 98),Z1184⟩,⟨(R u91 Z1591 91),(R u54 Z3178 54),(R (R Z7026 u70 70) u128 128),(R u91 Z1591 91)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z2193 u44 44),Z3690,(R (R Z7689 u98 98) u104 104)⟩,⟨(R u1 Z833 1),Z2439,Z5850,(R u1 Z833 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u56 (R u54 Z2861 54) 56),(R Z6820 u68 68),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z1726,(R u56 Z3272 56),(R Z7150 u104 104),Z1726⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u116 (R u108 Z1852 108) 116),Z3378,(R (R Z7410 u82 82) u128 128)⟩,⟨(R u74 Z709 74),(R u37 Z2291 37),Z3784,(R Z7803 u104 104)⟩,⟨(R u116 Z1033 116),(R (R (R Z2592 u82 82) u98 98) u118 118),(R Z6319 u104 104),(R u116 Z1033 116)⟩,⟨(R u27 Z1400 27),(R u57 Z2954 57),(R Z6896 u70 70),(R u27 Z1400 27)⟩⟩,⟨⟨(R Z350 u69 69),(R u37 Z1969 37),Z3495,(R (R Z7504 u82 82) u104 104)⟩,⟨Z754,Z2339,Z3854,Z754⟩,⟨(R u85 Z1123 85),Z2700,(R Z6622 u104 104),(R u85 Z1123 85)⟩,⟨Z1525,(R u116 (R u108 Z3098 108) 116),(R (R Z6982 u70 70) u98 98),Z1525⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R u57 Z2076 57),Z3633,(R (R Z7560 u82 82) u128 128)⟩,⟨Z783,Z2398,Z5570,Z783⟩,⟨Z1199,(R u56 Z2807 56),(R (R Z6765 u68 68) u82 82),Z1199⟩,⟨Z1606,(R (R Z3206 u118 118) u128 128),Z7070,Z1606⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u108 Z2203 108),Z3713,(R Z7710 u104 104)⟩,⟨(R Z906 u2 2),Z2449,(R Z5982 u68 68),(R Z906 u2 2)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u56 (R u54 Z2873 54) 56),(R Z6837 u68 68),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z1765,(R u56 Z3279 56),Z7298,Z1765⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R u101 Z1889 101),Z3385,(R (R Z7452 u98 98) u128 128)⟩,⟨Z724,(R u101 Z2307 101),Z3792,(R (R Z7811 u104 104) u128 128)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R u116 Z2623 116),(R (R Z6372 u82 82) u104 104),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u91 Z1426 91),(R u121 Z2977 121),(R (R Z6924 u70 70) u104 104),(R u91 Z1426 91)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u104 104),(R u37 Z1973 37),Z3543,(R (R Z7521 u82 82) u128 128)⟩,⟨Z761,Z2369,Z3875,Z761⟩,⟨Z1167,(R u37 Z2714 37),(R Z6709 u128 128),Z1167⟩,⟨Z1550,(R u121 Z3138 121),(R (R Z6996 u70 70) u98 98),Z1550⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z2134,Z3641,(R (R Z7651 u98 98) u128 128)⟩,⟨(R Z799 u8 8),Z2420,Z5741,(R Z799 u8 8)⟩,⟨Z1235,Z2832,(R Z6781 u68 68),Z1235⟩,⟨Z1634,Z3251,(R (R Z7129 u98 98) u104 104),Z1634⟩⟩,⟨⟨Z679,(R u108 Z2256 108),Z3721,(R (R Z7742 u98 98) u104 104)⟩,⟨(R u27 Z941 27),(R Z2458 u44 44),(R (R Z5998 u68 68) u104 104),(R u27 Z941 27)⟩,⟨(R u74 Z1349 74),(R u56 (R Z2884 u52 52) 56),(R (R (R Z6847 u68 68) u98 98) u128 128),(R u74 Z1349 74)⟩,⟨Z1791,Z3317,(R Z7311 u82 82),Z1791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1815 u67 67) u97 97),Z3352,(R Z7362 u104 104)⟩,⟨Z687,(R u108 Z2272 108),Z3749,(R (R Z7758 u98 98) u128 128)⟩,⟨Z989,(R u57 Z2490 57),(R (R Z6070 u70 70) u104 104),Z989⟩,⟨(R u91 Z1379 91),(R u121 Z2933 121),(R (R Z6857 u68 68) u104 104),(R u91 Z1379 91)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R u101 Z1901 101),Z3441,(R Z7466 u104 104)⟩,⟨Z733,(R u101 Z2317 101),Z3828,Z733⟩,⟨(R u54 Z1108 54),(R u116 Z2681 116),(R (R Z6538 u98 98) u104 104),(R u54 Z1108 54)⟩,⟨Z1483,(R u57 (R u27 Z3014 27) 57),(R (R (R Z6951 u70 70) u82 82) u104 104),Z1483⟩⟩,⟨⟨(R u27 Z522 27),(R u101 Z1998 101),Z3579,(R (R Z7538 u82 82) u128 128)⟩,⟨Z770,Z2381,Z4906,Z770⟩,⟨Z1181,(R u56 (R u54 Z2754 54) 56),(R (R Z6729 u68 68) u70 70),Z1181⟩,⟨(R u27 Z1570 27),(R u54 Z3172 54),(R (R Z7011 u70 70) u104 104),(R u27 Z1570 27)⟩⟩,⟨⟨Z631,(R u108 (R u74 Z2159 74) 108),Z3663,(R Z7665 u104 104)⟩,⟨Z826,Z2435,Z5772,Z826⟩,⟨(R Z1251 u120 120),(R Z2856 u120 120),(R (R Z6801 u68 68) u82 82),(R Z1251 u120 120)⟩,⟨(R Z1655 u128 128),(R Z3262 u128 128),Z7140,(R Z1655 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1822,Z3373,(R (R Z7376 u104 104) u128 128)⟩,⟨(R u74 Z703 74),(R u37 Z2285 37),Z3756,(R Z7774 u104 104)⟩,⟨Z1003,(R u54 Z2547 54),Z6122,Z1003⟩,⟨(R u91 Z1388 91),(R u121 Z2941 121),(R (R Z6883 u68 68) u128 128),(R u91 Z1388 91)⟩⟩,⟨⟨(R Z323 u8 8),(R u37 Z1960 37),Z3472,(R Z7482 u128 128)⟩,⟨Z744,Z2330,Z3837,Z744⟩,⟨(R u54 Z1113 54),(R (R u116 Z2696 116) u120 120),(R Z6606 u104 104),(R u54 Z1113 54)⟩,⟨Z1501,(R u121 (R u91 Z3040 91) 121),(R (R Z6974 u70 70) u104 104),Z1501⟩⟩,⟨⟨Z570,(R u57 Z2067 57),Z3615,(R (R (R Z7545 u82 82) u104 104) u128 128)⟩,⟨Z777,Z2386,Z5506,Z777⟩,⟨(R u85 Z1190 85),(R u56 (R u54 Z2766 54) 56),(R (R Z6740 u68 68) u104 104),(R u85 Z1190 85)⟩,⟨(R u91 Z1592 91),Z3194,(R (R Z7030 u70 70) u128 128),(R u91 Z1592 91)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u108 Z2197 108),Z3691,(R Z7691 u98 98)⟩,⟨(R u1 Z840 1),Z2443,Z5851,(R u1 Z840 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u56 (R u54 Z2862 54) 56),(R (R Z6821 u68 68) u104 104),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z1734 u2 2) u38 38),(R u56 Z3273 56),(R (R Z7151 u104 104) u128 128),(R (R Z1734 u2 2) u38 38)⟩⟩⟩,⟨⟨⟨Z161,(R u37 Z1880 37),Z3380,(R Z7424 u98 98)⟩,⟨(R u74 Z710 74),(R u37 Z2294 37),Z3786,(R Z7806 u104 104)⟩,⟨(R u85 Z1070 85),Z2594,(R (R Z6369 u82 82) u104 104),(R u85 Z1070 85)⟩,⟨(R u27 Z1402 27),(R u57 Z2956 57),(R Z6899 u70 70),(R u27 Z1402 27)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u37 Z1970 37),Z3508,(R (R Z7511 u82 82) u128 128)⟩,⟨Z755,(R Z2351 u38 38),Z3861,Z755⟩,⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R u54 (R u37 Z2703 37) 54),(R Z6623 u104 104),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨Z1529,(R u121 Z3132 121),(R (R Z6984 u70 70) u104 104),Z1529⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R (R Z2112 u73 73) u97 97),Z3635,(R (R Z7566 u82 82) u128 128)⟩,⟨Z784,Z2404,Z5735,Z784⟩,⟨Z1201,(R u56 Z2810 56),(R (R Z6771 u68 68) u104 104),Z1201⟩,⟨Z1622,(R (R Z3208 u118 118) u128 128),(R (R Z7087 u82 82) u104 104),Z1622⟩⟩,⟨⟨Z671,(R u108 Z2205 108),Z3716,(R (R Z7711 u104 104) u128 128)⟩,⟨(R Z908 u2 2),Z2450,(R (R Z5992 u68 68) u98 98),(R Z908 u2 2)⟩,⟨Z1307,(R u56 (R u54 Z2874 54) 56),(R (R Z6838 u68 68) u128 128),Z1307⟩,⟨Z1773,(R u56 Z3281 56),(R Z7299 u104 104),Z1773⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R u101 Z1891 101),Z3386,(R Z7453 u104 104)⟩,⟨Z726,(R u101 Z2310 101),Z3813,(R (R Z7817 u104 104) u128 128)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u116 Z2626 116),(R (R Z6397 u82 82) u128 128),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1446,(R u121 Z2978 121),(R (R Z6931 u70 70) u128 128),Z1446⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u104 104),(R u37 Z1974 37),Z3564,(R (R (R Z7523 u82 82) u98 98) u104 104)⟩,⟨Z763,Z2370,Z3881,Z763⟩,⟨(R Z1170 u21 21),(R u101 Z2738 101),(R Z6710 u128 128),(R Z1170 u21 21)⟩,⟨Z1552,(R u121 Z3142 121),(R (R (R Z7000 u70 70) u98 98) u128 128),Z1552⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z2140 u10 10) u44 44),Z3642,(R Z7652 u104 104)⟩,⟨(R Z801 u8 8),Z2427,Z5742,(R Z801 u8 8)⟩,⟨Z1238,Z2843,(R (R Z6785 u68 68) u104 104),Z1238⟩,⟨Z1643,Z3252,(R Z7131 u98 98),Z1643⟩⟩,⟨⟨Z680,(R u108 Z2259 108),Z3724,(R (R Z7743 u98 98) u104 104)⟩,⟨(R u27 Z945 27),(R u108 Z2462 108),(R (R Z5999 u68 68) u104 104),(R u27 Z945 27)⟩,⟨(R u74 Z1352 74),(R u57 Z2926 57),(R (R Z6848 u68 68) u104 104),(R u74 Z1352 74)⟩,⟨Z1799,Z3319,(R (R Z7312 u82 82) u104 104),Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1817 u67 67) u97 97),Z3353,(R Z7371 u104 104)⟩,⟨Z691,(R u108 Z2275 108),Z3750,(R (R Z7768 u98 98) u128 128)⟩,⟨Z992,(R u57 Z2499 57),(R (R Z6071 u70 70) u104 104),Z992⟩,⟨(R u91 Z1381 91),(R u121 Z2934 121),(R (R Z6858 u68 68) u104 104),(R u91 Z1381 91)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3446,(R (R Z7467 u104 104) u128 128)⟩,⟨Z738,(R u101 Z2320 101),Z3830,Z738⟩,⟨Z1109,(R u116 Z2682 116),(R (R Z6540 u98 98) u104 104),Z1109⟩,⟨(R u85 Z1487 85),(R u57 (R u27 Z3015 27) 57),(R (R Z6954 u70 70) u82 82),(R u85 Z1487 85)⟩⟩,⟨⟨(R u27 Z531 27),(R u101 Z1999 101),Z3602,(R (R Z7540 u82 82) u104 104)⟩,⟨Z772,Z2382,Z5010,Z772⟩,⟨Z1182,(R u56 (R u54 Z2755 54) 56),(R (R (R Z6730 u68 68) u70 70) u128 128),Z1182⟩,⟨(R u91 Z1585 91),(R u54 Z3173 54),(R (R Z7014 u70 70) u104 104),(R u91 Z1585 91)⟩⟩,⟨⟨Z640,Z2170,Z3670,(R (R Z7666 u104 104) u128 128)⟩,⟨Z827,Z2437,Z5821,Z827⟩,⟨(R Z1252 u120 120),(R Z2857 u120 120),(R (R Z6804 u68 68) u82 82),(R Z1252 u120 120)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u56 Z3266 56),(R Z7146 u104 104),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1825,Z3375,(R (R Z7403 u82 82) u104 104)⟩,⟨(R u74 Z704 74),(R u37 Z2287 37),Z3762,(R (R Z7775 u104 104) u128 128)⟩,⟨(R Z1011 u52 52),(R u54 Z2558 54),Z6233,(R Z1011 u52 52)⟩,⟨(R u91 Z1393 91),(R u121 Z2942 121),(R (R Z6887 u70 70) u82 82),(R u91 Z1393 91)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u37 Z1961 37),Z3483,(R Z7501 u82 82)⟩,⟨Z747,Z2333,Z3839,Z747⟩,⟨(R u54 Z1114 54),(R (R u116 Z2698 116) u120 120),(R Z6610 u104 104),(R u54 Z1114 54)⟩,⟨Z1521,(R u121 (R u91 Z3041 91) 121),(R Z6980 u70 70),Z1521⟩⟩,⟨⟨Z582,(R u57 Z2070 57),Z3620,(R (R Z7556 u82 82) u128 128)⟩,⟨Z778,Z2389,Z5507,Z778⟩,⟨Z1193,(R u54 (R Z2778 u38 38) 54),(R (R Z6747 u68 68) u128 128),Z1193⟩,⟨(R u91 Z1597 91),Z3203,(R (R Z7036 u70 70) u128 128),(R u91 Z1597 91)⟩⟩,⟨⟨(R Z668 u69 69),(R u108 Z2198 108),Z3696,(R (R Z7696 u98 98) u128 128)⟩,⟨(R Z852 u21 21),Z2444,Z5852,(R Z852 u21 21)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u56 (R u54 Z2863 54) 56),(R (R Z6828 u68 68) u128 128),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z1735 u2 2) u38 38),(R u56 Z3275 56),(R Z7293 u82 82),(R (R Z1735 u2 2) u38 38)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R u37 Z1885 37),Z3382,(R Z7426 u104 104)⟩,⟨Z713,(R u37 Z2296 37),Z3787,(R (R Z7807 u104 104) u128 128)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z2616 u52 52),(R (R Z6370 u82 82) u104 104),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u91 Z1421 91),(R u121 Z2973 121),(R (R Z6900 u70 70) u128 128),(R u91 Z1421 91)⟩⟩,⟨⟨Z387,(R u37 Z1971 37),Z3514,(R Z7513 u82 82)⟩,⟨Z758,(R Z2353 u38 38),Z3866,Z758⟩,⟨Z1148,(R u54 (R u37 Z2706 37) 54),(R Z6624 u104 104),Z1148⟩,⟨Z1533,(R u121 Z3136 121),(R (R Z6991 u70 70) u128 128),Z1533⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z2117,Z3637,(R (R Z7644 u98 98) u104 104)⟩,⟨Z790,Z2406,Z5736,Z790⟩,⟨Z1202,(R u56 Z2813 56),(R (R Z6778 u68 68) u128 128),Z1202⟩,⟨Z1625,(R (R Z3210 u118 118) u128 128),(R (R Z7094 u82 82) u128 128),Z1625⟩⟩,⟨⟨Z673,Z2222,Z3718,(R (R Z7733 u98 98) u104 104)⟩,⟨(R Z909 u2 2),Z2451,(R Z5994 u68 68),(R Z909 u2 2)⟩,⟨(R Z1330 u10 10),(R u56 (R u54 Z2875 54) 56),(R (R (R Z6840 u68 68) u98 98) u104 104),(R Z1330 u10 10)⟩,⟨Z1787,(R u56 Z3282 56),Z7305,Z1787⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R u101 Z1892 101),Z3390,(R Z7460 u128 128)⟩,⟨Z728,(R u101 Z2311 101),Z3816,(R Z7836 u128 128)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u116 Z2627 116),(R (R Z6399 u82 82) u128 128),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1447,(R u121 Z2979 121),(R (R Z6938 u70 70) u104 104),Z1447⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R u101 Z1995 101),Z3572,(R (R (R Z7530 u82 82) u98 98) u128 128)⟩,⟨Z764,Z2373,(R Z3991 u8 8),Z764⟩,⟨(R u85 Z1177 85),(R u101 Z2740 101),(R (R (R Z6717 u68 68) u70 70) u82 82),(R u85 Z1177 85)⟩,⟨(R u27 Z1554 27),(R u121 Z3144 121),(R (R Z7001 u70 70) u104 104),(R u27 Z1554 27)⟩⟩,⟨⟨Z618,(R u108 Z2144 108),Z3644,(R Z7659 u128 128)⟩,⟨Z805,Z2429,Z5750,Z805⟩,⟨Z1241,(R Z2853 u120 120),(R (R Z6795 u68 68) u82 82),Z1241⟩,⟨Z1646,Z3257,(R Z7132 u98 98),Z1646⟩⟩,⟨⟨Z681,(R u108 Z2265 108),Z3742,(R (R Z7746 u98 98) u104 104)⟩,⟨(R u27 Z954 27),(R u108 Z2468 108),(R (R Z6000 u68 68) u104 104),(R u27 Z954 27)⟩,⟨(R Z1355 u82 82),(R u57 Z2929 57),(R Z6851 u68 68),(R Z1355 u82 82)⟩,⟨(R Z1812 u97 97),Z3322,(R (R Z7319 u82 82) u128 128),(R Z1812 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1818,Z3359,(R Z7372 u104 104)⟩,⟨(R u74 Z698 74),Z2276,Z3752,(R Z7770 u104 104)⟩,⟨Z995,(R u121 Z2516 121),(R (R Z6072 u70 70) u104 104),Z995⟩,⟨(R u91 Z1383 91),(R u121 Z2936 121),(R (R Z6861 u68 68) u104 104),(R u91 Z1383 91)⟩⟩,⟨⟨Z300,(R (R (R (R Z1957 u70 70) u98 98) u104 104) u118 118),Z3463,Z7474⟩,⟨Z739,(R u101 Z2322 101),Z3833,Z739⟩,⟨(R u54 Z1111 54),(R (R u116 Z2694 116) u120 120),(R Z6570 u104 104),(R u54 Z1111 54)⟩,⟨Z1496,(R u121 (R u91 Z3029 91) 121),(R (R (R Z6958 u70 70) u82 82) u128 128),Z1496⟩⟩,⟨⟨(R u91 Z557 91),(R u101 Z2000 101),Z3603,(R (R Z7541 u82 82) u104 104)⟩,⟨Z774,Z2383,Z5215,Z774⟩,⟨Z1183,(R u56 (R u54 Z2757 54) 56),(R (R Z6734 u68 68) u82 82),Z1183⟩,⟨(R u91 Z1586 91),Z3174,(R (R (R Z7015 u70 70) u104 104) u128 128),(R u91 Z1586 91)⟩⟩,⟨⟨Z642,Z2188,Z3689,(R Z7687 u128 128)⟩,⟨Z829,Z2438,Z5845,Z829⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2858,(R (R (R Z6805 u68 68) u82 82) u128 128),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u56 Z3269 56),(R Z7147 u104 104),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1831,Z3376,(R Z7409 u82 82)⟩,⟨Z707,(R u37 Z2290 37),Z3763,Z7789⟩,⟨(R u116 Z1022 116),(R u54 Z2560 54),Z6235,(R u116 Z1022 116)⟩,⟨(R u27 Z1395 27),(R u121 Z2945 121),(R (R Z6893 u70 70) u104 104),(R u27 Z1395 27)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u37 Z1962 37),Z3491,(R Z7503 u82 82)⟩,⟨Z752,Z2335,Z3840,Z752⟩,⟨(R u54 Z1115 54),(R (R u116 Z2699 116) u120 120),(R Z6621 u104 104),(R u54 Z1115 54)⟩,⟨Z1524,(R u116 (R u108 Z3092 108) 116),(R (R Z6981 u70 70) u128 128),Z1524⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R u57 Z2074 57),Z3632,(R Z7559 u82 82)⟩,⟨Z781,Z2395,Z5508,Z781⟩,⟨Z1194,Z2806,(R Z6764 u68 68),Z1194⟩,⟨(R u91 Z1598 91),(R (R Z3205 u118 118) u128 128),Z7053,(R u91 Z1598 91)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u108 Z2201 108),Z3708,(R Z7697 u104 104)⟩,⟨Z887,Z2445,Z5872,Z887⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u56 Z2867 56),(R (R Z6831 u68 68) u104 104),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z1737 u2 2) u38 38),(R u56 Z3278 56),Z7295,(R (R Z1737 u2 2) u38 38)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R (R u37 Z1888 37) u38 38),Z3384,(R (R Z7445 u98 98) u104 104)⟩,⟨(R u74 Z716 74),(R u101 Z2304 101),Z3789,(R Z7810 u104 104)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u116 Z2621 116),(R (R Z6371 u82 82) u104 104),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u91 Z1424 91),(R u121 Z2976 121),(R Z6917 u70 70),(R u91 Z1424 91)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R u37 Z1972 37),Z3539,(R (R Z7514 u82 82) u104 104)⟩,⟨Z759,(R Z2354 u38 38),Z3868,Z759⟩,⟨Z1158,(R u54 (R u37 Z2708 37) 54),(R (R Z6626 u104 104) u128 128),Z1158⟩,⟨Z1539,(R u121 Z3137 121),(R (R (R Z6993 u70 70) u98 98) u104 104),Z1539⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z2122,Z3639,(R Z7650 u98 98)⟩,⟨(R Z798 u8 8),Z2418,Z5737,(R Z798 u8 8)⟩,⟨Z1230,Z2819,(R (R Z6779 u68 68) u82 82),Z1230⟩,⟨Z1628,Z3219,(R Z7110 u104 104),Z1628⟩⟩,⟨⟨Z675,(R u108 Z2255 108),Z3719,(R (R Z7740 u98 98) u128 128)⟩,⟨(R u27 Z938 27),Z2455,(R Z5996 u68 68),(R u27 Z938 27)⟩,⟨(R u74 Z1345 74),(R u56 Z2879 56),(R (R Z6846 u68 68) u98 98),(R u74 Z1345 74)⟩,⟨Z1788,(R u56 Z3284 56),(R Z7306 u128 128),Z1788⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R u101 Z1895 101),Z3432,(R Z7462 u104 104)⟩,⟨Z729,(R u101 Z2313 101),Z3823,Z729⟩,⟨Z1095,(R u116 Z2630 116),(R Z6462 u104 104),Z1095⟩,⟨(R u85 Z1481 85),(R u121 Z2981 121),(R (R Z6945 u70 70) u128 128),(R u85 Z1481 85)⟩⟩,⟨⟨(R u27 Z515 27),(R u101 Z1996 101),Z3575,(R (R Z7531 u82 82) u104 104)⟩,⟨Z765,Z2377,(R Z4751 u8 8),Z765⟩,⟨(R u85 Z1178 85),(R u101 (R u85 Z2742 85) 101),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u85 Z1178 85)⟩,⟨(R u27 Z1558 27),(R u121 Z3149 121),(R (R Z7008 u70 70) u128 128),(R u27 Z1558 27)⟩⟩,⟨⟨Z622,(R u108 (R u74 Z2147 74) 108),Z3645,(R Z7661 u104 104)⟩,⟨Z812,Z2430,Z5751,Z812⟩,⟨(R Z1249 u120 120),(R Z2854 u120 120),(R (R Z6797 u68 68) u82 82),(R Z1249 u120 120)⟩,⟨Z1649,(R Z3258 u128 128),(R (R Z7136 u98 98) u128 128),Z1649⟩⟩,⟨⟨Z685,(R u108 Z2269 108),Z3743,(R (R (R Z7747 u98 98) u104 104) u128 128)⟩,⟨(R u91 Z971 91),(R u108 Z2474 108),(R Z6054 u70 70),(R u91 Z971 91)⟩,⟨(R u27 Z1365 27),(R u121 Z2930 121),(R Z6854 u68 68),(R u27 Z1365 27)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3341,(R Z7335 u104 104),(R (R Z1813 u67 67) u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13222 ok13222)
