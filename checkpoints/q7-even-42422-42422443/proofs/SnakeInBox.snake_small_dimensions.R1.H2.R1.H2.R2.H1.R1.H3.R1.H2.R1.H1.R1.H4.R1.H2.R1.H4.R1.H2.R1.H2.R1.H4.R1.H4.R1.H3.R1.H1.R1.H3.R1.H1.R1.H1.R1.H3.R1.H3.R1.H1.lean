import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s16625 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 81373255860236) (lf 1204359) (lf 1204359)) (lf 319511) (lf 16175145189) (lf 1008913529116033048)) (node (node (lf 1237015) (lf 8707601871202370748430) (lf 1237015) (lf 1237015)) (lf 4228341807) (lf 8121131061) (lf 878304193998700596)) (node (node (lf 122608365609119) (lf 108861986488346) (lf 122608365609119) (lf 122608365609119)) (lf 1794253) (lf 1153061709118423230) (lf 136355549569144)) (node (node (lf 59926672416805) (lf 140750105870396) (lf 59926672416805) (lf 59926672416805)) (lf 1826911) (lf 3440955) (lf 7895981169550786134046))) (node (node (node (lf 1253511) (lf 8560009903114404757516) (lf 1253511) (lf 1253511)) (lf 12416622745) (lf 13429788191944845590572) (lf 123158389325852)) (node (node (lf 10805780631) (lf 122055320911886) (lf 10805780631) (lf 10805780631)) (lf 1581121) (lf 16443416757) (lf 1135014320964337722)) (node (node (lf 4362346521) (lf 120957017227296) (lf 4362346521) (lf 4362346521)) (lf 647183) (lf 141304359002305) (lf 1008900880973791260)) (node (node (lf 846773498580074636) (lf 8560181059691454447664) (lf 846773498580074636) (lf 846773498580074636)) (lf 6510338081) (lf 3244369) (lf 9298059827641410191404))) (node (node (node (lf 927828394254614662) (lf 140746884644876) (lf 927828394254614662) (lf 927828394254614662)) (lf 35738222026805) (lf 140203907735727) (lf 1008913529518686238)) (node (node (lf 15944730714125) (lf 6936696429023057936404) (lf 15944730714125) (lf 15944730714125)) (lf 141300197728417) (lf 17114816699) (lf 1035937878545055816)) (node (node (lf 55528894341157) (lf 8781641058972081029152) (lf 55528894341157) (lf 55528894341157)) (lf 1098999269653364884) (lf 9482770506747171700928) (lf 1026922976333217820)) (node (node (lf 855780697969049742) (lf 127558113624156) (lf 855780697969049742) (lf 855780697969049742)) (lf 130307497681061) (lf 3244397) (lf 1080989267780206656))) (node (node (node (lf 10403094675) (lf 8117234003248553295886) (lf 10403094675) (lf 10403094675)) (lf 106115557187757) (lf 1153054011731837160) (lf 1116999921515298860)) (node (node (lf 85837127663781805736280084) (lf 8191345242015231868948) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 178127595274244) (lf 141304224719037) (lf 1144031966183538774)) (node (node (lf 15503581351) (lf 8707854084876131860516) (lf 15503581351) (lf 15503581351)) (lf 16846119067) (lf 3359007) (lf 1008923970718318620)) (node (lf 16174686381) (lf 1044962122311188646) (lf 3441021) (lf 1117024664419237990)))) (node (node (node (node (lf 1597603) (lf 5903651734897633214476) (lf 1597603) (lf 1597603)) (lf 1515671) (lf 16712081641) (lf 1144021517937393688)) (node (node (lf 10671562903) (lf 127552879132686) (lf 10671562903) (lf 10671562903)) (lf 8523341871) (lf 7852564565) (lf 1008913530995081268)) (node (node (lf 8191210140627843104910) (lf 8707854079378573721626) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1794255) (lf 70927023841401) (lf 1144050657881211000)) (node (node (lf 33538124849165) (lf 1949806) (lf 33538124849165) (lf 33538124849165)) (lf 69825364418591) (lf 3408193) (lf 8486403080700132130846))) (node (node (node (lf 221195) (lf 6936714439023520940044) (lf 221195) (lf 221195)) (lf 16711688377) (lf 132507057823917) (lf 136348770959388)) (node (node (lf 32437673631771) (lf 8560289127390813863950) (lf 32437673631771) (lf 32437673631771)) (lf 96718788228421268288176160) (lf 1693419988130267192) (lf 963877535526600768)) (node (node (lf 106113677910169) (lf 130852622024736) (lf 106113677910169) (lf 106113677910169)) (lf 794697) (lf 141304358904001) (lf 1135001672419213340)) (node (node (lf 8707709976289488437388) (lf 8560280138883256778800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 140752589668572) (lf 3178845) (lf 8265105209906579554348))) (node (node (node (lf 2214715405) (lf 8781442889593360089100) (lf 2214715405) (lf 2214715405)) (lf 68723570860085) (lf 9372026984762365821102) (lf 1135014319085289502)) (node (node (lf 51129237069837) (lf 8117306064141126238228) (lf 51129237069837) (lf 51129237069837)) (lf 7121298999747529801888) (lf 70926889492573) (lf 1144024269602144328)) (node (node (lf 15369347237) (lf 1343524) (lf 15369347237) (lf 15369347237)) (lf 122060220809414) (lf 9482761497348356702400) (lf 1008916274136809500)) (node (node (lf 8781505959783715618958) (lf 140753327095916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1062977070778040484) (lf 3252619) (lf 1080989268317077576))) (node (node (node (lf 46731190542357) (lf 84671925010446) (lf 46731190542357) (lf 46731190542357)) (lf 106115557138605) (lf 1153054011731804336) (lf 878304193596047406)) (node (node (lf 52229017165851) (lf 6493974574551758274586) (lf 52229017165851) (lf 52229017165851)) (lf 8486466157489704943750) (lf 139104127525053) (lf 1117015865977405536)) (node (node (lf 1908903) (lf 1441840) (lf 1908903) (lf 1908903)) (lf 68725987057693) (lf 3391797) (lf 1117015860944044060)) (node (lf 33538661720085) (lf 66527500755045) (lf 3441023) (lf 78074720927756)))) (node (node (node (node (lf 303109) (lf 84671790792716) (lf 303109) (lf 303109)) (lf 4362543157) (lf 7449976939) (lf 107214061027356)) (node (node (lf 10671546503) (lf 8707655914397899292686) (lf 10671546503) (lf 10671546503)) (lf 12953575583) (lf 16712114405) (lf 1144021519816441908)) (node (node (lf 18144022470681) (lf 90170691190816) (lf 18144022470681) (lf 18144022470681)) (lf 1925339) (lf 70927023808577) (lf 1008893184392282140)) (node (node (lf 103915728511141) (lf 127558247841886) (lf 103915728511141) (lf 103915728511141)) (lf 140202699579551) (lf 3178821) (lf 7379535393577343860780))) (node (node (node (lf 1155085) (lf 8707601870102859120652) (lf 1155085) (lf 1155085)) (lf 1414197357364871227) (lf 9298240007368016167084) (lf 878296495940796446)) (node (node (lf 981871590588432522) (lf 5903651739295679725588) (lf 981871590588432522) (lf 981871590588432522)) (lf 106115691421857) (lf 140754200363192) (lf 131954483134528)) (node (node (lf 105563922088088) (lf 8560136014899087638560) (lf 105563922088088) (lf 105563922088088)) (lf 14430134419) (lf 141304224751809) (lf 1008901980485435420)) (node (node (lf 91277957943850287122137102) (lf 120959567364166) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6913040483) (lf 3514795) (lf 9371954890327439704108))) (node (node (node (lf 270351) (lf 120955675049996) (lf 270351) (lf 270351)) (lf 35738221977645) (lf 132507192107185) (lf 878304193461829676)) (node (node (lf 51129505521685) (lf 8117360107336654782484) (lf 51129505521685) (lf 51129505521685)) (lf 9445602264933327044768) (lf 114852565098911132447113276) (lf 131955624009812)) (node (node (lf 1368103) (lf 130852890460196) (lf 1368103) (lf 1368103)) (lf 999917328870719638) (lf 3383707) (lf 1117002666804314140)) (node (lf 4362477615) (lf 1892455) (lf 3449251) (lf 9298185950421209350228))) (node (node (node (lf 83418980840616371454885892) (lf 87970459942926) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1135012671898730676) (lf 2007251) (lf 963877534318641198)) (node (node (lf 86441664369572614550798358) (lf 8560009910810986151962) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 860233) (lf 9445872510601273245884) (lf 131956697751652)) (node (node (lf 1515685) (lf 130853695766576) (lf 1515685) (lf 1515685)) (lf 12839492372788973043740) (lf 3359031) (lf 1135032458745249820)) (node (lf 103915996881045) (lf 1621353597059760200) (lf 878288798956634136) (lf 8117206980551277395980)))) (node (node (node (node (lf 1630343) (lf 87970325725196) (lf 1630343) (lf 1630343)) (lf 8120705081) (lf 1941613) (lf 109960491499548)) (node (node (lf 10330428900450345598996) (lf 8560136005003482988558) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 17114325179) (lf 16980549845) (lf 1008913531397734458)) (node (node (lf 2214830105) (lf 8781388857392947822624) (lf 2214830105) (lf 2214830105)) (lf 14832738445) (lf 70926889394241) (lf 783720896249823260)) (node (node (lf 130304812916909) (lf 140753058660456) (lf 130304812916909) (lf 130304812916909)) (lf 9371950412022486253726) (lf 3293509) (lf 8412616112101741101100))) (node (node (node (lf 13691363466) (lf 120955675049996) (lf 13691363466) (lf 13691363466)) (lf 137451705696443) (lf 9298240007367613317292) (lf 878307491057238046)) (node (node (lf 18143888236565) (lf 84672327663636) (lf 18143888236565) (lf 18143888236565)) (lf 141300197744801) (lf 8523833403) (lf 954873085252239432)) (node (node (lf 123158188531864) (lf 127554087092256) (lf 123158188531864) (lf 123158188531864)) (lf 134705007206549) (lf 141303956250849) (lf 1144009971319816220)) (node (node (lf 131404458762415) (lf 130855172161606) (lf 131404458762415) (lf 131404458762415)) (lf 7315726437) (lf 3424615) (lf 8265096203806836424750))) (node (node (node (lf 401421) (lf 9445777877827245113356) (lf 401421) (lf 401421)) (lf 68723570810925) (lf 141303419347177) (lf 1008913530458210348)) (node (node (lf 33537050976269) (lf 8117459186528457113620) (lf 33537050976269) (lf 33537050976269)) (lf 1859779) (lf 139105067180221) (lf 1008923977362178134)) (node (node (lf 1368199) (lf 8560181053094384680996) (lf 1368199) (lf 1368199)) (lf 14832853203) (lf 3408153) (lf 1035944469373550620)) (node (lf 12953460911) (lf 13208337187768711561254) (lf 3219847) (lf 8486529217773582450784))) (node (node (node (lf 98966248267922) (lf 6493992582353198022670) (lf 98966248267922) (lf 98966248267922)) (lf 4362592315) (lf 2007157) (lf 131954482987054)) (node (node (lf 88521357582479) (lf 130852219371546) (lf 88521357582479) (lf 88521357582479)) (lf 876635) (lf 14093884496544365527102) (lf 131956831969382)) (node (node (lf 1908921) (lf 122058407919676) (lf 1908921) (lf 1908921)) (lf 1135030266232520916) (lf 3506487) (lf 139654083887132)) (node (lf 1098981675520925844) (lf 136904835915977) (lf 878304192119652376) (lf 6051198665889813790732))))) (node (node (node (node (node (lf 1597575) (lf 8117234002149041668108) (lf 1597575) (lf 1597575)) (lf 1396149973103722518) (lf 16712016101) (lf 131954482806808)) (node (node (lf 2080579607) (lf 9445471634152094990350) (lf 2080579607) (lf 2080579607)) (lf 4228341791) (lf 8389566565) (lf 878307492533633076)) (node (node (lf 7010483411371519295630) (lf 120956614574106) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1925325) (lf 1153061708313116862) (lf 138554572824700)) (node (node (lf 33538393350157) (lf 1802332) (lf 33538393350157) (lf 33538393350157)) (lf 69825498701911) (lf 3506491) (lf 8264916051025648255006))) (node (node (node (lf 1646745) (lf 8707583855704349605900) (lf 1646745) (lf 1646745)) (lf 16711622837) (lf 1639378441399468076) (lf 125357412614172)) (node (node (lf 10805780629) (lf 127552879132686) (lf 10805780629) (lf 10805780629)) (lf 96716463925156082222497824) (lf 1693423836756607080) (lf 1144021520219095098)) (node (node (lf 6509830169) (lf 122056528871456) (lf 6509830169) (lf 6509830169)) (lf 13893165199) (lf 141304358969585) (lf 1026915279751708700)) (node (node (lf 1062952877965025444) (lf 8707755012281399296048) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 8657838173) (lf 3359063) (lf 8265096202707324796972))) (node (node (node (lf 927837190347636870) (lf 8117360102938608271372) (lf 927837190347636870) (lf 927837190347636870)) (lf 35738222026797) (lf 140203773452463) (lf 1026927928028200990)) (node (node (lf 33537051025429) (lf 8117288049742616723476) (lf 33537051025429) (lf 33537051025429)) (lf 106115288670369) (lf 16846250171) (lf 131954818703432)) (node (node (lf 12148056227) (lf 96768029491236) (lf 12148056227) (lf 12148056227)) (lf 134155184283796) (lf 9482770506747171569856) (lf 1116994970222805020)) (node (node (lf 1071961176731410598) (lf 129757136912476) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 130307766132901) (lf 3309933) (lf 8265096218100487585864))) (node (node (node (lf 945840594210685075) (lf 8559955861018387841038) (lf 945840594210685075) (lf 945840594210685075)) (lf 139101174472891) (lf 9445818464107210014896) (lf 1135014320024813612)) (node (node (lf 85837127663781805736280076) (lf 8560280123490093989908) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 56630687899719) (lf 141304224653501) (lf 1026943873429831776)) (node (node (lf 11879637157) (lf 8781695104366632828964) (lf 11879637157) (lf 11879637157)) (lf 1810525) (lf 3490079) (lf 1144031961552699420)) (node (lf 132504104607917) (lf 1071984270166769830) (lf 3359103) (lf 5460875833932270125068)))) (node (node (node (node (lf 873787397950750854) (lf 84671790792716) (lf 873787397950750854) (lf 873787397950750854)) (lf 1564839) (lf 16175145161) (lf 107212987154460)) (node (node (lf 14429659287) (lf 129751902421006) (lf 14429659287) (lf 14429659287)) (lf 8523341855) (lf 7852564533) (lf 131954483036212)) (node (node (lf 8191210140627843072142) (lf 90170691190816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1925327) (lf 70927023841377) (lf 1144052856904466556)) (node (node (lf 59927477723173) (lf 122060555403356) (lf 59927477723173) (lf 59927477723173)) (lf 140202833862871) (lf 3440961) (lf 8265096195010743402526))) (node (node (node (lf 1155211) (lf 90169349013516) (lf 1155211) (lf 1155211)) (lf 1515673) (lf 139104396091565) (lf 136352529055772)) (node (node (lf 85232590831888008332066826) (lf 8707908115977032499214) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 96718788228421268019740704) (lf 1153058410180968632) (lf 1008913531800387648)) (node (node (lf 123705863954585) (lf 8117360113933724549152) (lf 123705863954585) (lf 123705863954585)) (lf 184724396556360) (lf 141304358772929) (lf 1144008871808172060)) (node (node (lf 1433647) (lf 8781641067768174051376) (lf 1433647) (lf 1433647)) (lf 123709958095008) (lf 3195229) (lf 9371909854331165917228))) (node (node (node (lf 3288457229) (lf 8117414146134136815628) (lf 3288457229) (lf 3288457229)) (lf 33539064438813) (lf 9372022478413690945710) (lf 1144021518340046878)) (node (node (lf 51131384569883) (lf 8191093040436098662420) (lf 51131384569883) (lf 51131384569883)) (lf 9445602264933595545776) (lf 68726792364093) (lf 963886881576763476)) (node (node (lf 15369412773) (lf 120957285662756) (lf 15369412773) (lf 15369412773)) (lf 122060220809366) (lf 3318163) (lf 1026930672914726940)) (node (lf 1071961176664227982) (lf 1099005867797004452) (lf 3375481) (lf 1080990367828721736))) (node (node (node (lf 46732801155093) (lf 8117261024846317568014) (lf 46732801155093) (lf 46732801155093)) (lf 139101174472885) (lf 1153054011597586608) (lf 878307492130979886)) (node (node (lf 52229017165839) (lf 6936696432321592819738) (lf 52229017165839) (lf 52229017165839)) (lf 1646665) (lf 9445872513900345131228) (lf 1135030264486920288)) (node (node (lf 12416589989) (lf 120958090969136) (lf 12416589989) (lf 12416589989)) (lf 68725718556701) (lf 3424565) (lf 1135030259721961500)) (node (lf 11363716799950966136868) (lf 57731273498697) (lf 3506559) (lf 6493893502061884063756)))) (node (node (node (node (lf 1171591) (lf 8117261023746805940236) (lf 1171591) (lf 1171591)) (lf 3825639449) (lf 16040960235) (lf 107214463729692)) (node (node (lf 14429708439) (lf 8781442890692871716878) (lf 14429708439) (lf 14429708439)) (lf 17114341567) (lf 16712114389) (lf 878307492936286266)) (node (node (lf 2214846493) (lf 8117306070738196004896) (lf 2214846493) (lf 2214846493)) (lf 1794187) (lf 70927023611969) (lf 1026907583170199580)) (node (node (lf 97318390243469) (lf 130856782774366) (lf 97318390243469) (lf 97318390243469)) (lf 9371954918371161194702) (lf 3195205) (lf 7822257251347178405932))) (node (node (node (lf 3020136461) (lf 96766418878476) (lf 3020136461) (lf 3020136461)) (lf 11585104751533025091610) (lf 8855504637150434525356) (lf 878297595452440606)) (node (node (lf 981886983952621706) (lf 6493947549655459119124) (lf 981886983952621706) (lf 981886983952621706)) (lf 141300197744829) (lf 2056315) (lf 1116999922857476160)) (node (node (lf 123156108132504) (lf 8707755003485306273824) (lf 123156108132504) (lf 123156108132504)) (lf 8043744303020015894674) (lf 141304224686305) (lf 1026916379263352860)) (node (node (lf 97318524477583) (lf 122059079008326) (lf 97318524477583) (lf 97318524477583)) (lf 15369789603) (lf 3391845) (lf 8486529189186280128556))) (node (node (node (lf 401423) (lf 129751768203276) (lf 401423) (lf 401423)) (lf 68723839311925) (lf 141303419363561) (lf 878307491996762156)) (node (node (lf 33537319477261) (lf 8117414150532183326740) (lf 33537319477261) (lf 33537319477261)) (lf 9445602263833815416992) (lf 141304224768237) (lf 1117009268907638868)) (node (node (lf 6912598055) (lf 140748495257636) (lf 6912598055) (lf 6912598055)) (lf 6376104027) (lf 3326221) (lf 1135017065582231580)) (node (lf 4362477613) (lf 61029942616135) (lf 3506553) (lf 9298194957620464107604))) (node (node (node (lf 83418980840616371656237060) (lf 8117288046444081840142) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1135011022429913260) (lf 2056419) (lf 1008913530592428078)) (node (node (lf 86441664369572614550765582) (lf 8707583863400931000346) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 15638012103) (lf 2089087) (lf 1117018065000661092)) (node (node (lf 1908901) (lf 140749300564016) (lf 1908901) (lf 1908901)) (lf 139103322218709) (lf 3408183) (lf 1144039658134208540)) (node (lf 134702859460757) (lf 15638257893) (lf 878296495538143256) (lf 8707502790911056789516)))) (node (node (node (node (lf 10134610055) (lf 6936696424625011425292) (lf 10134610055) (lf 10134610055)) (lf 8120639513) (lf 68726792429613) (lf 109964249595932)) (node (node (lf 10330428900450345598996) (lf 108861181181966) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819226783) (lf 16980549813) (lf 1035935129162006586)) (node (node (lf 35736342732825) (lf 103364830920736) (lf 35736342732825) (lf 35736342732825)) (lf 15906480269) (lf 70926620958785) (lf 837764092583575580)) (node (node (lf 130304007577741) (lf 140753461313646) (lf 130304007577741) (lf 130304007577741)) (lf 1843297) (lf 3342661) (lf 8486403088396713525292))) (node (node (node (lf 112161729912970) (lf 127552744914956) (lf 112161729912970) (lf 112161729912970)) (lf 1126004373065261210) (lf 1957999) (lf 900827138461597726)) (node (node (lf 18143888236557) (lf 8117261028144852451348) (lf 18143888236557) (lf 18143888236557)) (lf 106115557171377) (lf 17114833147) (lf 963880284506996808)) (node (node (lf 15235080355) (lf 129753110380576) (lf 15235080355) (lf 15235080355)) (lf 134155184283858) (lf 141303956250817) (lf 900822184887795740)) (node (node (lf 131403519221903) (lf 140750776959046) (lf 131403519221903) (lf 131403519221903)) (lf 7047258149) (lf 3457383) (lf 9298113871936450363438))) (node (node (node (lf 401441) (lf 5682263785514463297550) (lf 401441) (lf 401441)) (lf 68723570810909) (lf 132507057856689) (lf 1026927928967725100)) (node (node (lf 51129237020685) (lf 120956211920916) (lf 51129237020685) (lf 51129237020685)) (lf 6778691657) (lf 139105067049149) (lf 131955758227542)) (node (node (lf 1892519) (lf 8707755005684329529380) (lf 1892519) (lf 1892519)) (lf 16846135515) (lf 3490073) (lf 131955623100444)) (node (lf 16174686383) (lf 128108608413863) (lf 3375485) (lf 9298185957018279116896))) (node (node (node (lf 116558434312338) (lf 7305649321597894688782) (lf 116558434312338) (lf 116558434312338)) (lf 4362592303) (lf 8389599349) (lf 1116999921649516590)) (node (node (lf 122606352326807) (lf 8117360110635189665818) (lf 122606352326807) (lf 122606352326807)) (lf 1486246157188972554) (lf 141304358985967) (lf 1117019164512288870)) (node (node (lf 1044936280432230564) (lf 127555966140476) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1135030266232520908) (lf 3522871) (lf 1135043453861691420)) (node (lf 1098979476296204436) (lf 16712016103) (lf 878307490654584856) (lf 81373255860236))))) (node (node (node (node (node (lf 1597579) (lf 8559955859918876213260) (lf 1597579) (lf 1597579)) (lf 1564857) (lf 15638241481) (lf 1116999920173121560)) (node (node (lf 5838675991) (lf 1163278) (lf 5838675991) (lf 5838675991)) (lf 8523341883) (lf 8389566549) (lf 900827139937992756)) (node (node (lf 8191075032088930599054) (lf 122056126218266) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1679499) (lf 1148555359906676926) (lf 139654084452478)) (node (node (lf 59927477755949) (lf 1818718) (lf 59927477755949) (lf 59927477755949)) (lf 53332690001951) (lf 3522875) (lf 9371720695450234617886))) (node (node (node (lf 13423018118) (lf 90169349013516) (lf 13423018118) (lf 13423018118)) (lf 1581241) (lf 139104396091627) (lf 126456924258332)) (node (node (lf 12416458905) (lf 129751902421006) (lf 12416458905) (lf 12416458905)) (lf 96718788228421268288241712) (lf 13872528070710125199416) (lf 900827140743299136)) (node (node (lf 53330676293657) (lf 127554087092256) (lf 53330676293657) (lf 53330676293657)) (lf 14966972559) (lf 141304358969537) (lf 131952938418204)) (node (node (lf 1062946280693858444) (lf 120958090969136) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510321697) (lf 3424599) (lf 9150539918246993887276))) (node (node (node (lf 927837191354310794) (lf 8560081960708442816524) (lf 927837191354310794) (lf 927837191354310794)) (lf 35738222026781) (lf 9372026984762366017742) (lf 131954482855966)) (node (node (lf 51129237069845) (lf 8707583860102396117012) (lf 51129237069845) (lf 51129237069845)) (lf 141300197695649) (lf 9372081034554964132026) (lf 1117002671837872200)) (node (node (lf 99517413499043) (lf 103365099356196) (lf 99517413499043) (lf 99517413499043)) (lf 1540282755446358038) (lf 9482770506746634698944) (lf 1135009369000722460)) (node (node (lf 1071953480082833550) (lf 129757271130206) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 134706081079461) (lf 3285391) (lf 8412670170690432434248))) (node (node (node (lf 1220629) (lf 5903651735997144842254) (lf 1220629) (lf 1220629)) (lf 103916399665325) (lf 1085498367919587504) (lf 1144021519279570988)) (node (node (lf 1302559) (lf 8707854076080038838292) (lf 1302559) (lf 1302559)) (lf 7896134315035445444742) (lf 139104664527037) (lf 1035951072684589152)) (node (node (lf 1368229) (lf 8781713118765142343716) (lf 1368229) (lf 1368229)) (lf 68725987057749) (lf 3440943) (lf 1026943867054456860)) (node (lf 16174817457) (lf 1071983720075411622) (lf 3383707) (lf 5682236762817187397644)))) (node (node (node (node (lf 106501) (lf 6493947545257412608012) (lf 106501) (lf 106501)) (lf 1564823) (lf 16712016073) (lf 94567328481308)) (node (node (lf 10671546515) (lf 96766553096206) (lf 10671546515) (lf 10671546515)) (lf 12953575611) (lf 7852433461) (lf 1116999922052169780)) (node (node (lf 8191210140077751713934) (lf 6493992592248802672672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1794243) (lf 70927023841345) (lf 774706000279355420)) (node (node (lf 59926403915789) (lf 127558113624156) (lf 59926403915789) (lf 59926403915789)) (lf 123710025162911) (lf 3522881) (lf 9298113863140357341214))) (node (node (node (lf 1171595) (lf 8117306059743079727116) (lf 1171595) (lf 1171595)) (lf 2039993) (lf 139104127590573) (lf 138551552344092)) (node (node (lf 85232590957988797898440714) (lf 8781695092272004923406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 96718788228420168508112928) (lf 140754200461496) (lf 1026927930309902400)) (node (node (lf 123708011454623) (lf 8560081971703559094304) (lf 123708011454623) (lf 123708011454623)) (lf 5839167571) (lf 141304224751857) (lf 837765192095219740)) (node (node (lf 26941189316623) (lf 8560289146082511536176) (lf 26941189316623) (lf 26941189316623)) (lf 140752589668512) (lf 3277149) (lf 8412724198492798189612))) (node (node (node (lf 122893) (lf 8560136003903971360780) (lf 122893) (lf 122893)) (lf 68723570860077) (lf 132507192107241) (lf 878297596391964716)) (node (node (lf 18143888187405) (lf 1212436) (lf 18143888187405) (lf 18143888187405)) (lf 9445602264933595545760) (lf 114852675792889672658419772) (lf 1008922877850550356)) (node (node (lf 125906229502117) (lf 127554355527716) (lf 125906229502117) (lf 125906229502117)) (lf 118211594469526) (lf 3514795) (lf 1035937872303685660)) (node (lf 1450033) (lf 1099008066820260004) (lf 3408249) (lf 1117024662405972040))) (node (node (node (lf 46732801187861) (lf 87970459942926) (lf 46732801187861) (lf 46732801187861)) (lf 139101174472877) (lf 2056437) (lf 900827139535339566)) (node (node (lf 52228882915343) (lf 87971265249306) (lf 52228882915343) (lf 52228882915343)) (lf 598087) (lf 9445872513899808129212) (lf 1144037463741677664)) (node (node (lf 1450149) (lf 127555160834096) (lf 1450149) (lf 1450149)) (lf 12839366271999406669852) (lf 3473717) (lf 1144037459110920220)) (node (lf 11363716799950966136852) (lf 66527500755017) (lf 3539327) (lf 6936615359831718608908)))) (node (node (node (node (lf 1237127) (lf 8559982881516640485388) (lf 1237127) (lf 1237127)) (lf 8120639541) (lf 15906726115) (lf 107214866432028)) (node (node (lf 7895918115861830975622) (lf 7305757407988951777294) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819325103) (lf 16712114357) (lf 900827140340645946)) (node (node (lf 35736342749213) (lf 8560027928508030550048) (lf 35736342749213) (lf 35736342749213)) (lf 8634058124478226382986) (lf 70926889590881) (lf 1134993975837704220)) (node (node (lf 130304007577765) (lf 129757942218856) (lf 130304007577765) (lf 130304007577765)) (lf 8265145767599913156766) (lf 3227973) (lf 7822320301741961707564))) (node (node (node (lf 9887652997285959254020) (lf 103363488743436) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 138001394393243) (lf 9298240007368015970476) (lf 878300893987373086)) (node (node (lf 981886983751221386) (lf 6936669407425293664276) (lf 981886983751221386) (lf 981886983751221386)) (lf 106115691323553) (lf 8523849851) (lf 1135014321366990912)) (node (node (lf 123158188531870) (lf 120957017227296) (lf 123158188531870) (lf 123158188531870)) (lf 1744981) (lf 141304224686273) (lf 1116988373152940060)) (node (node (lf 131403519221927) (lf 127556637229126) (lf 131403519221927) (lf 131403519221927)) (lf 15504007331) (lf 3359079) (lf 9150611975841031946284))) (node (node (node (lf 3288604685) (lf 8707854071681992327180) (lf 3288604685) (lf 3288604685)) (lf 68723839311917) (lf 132507192074417) (lf 900827139401121836)) (node (node (lf 51129505521677) (lf 8560136008302017871892) (lf 51129505521677) (lf 51129505521677)) (lf 1630403) (lf 141304224768221) (lf 1135023667417153620)) (node (node (lf 1368227) (lf 7305703376888051138596) (lf 1368227) (lf 1368227)) (lf 6241869851) (lf 3277077) (lf 1008922871206674460)) (node (lf 11879702701) (lf 13208364209916567371846) (lf 3539321) (lf 9298276022413756923988))) (node (node (node (lf 99516071190675) (lf 8560009904213916385294) (lf 99516071190675) (lf 99516071190675)) (lf 1135012671898681516) (lf 2056403) (lf 1026927929101942830)) (node (node (lf 88521357615247) (lf 96767358402586) (lf 88521357615247) (lf 88521357615247)) (lf 15570903238) (lf 14093889002893577404478) (lf 1135032463510175844)) (node (node (lf 1515697) (lf 1540156) (lf 1515697) (lf 1515697)) (lf 9298167940976811344076) (lf 3424567) (lf 136355548954652)) (node (lf 846777897163456660) (lf 136905372803303) (lf 878297595049787416) (lf 5682263784414951669772)))) (node (node (node (node (lf 11208351879) (lf 87970325725196) (lf 11208351879) (lf 11208351879)) (lf 12953526453) (lf 1639378441399517284) (lf 116561319460892)) (node (node (lf 1261038683667218452) (lf 9445624756539425865742) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 17114325167) (lf 16443547861) (lf 131954483085370)) (node (node (lf 4362346525) (lf 108862389141536) (lf 4362346525) (lf 4362346525)) (lf 778319) (lf 141304359002353) (lf 900814488306286620)) (node (node (lf 130304812884133) (lf 108863462883376) (lf 130304812884133) (lf 130304812884133)) (lf 6510338141) (lf 3162443) (lf 1080973873275011116))) (node (node (node (lf 3154370575) (lf 129751768203276) (lf 3154370575) (lf 3154370575)) (lf 137451705688218) (lf 69826438291503) (lf 954870333990141982)) (node (node (lf 33537319477275) (lf 8559982885914686996500) (lf 33537319477275) (lf 33537319477275)) (lf 106115557105825) (lf 16980598971) (lf 1008916280780783688)) (node (node (lf 124255955353763) (lf 8191345248612301635616) (lf 124255955353763) (lf 124255955353763)) (lf 120960574963860) (lf 141303956119745) (lf 954865381221548060)) (node (node (lf 131403384938639) (lf 8707908146763358076998) (lf 131403384938639) (lf 131403384938639)) (lf 7315693605) (lf 3539303) (lf 9298167915131978907694))) (node (node (node (lf 1812111379) (lf 5903624714399380570126) (lf 1812111379) (lf 1812111379)) (lf 68723570745373) (lf 141303419347121) (lf 1035935128222482476)) (node (node (lf 51131384569877) (lf 127553281785876) (lf 51131384569877) (lf 51131384569877)) (lf 178126521434116) (lf 141304224719085) (lf 1117010368419266646)) (node (node (lf 11745419427) (lf 127554355527716) (lf 11745419427) (lf 11745419427)) (lf 14832853147) (lf 3162395) (lf 1117009263874179100)) (node (lf 132504104607919) (lf 1071984270166999238) (lf 3391869) (lf 1080990369707769956))) (node (node (node (lf 954862087250813074) (lf 8117306060842591354894) (lf 954862087250813074) (lf 954862087250813074)) (lf 4362592287) (lf 8121131109) (lf 1135014320159031342)) (node (node (lf 105014166282383) (lf 8117414153830718210074) (lf 105014166282383) (lf 105014166282383)) (lf 1695949) (lf 141304358887647) (lf 1135033563021803622)) (node (node (lf 1417261) (lf 129754989428796) (lf 1417261) (lf 1417261)) (lf 1135028616763703500) (lf 3359035) (lf 1144052852273938460)) (node (lf 516153) (lf 15638257865) (lf 900827138058944536) (lf 6493920523659648335884))))) (node (node (node (node (node (lf 1597587) (lf 8707529812508821061644) (lf 1597587) (lf 1597587)) (lf 1515687) (lf 136905372803273) (lf 1135014318682636312)) (node (node (lf 5838725143) (lf 122055320911886) (lf 5838725143) (lf 5838725143)) (lf 4228243487) (lf 8389566517) (lf 954870335466537012)) (node (node (lf 8191210140627843104918) (lf 129752707727386) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1695939) (lf 2105473) (lf 1135043458626453624)) (node (node (lf 59926672416781) (lf 1933420) (lf 59926672416781) (lf 59926672416781)) (lf 69825498701855) (lf 3350935) (lf 8264979101420431556638))) (node (node (node (lf 106507) (lf 6493992581253686394892) (lf 106507) (lf 106507)) (lf 12953526425) (lf 139104396091621) (lf 16107724828)) (node (node (lf 828750302635278484) (lf 8560280120191559106574) (lf 828750302635278484) (lf 828750302635278484)) (lf 96718788228421268288241696) (lf 1693423836756607032) (lf 954870336271843392)) (node (node (lf 6510092321) (lf 129753110380576) (lf 6510092321) (lf 6510092321)) (lf 16040714383) (lf 141304358904033) (lf 1116987273641295900)) (node (node (lf 1062952877965025420) (lf 129754184122416) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 141302345490653) (lf 3490135) (lf 9298113870836938735660))) (node (node (node (lf 7600842271574514024582) (lf 8707655913298387664908) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 68723839311931) (lf 8855513644349823500462) (lf 1116999920575774750)) (node (node (lf 33537051025421) (lf 90169885884436) (lf 33537051025421) (lf 33537051025421)) (lf 141300197630113) (lf 2072701) (lf 1135017070347386952)) (node (node (lf 12148121765) (lf 108862657576996) (lf 12148121765) (lf 12148121765)) (lf 1540282755446259734) (lf 9482770504547611443392) (lf 954873077803057180)) (node (node (lf 1071961176731410574) (lf 129757942218856) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1099008067021611234) (lf 3482023) (lf 9298167929425630068808))) (node (node (node (lf 29139004497941) (lf 6936669404126758780942) (lf 29139004497941) (lf 29139004497941)) (lf 139100906021037) (lf 1153054011731837104) (lf 878300895061114926)) (node (node (lf 18144022454287) (lf 87971265249306) (lf 18144022454287) (lf 18144022454287)) (lf 8486430125394151096454) (lf 139104664395965) (lf 131956429316192)) (node (node (lf 1450151) (lf 103365904662576) (lf 1450151) (lf 1450151)) (lf 53332555767837) (lf 3375413) (lf 131956428505116)) (node (lf 1482805) (lf 1908841) (lf 3408255) (lf 6051171644292049518604)))) (node (node (node (node (lf 172037) (lf 6936669403027247153164) (lf 172037) (lf 172037)) (lf 104465954029718) (lf 9150666052579048063176) (lf 107213926793244)) (node (node (lf 14429642899) (lf 8560081961807954444302) (lf 14429642899) (lf 14429642899)) (lf 12953575599) (lf 16980582645) (lf 1135014320561684532)) (node (node (lf 1318945) (lf 7305649331493499338784) (lf 1318945) (lf 1318945)) (lf 1925315) (lf 70927023808609) (lf 963857187447488540)) (node (node (lf 59927477723149) (lf 129757136912476) (lf 59927477723149) (lf 59927477723149)) (lf 140202833862815) (lf 3547567) (lf 9298167906335885885470))) (node (node (node (lf 1269899) (lf 8560027917512914272268) (lf 1269899) (lf 1269899)) (lf 16711622809) (lf 9298240007368016167116) (lf 139651063988252)) (node (node (lf 837756402512576650) (lf 9445804900524521013262) (lf 837756402512576650) (lf 837756402512576650)) (lf 106115691421873) (lf 136905574121656) (lf 1035935129564659776)) (node (node (lf 123708011454617) (lf 8117414157129253093408) (lf 123708011454617) (lf 123708011454617)) (lf 14430150867) (lf 141304224751841) (lf 954858784151683100)) (node (node (lf 61026184060967) (lf 8781695110963702595632) (lf 61026184060967) (lf 61026184060967)) (lf 140752589652128) (lf 3318163) (lf 9298167914032467279916))) (node (node (node (lf 3288604687) (lf 8117459182130410602508) (lf 3288604687) (lf 3288604687)) (lf 68723570860061) (lf 141303419363565) (lf 878300894926897196)) (node (node (lf 33537319477269) (lf 96766955749396) (lf 33537319477269) (lf 33537319477269)) (lf 9445602264933595480224) (lf 114852675792889672658288700) (lf 1035944475614822484)) (node (node (lf 1026919682631049378) (lf 129753378816036) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 122060220711062) (lf 3547567) (lf 131954817695772)) (node (lf 3288719405) (lf 1099008067021611172) (lf 3424633) (lf 8412724220483030745172))) (node (node (node (lf 83418980732527781374738436) (lf 6936696425724523053070) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 139100905971885) (lf 2007267) (lf 954870335063883822)) (node (node (lf 86440483642843358226989070) (lf 8117288053041151606810) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 7047028807) (lf 9335178535360133824700) (lf 1035953271707844708)) (node (node (lf 15637815461) (lf 129754184122416) (lf 15637815461) (lf 15637815461)) (lf 12839492374438441861148) (lf 3506485) (lf 131956696973340)) (node (lf 11363716797751741415444) (lf 66527500738633) (lf 107212584484888) (lf 78074720927756)))) (node (node (node (node (lf 1368199) (lf 6051252709085342334988) (lf 1368199) (lf 1368199)) (lf 4362543129) (lf 16846266603) (lf 107215269134364)) (node (node (lf 1253401) (lf 8117414147233648443406) (lf 1253401) (lf 1253401)) (lf 12819325087) (lf 16980549861) (lf 954870335869190202)) (node (node (lf 4362346527) (lf 8707601881097975398432) (lf 4362346527) (lf 4362346527)) (lf 15906611405) (lf 70926889590849) (lf 1144001175226662940)) (node (node (lf 103915728511117) (lf 130857453863016) (lf 103915728511117) (lf 103915728511117)) (lf 9371954918371161129118) (lf 3260741) (lf 8265042159511796252716))) (node (node (node (lf 11543879818) (lf 1146892) (lf 11543879818) (lf 11543879818)) (lf 104466222637210) (lf 9298226494919463764140) (lf 878304192522305566)) (node (node (lf 8043618172539877081226) (lf 7305604288900155785236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 141300197744817) (lf 8389615675) (lf 1144021520621748288)) (node (node (lf 1008911880453079192) (lf 122056528871456) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 6241820693) (lf 141304224555201) (lf 1135002771930857500)) (node (node (lf 105015240155279) (lf 129755660517446) (lf 105015240155279) (lf 105015240155279)) (lf 1876069) (lf 3408231) (lf 9150620983040286703660))) (node (node (node (lf 270349) (lf 8707908114877520871436) (lf 270349) (lf 270349)) (lf 68723839311901) (lf 141303419363505) (lf 954870334929666092)) (node (node (lf 51131384602653) (lf 108861583835156) (lf 51131384602653) (lf 51131384602653)) (lf 1728707) (lf 141304224768189) (lf 1144030866671910996)) (node (node (lf 1433767) (lf 8117360116132747804708) (lf 1433767) (lf 1433767)) (lf 14967087323) (lf 3375385) (lf 1026937269984591900)) (node (lf 106114751783085) (lf 13208364209916567371814) (lf 3187075) (lf 9372081013107238862932))) (node (node (node (lf 117110136316053) (lf 90169483231246) (lf 117110136316053) (lf 117110136316053)) (lf 1564735) (lf 137455329886418) (lf 1035935128356700206)) (node (node (lf 122606352326811) (lf 103364428267546) (lf 122606352326811) (lf 122606352326811)) (lf 876623) (lf 14093889002893577273406) (lf 1144039662764933220)) (node (node (lf 1908913) (lf 120958896275516) (lf 1908913) (lf 1908913)) (lf 1008927827197329612) (lf 3473719) (lf 138554572242972)) (node (lf 1098981675520925860) (lf 16175145191) (lf 878300893584719896) (lf 5903624713299868942348)))) (node (node (node (node (lf 13355835527) (lf 8117288045344570212364) (lf 13355835527) (lf 13355835527)) (lf 1515701) (lf 1639370194860933164) (lf 117660831105052)) (node (node (lf 1261038684137005078) (lf 120955809267726) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 17114325151) (lf 16443547829) (lf 1116999922454822970)) (node (node (lf 6509830173) (lf 1310752) (lf 6509830173) (lf 6509830173)) (lf 909391) (lf 141304359002337) (lf 954857684640038940)) (node (node (lf 130304812884109) (lf 8117459201921619902512) (lf 130304812884109) (lf 130304812884109)) (lf 8657838175) (lf 3211601) (lf 9150485875051465343020))) (node (node (node (lf 783713206178758790) (lf 130851279847436) (lf 783713206178758790) (lf 783713206178758790)) (lf 1548349) (lf 140203907735783) (lf 963877533244899358)) (node (node (lf 51129505521691) (lf 6051252713483388846100) (lf 51129505521691) (lf 51129505521691)) (lf 141300197728433) (lf 17114816731) (lf 1026930679290298440)) (node (node (lf 1351717) (lf 8707854082677108604960) (lf 1351717) (lf 1351717)) (lf 134154714497172) (lf 141303419248833) (lf 1008908577555300380)) (node (node (lf 131404458745999) (lf 122060555403356) (lf 131404458745999) (lf 131404458745999)) (lf 107598678076773038304280612) (lf 3309929) (lf 1080989267377553466))) (node (node (node (lf 10134659219) (lf 6936642382528994508814) (lf 10134659219) (lf 10134659219)) (lf 106115557187765) (lf 141303419314353) (lf 131954482970668)) (node (node (lf 51131384569869) (lf 129752305074196) (lf 51131384569869) (lf 51131384569869)) (lf 178127595175940) (lf 141304224719069) (lf 1135024766928781398)) (node (node (lf 15503515811) (lf 129753378816036) (lf 15503515811) (lf 15503515811)) (lf 14967070875) (lf 3490077) (lf 1135023662652096540)) (node (lf 12953460909) (lf 1071984270166999206) (lf 3416479) (lf 1117024664285020260))) (node (node (node (lf 116560313360530) (lf 8560027918612425900046) (lf 116560313360530) (lf 116560313360530)) (lf 8523358271) (lf 8121131093) (lf 1144021519413788718)) (node (node (lf 122606352326799) (lf 8560136011600552755226) (lf 122606352326799) (lf 122606352326799)) (lf 1679555) (lf 1153061709118554302) (lf 1144040762276560998)) (node (node (lf 26941055082509) (lf 130854501072956) (lf 26941055082509) (lf 26941055082509)) (lf 1135030266232471756) (lf 3391803) (lf 7379472335485979164702)) (node (lf 516119) (lf 132506789388489) (lf 954870333587488792) (lf 6936642381429482881036))))))
set_option maxRecDepth 524288 in
private def p16625 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17c2ee4a4f8636152a45ac8b5149d066e18d819a94f7004c20b443988fa128a218c431060610e20aec00b02ba083a144c28909e929e61f489ca837f06fc07e804493db1204254401f803e27b253bc4b509e929d628e829d0882071a1a1c46d08e20e2c1a14a73887e140a538c06b01350a9e28b8219094e28241534a6f89761402524c39d0655105619984148ba317442f24297852e2922192c18d12f903fe19280ff008129b607b813487b70f6c1074a6b86be042a0a6c49f02990b8600883bd05c105360a681f685cb0c8c00c82e494d308542524a678772010a532c4c114c70a6427f45d1852e02d216ec00f05b9066e0cd803a8af705a42bd42e585ca17441734a61844207e2261c06101690c5618a80b5098608e2511c3270081287e14c84c1047116de24a85b6937f01e4250807a8bbf03fc19289be882f0c9c2ef4415882e105423b4a1980f201ec25081f68b6f088c256457f81ea011a1dfc5b70afe0efa508c295149127b619189e893cf0eec16f42dd866e0b7200dc0410036083a4ecc45b0795029605289d88327064c01b40ab80ba03140554319863200ea4e6c001004922d617e854a8b0b16142f647cd866e0b82050c0a10bb902b61aa805d0159179603080b08bbf06ec4f445dd82ce05d410745d78646007c02045d18026279a2d9c4811169156e060855a8b6312844f640ad805202b22c7c3e90f9902ae01480aa806b09e44e64027804e00d22c2c58f0b0915d62e885748b4f16c42d3455f8b62157a2cec5df0bb915fe2ef85b28af3177c2bf45618bca158217dc5d70b3a0bea101c579040515de2bb82028aeb15d410145738ae6080a4e8c54b060202c2198c53b1421023e198808e845b08b4511448b8a522862059c02f016502be01780ae816b00bc05a40b7805e02da174c2d505d100fe016803e808f00b402340b1805e02c2199c2d7066500de015803687bf122c4e842e585aa0b92020c02d008100ee015803a803b0c9c00e435b8a5a287a1acc40307bd06f61ad8358802f005400b820e80870b7c2e0841e803b00b400e81bd0085297e10e822700f1292e10f807886b30d6423b457b82f2083a2a3c2030b1e15ea2a2c5451496151a52ec225059123ae475881b101e02fc42548eb91d602ec06a88fc91d724bc06488ea94b7061c41a486b90d6032c06e885a90d72184061886a8b8b1aac35b850f0d6516b62d685c50b2d12fe25f85009013202406980bd01ae204a404ca5b01be032c4044a5b903e031c47745b98ba216e252cc1350266089c1654a578a7e1c922b1c5b10ac5295618c854a8b5716ac2cf4a5382ae070a528c093069915762ae85d70b2116962e885a4949f004c4f44045805a0112526c0070629292e24784ee949312f411c45d985b211da2c3c0a30049154e2c385528b5717642d54a4793ca0dba4dfc02d0026010201cc319005a00e24b2c3b9077625921f8c3f105bd135e26b84e108ed170e15c82c5041d16be4df83a5126d15c607c80fd041d0d2e2d785c2811f023c1a54265853215c20a2c26503f207dc11b814500c2002a522c5930b3d290e14b823694830a4c1654a11880e15922f1ca110bc528fe11789e0946f102451b4a3d852614a41684a3b815208ca51cc5e50bc528de11684aa946b083416845938bb2164a519c40d13e90cbe197834c8ad717442b5457d8bca15f2518c3f7145d268617689a0945f056c1f04a2d806602a43fa4a25851e2892515c10903d928a60338a278ab207b2512c15703b20702511c403095528860e7883289d7125c21384ea916b085445a41cb853a11040ab81ca943f08b42478409095528762048a0094370a742234a19844a0a4c0f282ca942f102c01245a388fe0cb42548a110b45285613d82a28ba70374409409d8ba60272509c26b043a126c0fc4a118bca172a507c4c10479283640c8839017e202a505c06d06ce02a445d4a098b16173e2e885ce940f027c2e9c54d0ba5281622081c4940708740fc48b5895207ac084c5690b990416082820d0211171e06288088b1b22d406488d28a9f153c2c645bb8b8e16ea500c495044612aa2acc09b0ab215a62ef85688ae3130428045518aa215c410145b58bca16d24ffc48f095522c606a88b093fb127c0fd49fb8ab61fdc05f88028ab7032405d88c28a9b15342ad49f9898211da4a1c94312de0634419418f831e259a4f7c281096e08c22aac5e50b45071e25d84fe838b071410581c689e317142aa44ed89e211b427645c9865e0d2a1efc49113dd0f3e24c84ee8793057c1da83de85a70f2423783ce859f0b4c10282ce8b7f12741e3454b805600e21f8c59907e2152c2df45c18b8216562e4859493ef082c1654565845212c20d8c1b1040615942e8857485cf0b5417349f5845a12c21a1c34b041a140219ec33d08e20d0a4f9c46d08ea0cea4f8c08d13a90f8e0ad83e293df08b425749ed80ee0cfa4f5c22f096127a6016804293cf00b40208043004a024c14d822b13a927962e285ac93c70ef400882de93c3123c25649df845605ea4eec22705a1276e10185670bca15c24ebc29f0976275a4ecc0a1041d12162eb855c868b0d9424284ce865b0cb41a249d7871e147c28049d582b6083a11dc299098208ea221c44313a705841f247cd87d61f324e8c211028209440f549cf81160d2a4e6c21104820a924e5c3b107ad) (q (ReplayFast.packedGroup 6 0xdb4072813700dd009e026802711150c5e188837c85ef05b402f42e5809a257216fc4e9062d06d602b81b483730a4c22441b5809a21ba0d9c1b50371009e0b6805702ee0bdc0098a7b05ca010c006891505be247c2cc859b0b2a24641a585530b4206cc0138423083e27a4263839b06d20bf4184837b12810b960b682e48377015c0dd42f780ae0bda0dcc1b9041d0bde02181bb809a21b20d9c1bb1251023e29785b680872a7c0bb89b1153e004c54a816d153e0b940478a7b02ee0bdc16381b3002606dc006804312c60b7c2cc85950696168420f839b11350b960bb8a9f14f606344a883c905c90bde006899b073e0bdc4cc439f831a254a17bc41114cd010e208800d129e010a172c94705ca2532047c1770a0e2a7c20c89b111ae252453d8461011e0bd40b682d312c61f22047ca9f14f6177c0bb800d0bae03e4047896305be010c2ca82f70b420e7c4c94949953e05dc4d88507083229ec230816d129126c617889ab8792240246bc16d02ee141c20c843b08c210440068949123e299c46b494988320b4c54f818d07920bd44a487c892a306344a843d7877a0f5a4d4c2ed1365261610583e4873f0e7c1954963877a0ee44b140738b2e13c4039495d82ee22224a7c3bd12930ee44a6441f883e0bdc1954423877a108c4f1490185da26d246bc3bd12b9228e17888a29137029409c45a98272022409a43db85da226a0b8c0a30271007600e8968811f004c0b885df011d0b961dc800d05de0fc20dfc33706a629fa01cc21d041d007602c801c805305fc4a7401d87b620dc0df82ed0bbe007417589d100722524009858705ca26cc4d889b91202235c1ce80290b520db24a4c2eb05ca26da00ec2eb003915c64f183bd031615c21b6c355066e03141b641bf87b620dc4c384210bbe06fc4c2442194aa260a0dfc3230b3e164c4f182dd119a10844a4401d802600740df80a50049267e4d4899f07a626aa2b8c4cb08450c8e18e8a4885d314840e340fd94c207e424d8378811f00b416a8323003e175c07e857102ba058404782e895cf055c0bd45c1851e0b2a210c013014605940b88ae70ae2175a1ebc2df0b82108217dc53f059d00a601482fa877f0ec41df83d695d70b5417a42fb86aa0bea574c2ff0a95108e2cc834b08452b9e0128ae582e60bd248ac3bd07722452522ca4513c52b8e1298ab495c30ef448f4adf85fe00ea56ec17102ca083a56dc089041d2b661e987ca92ff05f401b491f8822010a1edc96900b6247a179c2f302f20f6c1734933852a070a497c05b126523be1a58420918308cc2bc857291630d74261455b8ab622c406680db11dd22c62ad88b111751096180831108690c5e18b8431084a10da2aec55d01be036c460455d925e03644614189831225420dbc1b701fa00fa055c2dd0aba02aa417c2bd058e26020c4c18912fd0f260ba8177003e06dc0d985d706460b5453d8013159e0ba41e4882e95af0e941d0898a95ab0c4421b4ad3869a0e62185c2fd061610da568c49f03ed006e2b8801a959f024c107482f802600b441785dc9587125c1e54ab5842a2b0a0c1c23f0305063e0c3818e8f9b003c3e64aad842a2ad24f6c27f155924161428904864f08544f641bf864e06fa559c26b15652b362978a3e94d30884534432f81160cba116c49104592b2e24f83c69437286c2224ac986ba0df2522ca4506550286050802486bf03dc1af80b0958f08bc25643f187a60fc2562c0750015176616b85d894230e3c280426784ce28422c2c285097208c42c284f495872ad4084831e95830c6c01d4abf80c202ba55ec08b014d2aee25b84ce91d7120c55d4809901223aa530c4a100ee298255dc41b096e09342664937850a24da55cc08501352ade24381ec88d3285c23449f5881227d255ac48103d52ace10e8ab1893607da4f0c53104522782192c945064a20d2545c48115152abe25b82328a070a742814aad8a1a2aae25a84f69553129c2678aa78b3a1732552c45909590a9e23d82a6920b12e427b40eb81d62412551c21f093e052c0fd493789720e1c27b44af892a12ba111c22303f112be11184ae9207088c24a81f69143228447680c91269228605d80d5120503b6076887101d22282076c0ed01ce24da550c02b106e00b454fc04d11092a76062881095370b5416b8a86948308a42928a4093a303d44e8854b00020bf40204297852e15ea54cc4e708ed2a5e187844a83eb08840fa4137812e0e6c09b4a9582ea059c2b8803e9527065c01b43c1878a0f0423b4a9185820af42344a4d8506151a11ac02f06c208d4526419f8636067c01d4425862e0c44212837c951f0a3c0e14a71842629c2546c08706592a2e10a84a69513089c1664a8781160d32526ca4d016907be08481ee915711fc2534881871e0a7c281487f915621fc1dc888091570eec1de88aa92df086c04185748307060c0c7896e936f0bb44db4a85810e168a534c07714d12a0e17189b49503054c0d84a69894207ea448c0530fc5215e42b884700a61fca42bc059009a2242417c08d001520a641783bd10ad0dfe0c38181030a20a218fc48114d10bee208831f05f50de61bc830106fd0a5e048808900490406012815713bd03ee05a8297016102b608080fb0bb901c6056807104920dc253fc4cb06e102ae1aa80aa94fb16b41b8405f81460ad415e82c31432) (ReplayFast.packedGroup 6 0x26040d3870f0e760b6c0118424817b215c2cd886311321e0c45340bb80720a440178221017a04bc05d8abf014d03662c78760817702f409780d90606152c05d40d98442017c05e812f059e14fc29b80bb01b200dc0a680db14aa15fa06dc31b085d036605e812f017600dc02f81470832068a063c2fd07c502f601c8291005e036406d8abf07f602ee05d87b3017a031c40c47b39016034c47340bb906a23dc05d891a8aff15fc4be80d7019623ca3c3cad712691e163c2836706d21f423c2c7cf06d61f6a2bfc97d127e02f448443fb805e00e414880db157e017c06c879d14c229542a5803705fa011415683fb0afe037c065886500a623a22bfc113023e1e2c1b5878e87f703f4089811f0f0e1e3c12783fb12cd03f6495805310e5037e4b3805310dd036e2e980d980720a443ce805f005e028c07e80d90a960bf418080450166031606280db01be0fee029889681bf014c43540db92ce234406188fa818b0314029896701ba032c45940c590d6217c062886681b303f41fd80af01660004184857f01b21ecc06f80db0f0a259a3d9c7fb01ba20d206cc8390f66012c4b380d911a11ece43080d9112d1ec617e8301072d1e7614780388f13070451181c2820f04a41488106836f088403a81b6826f04a409b4779849a1c823adc77910b11d3e01e88848b37014443a804d10410fee07e80a0873f0bfc186837681430fec2cd80a101b60e7a2cdc3fb0b3512fe03a80a687930e641d6405f8046017a18bc53b140107de492883b009222220dac1b5097d017e0f2805e82bf0c0c18b405f82be00bc53081f70936127c0b681f500be22c452a83c90e9e1d6c16d876e8e771c7c39e824d0ebd0f261bc812f02ee0f22388c3891519017e0b681f500be1e240b681f503ee127c24a849b005e298438882b70bb91c4654481df052600dc38885d71302109439d870e8f1304bc2ee82b7075d14f625689e10a7a0de21e4c789079220523c4c78911fe034c4784789818e02ec498475385aa058c30d47478e8e1d4c1b287488e770b6c3ad41f7844205b40fb44258ea61cec126871c882b10d42128414826f0a4409b476d86fa0eba199c333098a11da3b1c427078d1c5e1498038826f04dc081471185220ad455f880882bf05b40af45e5849600cc41a458f8b1e1c5c3e545d38442029a237c0510fe506ee0dd881900a21fa21fdc3fb08de1fd4065880288df030c2e943fb81b202820dbc1f908e2018a0afcaa10bca00e414882b50e2205f411081f708de07d44818ad107ce07940af81b700460fec3b0c7c90fba0fb43ef43fb87f6163c38b874f02261e2238bc3ef0fc11c4611081f708de240c56881f507ce07940ef80230f3a057c3d9858f07de1eda0afc02107c20b540af8ac4826f04dc057470f8ee21d0412687228bcb082c2ee402f84420a3401787b103ed0efe1b583690d9902ae21e83be805f0884146802f01560b22017c1290fda0a3401785e5046d00be184830d060200ba1c2c70f070a1d841c4876c870b0e1c1c287628e1f1c4438783830e2d1fb6110828d03f21ec623682388f5722443fe47a9921e21823c2c04b10bd1e0e26580dd066e1d7a3c0c7210e520d9438f415582b20552118c57d046117264e68a4b0b9112fe40d80510fd90ab60a382ac82ab055400540ed82ae0722037c0c500dd03ae07688ed01d621a2046c265053e041408584bf011a02d209ec3b302790f5e4f183d70b2e0be452343d780220f5a1dac46d076911ce044838f020d0fee1dc83bb122d0ed623983cc86c30fec517415f82be0ed409e402f846e08e40308361005d063e129818e855b087c55842a982ae22d20fec2ad03fa0aa22e8c48114560c7a0c7c2a514120c7a06ac0d50f521e0c1c487b081ab03543c083830f0903561c283870f55033606a80cd11a5060e0c1818e871b01842e84231850a08c218ac093071900be0178314923f0e144bc45c9939a28640a3807885e70064179418f831e25f21c6c38d0b9101be007806e8053061c014491d8b6e01e248cc1570036070248ac441053a13fa487c04b11a124060bf818712c123f62c681c291af076c52948cf8536072245ac29b159d226e4d28337119d21b60ec82250b8120a641487b587720eec41847b38f661e641f687b4909b076c573482b82be0ed41f04779803e0b923bac1ed01c2157c2b747678452124429e84ac8bbf145c5714227825e089c55e45d78ef21dd428787668b37212c3ff80c5101d16364f4829b008108c625c82308adb124c2564553803e0072274c5bb0ad9136e24f847687c70c241be40fd844203f21a7c08b069d007e0b6801f116a075401b416b85da0bc44ac401f82d6007c415416b82d629ec4c4416b82d60f8a208c2ed05e226f21f1c41107c625fc23043e387c6261a230c01115c10e861d08a4488670b6417f830f086a2b0c21943f187760fc2208c01f106d0f8e00f819b833620da1e4c84d017a20821cfc0c111f902862c680c701be22ea00fc01f079202820dbcad1156210c2050c17705e9007e009801f036e028200fc17702da05ac53d801f07920f8c0ed8057124a0e7c48c8ad9121d007e0bb816d02d629ec00f8057124a24441cfc00d077624a41f8891c86db136c54c416b85e205dc4d5416385e2240209bca6b016902ae0b58163041d01be16e859713ca13c419b80ab00ba))) (q (ReplayFast.packedGroup 6 0x31c0fa802304be08fc110802f0f2e1c743c887950f421e7c25b84890a2a133c2f085db0b9e15f4251814307d21dfc3cd829113a900be000826904d601240fa825f00aa0b6c06387a30f4e1e4c3d28515090610e42e7871f0bc200ba02ac3ef05b61e92024c1f50046000412f826b00920564019874705b61d7c39e875d015e0fbc4758aa70871012602f804502ba00c402f804500020124081896b00aa061c49f82b115b9040e08189568093017c00082bd003e05b4489804910f907d624a8001044212bc25682b302d200e20dec1bd0f7a0d9c3dd41bd86d60da43dc41b7803a215a0b5c82710f20124486415d831a263a0acc78503e9031e3c08159018e1eba0acc36b06d21e8a081c90110aa060441640c786ce1e9a02fc0010442017c097816b02b2040c0f9853d018e14fc15980230277275420740c780be04bc0fd80c68207017c09785d2818f017c097800104be088406384c3014d031e000826b00be04bc0b5837d05fe06dc063822102760e9c0538075020606f4009815d008d06f6000805f025e09a418c81ba82070a440de810282bb0a3c0ae415f80a21f9a09dc00104d6017c097816b02b206dc063815f0442029c1d6852b056600040f9807504be09ac110813b05e60d3c199415980be04bc11084bf02b106f600f82d082b30884000826b00be04bc0b581b702b22a6c11381f10379056602f812f02b20a4c110852b0bba0b420acc00100be04bc110815903e6029a0acc00104d6017c097816b036e031c0af825f0442056409d829105660f240fdc357075900a6014894282770b6401c80170276002a0dec15500720abc0bd41b7860a0c4c1be4159837a0cca02fc00104d60de4534816500020564000826b02d60de2022c00104d609a402f81590862011429f816b05be0eba0b5c22100ee029a031c1f1014d013e027804b00aa21d2027c92d0092223a022c001033e0884135826900be1c5c0ac803905220a3c157816b00ee07c416f830b008a018c218817b009e00841fb802305ce0d3c118838513521d1a0b5c2210002017c05381598562029207ec80300b22342059c801153a2142055c2ff061e10da027c0fd009e015c421406386161ec456a839680bf017c0b28a6880bf0004135826908620794185820b02ae05644f48ac104420bec0ad82df0156017c0b2816900460b9c03182d1089e03f402d811f009e267c4ab83bb0fb1013e02a804f0fe1018e0b48165000209ac134822104be04a405181fb08e205ac18081b70166018a0b5c431086e104c548405f841615ec011800104d202ac560820b02b60004135826908620c5c16f822103ca0bec02f82c100b605ac19487510e9a0fa43a5416b8ed21d941f7874880bf0004135822105a2028c0b5875f00be1d5a0b5c89f10a2012c44d40ab800209a4110826b0862082c0f282fb02b60564185816900460b9c055816a85f704bc29f82d082d7058c3a340ab82b2056c000826b04d20c2c01182e702ae27a42188169062e05940f2820b02a2106411082fb05a228f429f878500b60eec0b580ab0f8e0dac3e142fb800209ac0978129046308c41b483670f1a1d3c3dd423184621ee43a7878a84630dac3c7874f0f7902ae1b483670faa1eec3e987d707d211f405541f58ee21d5c1b2876480bf1d74057875907d22662000c22100be000410582c9014605940fa41b7860a0bfc0aa4143850628ea05dc38705162aaa017c24f1575000601783e7095e00bc00081b70176017c1f3822102f60084011814b0286036c0fc83ef0c5618a400541f98c462a8400540db8c32186c005403f860e2a5a017c05f005e00e4148879d01b6170c1108ab103f2004c01f41f982e6016a06dc05f005e036c50940df825e14dc16740db81460b3a057c7550a2a1d72017c02f01be017c0a381a0805f037c05d803905221e7438b805f005e0fec1db823103f202bc17d84310eee1c9420d8183108d02be530873b09120edc1bc80af01b60d944b540db84421d143be80db0e520c243bd8495106625b40c18aa5086107e6017879d0176037c02f871707f608c418881cf03f10c26287831a83f30fec530802f0176037c02f87170f3a08c439d848900720a4413b870d03f20f8c184872105f61c92184c7290e5614241c3830884630edc530842508d61ca438f872b0e361c9c25b8509130208c42ed834506b911ae2c284310afe0bec235458592ce296c4be457f88b225ea235c9671302073c39c87350a1e1cc2212c967076e088424a81f914b625f4218853b095907e64818221092a07e4306860f0286008456243fb81761e7402f842512ce08841fd8733039e1c8a212c0bb005e1c3c11083fb82962b421f1c7430ef60934393435d94ae1c82188c72d0e6e093438c43098e521cac3938aab0bc6128a06fc05f149e00dc0a381a281b71dac38a83870ef902be39f87790ed5000601c8291005e000418880b2800300e4148802f00020c04059405b815e014c02d8874817b259c02d80de815f24b4028888e800302ec01c82910f3a1c5c02f802f14c2088455f80af016607d40fc8a1300020c241ae849f008e036c2a58173028e10dc235885708ca141c2e1843b017a0ee43a087730e1e161217dc12f05f50c6e25185e31209036e01780390522088455f81f9093e12545308a1301761c5c02f842f014e04bc15c85d70a96) (q (ReplayFast.packedGroup 6 0x1bb428486ea899f143c28a870a898b1c1c384850b0dd10366001830701b112fe147878885330a64507446f88de1c1c28d86ea895f1b44073c49901cd12ae384850d0e0d12a6006846f0a2e143444087088947003435a86b30a12145435b88810d55122618782ff0812100c21744858d62074433c4475861e0bfc21a8401015511c611286b088df145c28c86e888d7181428b85fa83bb089400481dd029e2132103c20713ed113e16c82d5145e1bfa218c2d905aa28bc357442585b20b5451786ee883b0e2c1a4441589761762209c6b307d21ab2207c3fb0d0a04f6108813c87ff21b4245803e87f71bd41f586c687ef19841f4865a87c30c3c1838371044a01cc225406387c2018c35f43e187d60f821dbc3b70ca90fc636286c70a121b220ffc1ff0cd50f8e24883ca87c30fa436241d7861e0bfc21a81d7074d0f2618782ff13fe12ac248842e87870bd436143b387661bf21dbc66107da19721d9c6fb0a2e1aba1d7c6a50d8a145c36343a78e061c0428b86b087331b9c38185150e010e1e382850d0e050e1617f82d905ae0db4564435d861a0c1c54d839882b7056c1f24247834600ea121c35d0486091c331435d8ca6093435a41fb8be6183c033864e81870f0c0fd400d85fe152c420838706ba030c4b982d5001a0e1400f875b02da0134457889d07e2220a1c2c38706ba030c4b98003082e009c183830f08a20b6416a816d145e0e12110c1d5088d066618782ff033208821c8c4a1067d0e1e061817712e50e1622381d508650d7616a82ed1375030e02c8ae91081017623f84a2801f030c007805c8413125c1e340d38c2e1a4c12786b4813b021410d809d094d033e1048a34819b0d7406680d301ae033c4014195879606541e34155845605521bcc06b06150dc611281e5147907761358535043a07742e0435d8aba03343fb80dd103d0a9e25e84ee83ff19f428b867a838f11ec15384a703fe281a068c51d038d03361ae80cd01a2212a1aec55d10350d5e4d3801f1149022e045808907310d562a68098869f11fc254434588f614542534333851e0764168431b8426019c243825b144d0c660428a70862f052416942ad8a9e0c4a137c26f05590c4e0e8827b05550c4611281df0591038655780e10abe160a118c8bb0182204a071c0e10182038a059c0b3018208c2078c0a901e10c2e1098ab686130dac45d430580da01a42fb401782a6005a179c4811451057628a836902b90b9e0418a4c85bf087413482ca855f0ffc17a4161888a058422440d181a2035c3ff400b90560f8416c800a830b104c2268444820f02240834029809e00a441e41838b0a060c0c28832809f00a4027428b887a26ba0aac15702a90306060828b009a007c434428b8182016447a4233808625f2118c8db019222e2102c209040a042a113c06d03d9088e03683670ee908860c6843483f706340ce80aa83eb08542e841f189320cea0dec4d309ba17620c6c4d909ca1762038c59713ca16641a580dd09960dc417c841c80bb01741aa833705ba16442cb848509e22794038418782a610f44e540f1850608cc07885630b05060605880a082ff12dc0a1415f82be20620b4c22500e5059e265842282bf249c0c6890a82bb086c23d8aa882b308a4255415585362b6a09ec48704a607aa09dc493158d0496092827f0a26026c27b8a390aad04de1c4828b0e222aac2d385ea82071254111410188fa12a200ac101002a15ea080c02502d20292073c37306750366096804080eb04fc0d1406387da1bca010c391053e024c280847506a1005e14380830aa1004e22384fe800300040518aa300250006000822100c6000401082b30026127c134826b04420364550801700e9036616c830f07960f3422c80ae80eb088400989fd00ea002c06c83b3093e0f2a06cc00100420acc2bd40c785ae0bfc1bd8340817f02fc3fb804d10b902fe02b80510fc5012626285d88043004c110814b1546008406380bf00ea00041358a6904d2004c24f8aa1009204f400540c78416059c16840bf83ca1004168820b02f502e64ec83cc815f0bfc21a83cc80e70a3c0ee82d080932a6c024405f907225ac0bf894a80ab0a4c280404985b20bfc20a83cc808b0a4c29282d08073003c3e6833700e500be2ad80551026200c05c881e805b03fc0e24013802629a40b280390002004c03b82210562029a009c02f000207c4016804504d200dc02480130aa611bc1de815e8093017c017800104d200dc0f8802d008a0124009405f814600ba024c823077a205a009c00104d601240ac812f005e09a401b802303e201d4016805f04be08840fa8013026e2afc40e8811017e1c4c07387ee805f088401780a680ab01542e387f680ab034405f87f4805f00bc0168045000209a41358221025e0af41588049006e031c0ac841b009e01541dc8173108901560e787fb041e0cdc0ab87ba809f250c0c0882480930004016805f04d200dc428402f805a017c022800104d209ac2e9812f005e031c01b8854805f0ac415e826904d600dc42a8807108e00e419b81cf02ae06f4397402d805e04bc11080a7005e04bc0fa802300be0004110807503e2004c1d782bf056614fc09d804f13aa0362009c02d003e004c1d782b30a7e04ec080817b13d20c1c0aa402f800209a40248023005e1e6419487ac805f0004134826b0092) (ReplayFast.packedGroup 6 0x9e457581ed0543000c0124049861e0c34146804884f300342798257020207b42958003142d07b616b85b08203095c38380310d6a0034279852b098a0b6416a868f042a120411281e514621bf413c83e70802102c37a83f10202172c2e685b50ad2061c33e828f10da0bec11f860703da019c3164279801a095c279852b05b20b5451886fd0e0e000c57583f107da0abc0124257801a095c13c81f3035a1d9c0cf42798e06142c3734257835a10242b241ad806207cc35886a7045a164435682db0d4900c6006803109e6143425583870b2207cc11686c70daa0b6c37a403180621c2c00681ad08de0a84383821904ae1bd413c83af074e0bbe16a840b05e909e6383800d05ae0b541f781010b9617542da855504f222043248a650d420bbc20e86de85df021c526800d05b20b540a883e50766054c17181ff068e0e042814279874e10ec220843f03fe0ecc0a989ca82030fbc0804257801a0a840d680310e1611bc383821904ae00341d382d905aa28c41d9827902a615740ff42798e0e00341d783a705b20b5451883b3080209e41f682af85aa2a6c17742798e0e00341d783a705b20b5451883b307da100430382790daa0d3c2ea82af05df2a0c36f42af85aa0e2c01082650c920b9c350427988020b6416b849d0b7e27e41e584290d4204fc0a582430b661a3a12bc1ad001a0a841d382d5055d06b611680310dea07cc36a82db035907ce16b80070a7906b651986c6833f06440cf41058d921bdc16d86d6806300c408289f50c4d067e51986c2833b19d416d866e8237190c16d863c822b0b6416a8a310d81041600685170c5503ce02081c4819302cc21f84410766054c0ff40b382a200341d382d905aa0f941d9815303fe0a7446b40778ab60412018c00d0a2e0a840038257006201940ce83a708de12ac331807700f218144df807b03e6046c34f82790192191c14f838f14e602ca064c2d7015203841b1833a80ef00340ce846f0956198c15083a700ca095c28b82d50186191c08a819f04fa01dc197868d01921b741088ab70d3e021c2b38569098209942a885610b1224541c080f3054606b40ff419f822a019412b800700fe1b4c0f9836b0d3e09e405480e0833b001c0ce813b0b6e01fa0cec007123902ce1d980b3001a11bc255866305420e9c03282570a2e0b6416b8363067227e434f8279019201dc302821702360384054864709520c5422086dd03fe02140a98355040503260328257000e1a3403c8211156e159c2be817f0c8e030e14f812b08e502ce00684ab08de0a841d3851705ae0cec4f984a10686245434686dd03fe084455b827b02a6159c2a880870c8e029e14f8a108063003428b82a1061a0bfc16a80b30062029c1be86d301860dac46c88e305de0bd41d740a7801a145c19e80a707221a32053c00d08de12ac15083a704ae145c16c82d705aa084455b8567019211ac19786dd067e11b448a81ff04f628c411583b3014e054c2a840c984ae084455b856f0a9a003428b846f09560b5c08d833f06862ae436e40c3801a11bc255866305420e9c12b8517061a0bfc1be86d306d6234c5748803005e032446480c311ca010c468804b0ab62182064c00d05420e9c06488e508b603f2064c13f001a0a8420c83bd0b8500c60598031019210342e8833d05fe067435c836b0a96200a0cec22d0812064637882db0da1032601880b30b6e174419e8257001a0b54519819105e2238c46a88050992067c2084031816616dc2e8833d05aa00c406488d911c60bbc519819184ae003428c86bd0d0a1ae436489eb04222adc2bd85fd0ade1aec08d854d0631032616a83bf06d6032436886d70b22198c35c88b705de22f2018c0b30b6e174419e825705aa00c41df836b01921b4436b83f5080e198c2bd86cf0d7222dc17186ca8063174415088d304ea0644018811d118500c6244803111ca010c0d24191833a0644468804b003a2182059c4d10b6e003417f846f0956198c1c8854b01650e4618682ff05ae0e42268c257001a145c150830d05fe0b6416b82d50e260d8c1bd837d0ba20e9c255868d0422121c033846b065e1b7419f846d093a245437981ff04f628c411583b302a6029c2a885470ace176c2de813d077a0eec26889cb096e10ec531869e814f020404380a70256191a389c00d0e260cf44fa87108e27145c346806d067a1b4a182c3050d0e019c2ff47118da201b4345470f8b8e1ac2386c07f027601e22e8c30d05fe0b5c1be8493067d17162e885c48dff198c14c41f385b20b5c11d81f313f1198e1868007016a133c05844ab8956145c288870a87230e441be462989320b5c19d461995361aa21afc35f04c9183631a806d0c7917ae36b806d0d21178e16c8aca8aff00242bf45e183c206922ebc6e70ba7146c38045d18ba21bb428886e88ba3146c28987088b8f1c1428986e68b870e9c2cd86f50a2e1bca2cdc40105a5165e371851b0de5164616a840705e9163e1ba8585892628da2bfc22d029d15ee16b82d50839157614e844111ad156e0018307008227a422088808a7b04ec2db849300f20cfa295c7010e0a1424381451d8a1e1c02278c49905ae0cfa063c30d0926031a277c00d000e01e403f812f02760e620dcc30f060e0a3c0dc44e58052197a26cc0a90222239a267c38f04c9106e32f86f108361c0a262c4c5099e)))) (q (q (ReplayFast.packedGroup 6 0x202045c6650d2209641924081861a001c05a80a7064a0284307401780e6003418680070116145400b8081056a0af404c809f073218040f1812915be196431080b1046e179434c409f857a0c34003812d025e2ba405885ef0c0618240f1809b0be617942fc4099801a005c040809f0132038c07080b301061912071c0070006025c15a82c302a20794295820f0af60252070c08b0436005c04082bd001a027c05983990a561914331823b0c4e1a7405484b7049e0a0c46040b3802e079404040a7814e183c1278650814f09741268614813f04b404c4081802e0034045851500e600c416c8003074e1adc35580e10bf6086c04f86930166128c14f838f014e10ec220843f08aa114420b8663021a11b40ff83b3078e020414081530d5a15dc2dd8a78816700c4045800d0a2a1aac07085fb013e1a4c10d80730d6e005c0e6863901060a0c07180b305060e9c4b7858103c2076c12189ef03fd038e1d3843b088210fc0ff83b3007a2a0204fc07300621adc00683a7021e130453284cf122a10fc31c81ff0766020c1438153013d0386006808b0a2a00c435580730d6e043c09586630532032200bc00d011614540398031002e1adc35586ff01c1027e10d809e81c3003404585150062005c35580730d6e0e9c08782d50d26038425180210256110421f86a90bf607fc1d9808504360a040a9809f8406153404f40e1802e022c08780c9800e0c3405b80310c721a4c25b861701a6050c05485810b0615ac2af80e306c60dac35380c90bf607b4341833d042a019455b40c9850601cc01886b7001a0e9c064896e802f00340458515002e03843108073025a04bc305862f0c4e18542f7828302fe03bc10d8083087610fc3088625007a054c17381b10b7a073c53c860f0c461004214831681c301cc18680070c4204b4058809b0c5d005e006808b0a2a01cc1868007002e095c07084c50d12096c13c80b101350386146830d000e04b405880e1025e095c09680d903ae043c12f81010c95097e097800704ae01e406c82ff0a9603bc32f868b0c0600cc03387aa82031994304825d0436020c0804257851a087412f82ca8203182434880670201075e003830d01620a3417f854b04ae08f426086650c9619fc01e81d684af0a34070c261046d005e17f854b001a022c28a807301c21a6434e86a3025a04bc06c82930c6e17e410d80ef0cd200f40bf843f0d36075c32882df0d02096c03380170ace0c2a0ebc033039e1faa0bfc12f000611a2077c29301b2110407640e1800e0c3405a80e1049e022c0878073001a000c0eb84c5025a04bc3258609050602a40bf821b0106160c2bc85730ac60544077803d097e19fa0ebc24f001a022c28a8003060e0a4c16f81d707321a2413c804104ae28143394279842a043c16a81290042180436c808505e5095e17f854b0c8204cc051823283af093c17f854b021e0b5c00382d5025a04bc06c8079144a075c11986350be20854033830b0ade153455c841d0c7d08ce054803d0fca030442d41d7800e01e431985f50cce02a403387f510b6012c45940e1849e00340458515021e01cc00180e10cb21994096812f052618c42f98283015205fc10d80830b02160c2ba856302a203bc3c4803d0c990386003830d016a003403980e10466075a070c2ff0a9600cc51084c501c219fa119c2ff0a9600cc510800d0116145412b827901b208cc05480530fc909e62ae867284af0bfc2a5800d01161454186880d015208cc1bd8673108624544f983be846704b406c8a050c65075e17f854b006628841cc867901c30364512408b80e600c435987090526022c07082df0cc22b7c3158701005b000c0198a210cf61104016850281c300c435982bd00e61c24006862b15d203841cc812d01b2198c323823b0d3e02a41278867101e00f411981d70cf10386574862b03c6198450f85e50d3d02660f2839881171a3401886b300e61c2400682790732022c11f848a811700c4359868d04f20264070860501160c2a070c6e900621acc0398709021e0c3417f80070252191c058862b06f6152c1b4809b0d3e0a0c054823100ca038204dc293141d026601886b300e61c24149830d000e159c2be80990c0a04a432380b10c5605fc507869e813301cc38482d50132020c042864700421b7204cc56f0a9a1a34109810f0132022e033862a80e700c400684f304ae1314295808b0a121acc039868d013609e6087812d025e191c302862b02d3020c18d41018ab22ada04dc1e501360a34074c22505a1026e0068509013605a433d409b801a142434f81e50d1a092414284b5061a0b6400382d513de15e42f3822505a20a4432380b714620f8437d843d125213e407488f880e7095c018800d0116142435984f30a56131410e809b00e603c400685090d3e0bfc08082690076000c18381bb93d206ea080c62b059e078c57485e50cc103c610e828d04be0b3204dc00d0a120c34003810f025a04bc32380b10c0a18ac041809b0d3e0a3412f8236813712d416b82d5049e03c41c0838906921b72045c00d04ae13cc2628031061a0bfc00386b50e0e040413c86d50116181c10d82af021e04b42a5864901620df4316807b010601a4050809b047e097c2ab86a10afa12e40a142af801a095c27984c504f20c3417f876c81170c34183812f0002022c1d642798202) (q (ReplayFast.packedGroup 6 0x7404581c50cf9022e0e8831300a221e2009c01303ca00c422f816d00260794018845d05fe078401d81db060e000c4f4808b0b36027c17580271075027e17f803b05aa058c35f8027105100c601880170d69022e17f801303c200ec0ed8307000627a40f282d515d6022c04f859b08ba00340b183ae813f0c3c17f809e81170c3c17f808b013f10dc04dc2d50136058c35f409b8f6a013443f401385aa0b6400983e7145e0c3c17f83070df2026c3808099085e1bc41f583b9077605b400f895b004e0f4c4188965044200ea04cc30f05fe0b6404584910292026204dc703002e141c16a82d900260f9c51786f9061e0bfc1f683e90d861bc40b6802305a60f2c3018435093e086c0ef868b0d62094c09081c6813310d41e3401382ee0c3c17f8013085e265400986f102da253a009c30f05fe0b6418382d50132141c018801700e61ad438581df03b20a4c21a8013145e0f1c223846d09fd004e187830702de0fcc1da801281330d6438081770e06073416c809903be07540ca86b10cf2127c04d40998e060c3c17f84350cbe0b4c2f1813f01321a2a04dc68b04f608640c7409984b22ad204ac2d908f2120c23d83cd0de5023600b85070d8a1a54342824903e9022e16c83e2810703740df404985260122040c5270ab501562468226808f142c05d404585260ba200bc4c7002d008616c82d506c1005e0108017001a0114023839906e21312023c08100aa011c03bc00305aa285c17a40558042005c03980030e0a015403b868b01e21a74313866315d2020c30184d90c8a22041c784170119020e18682ff03da030c1be8645114202a4408407780ee180c040c023008d01de03b8215008e01cc38280550042005c1498081059a066411f80830ad2173419383e705d6007c574802702da214c0ef82d30835020e55b80670c4d0206039870500aa008410e82bb0d1625d41248a1f0d3901de0228700808f011c361805505aa05dc0b14055804201cc3828293002e00c423882d0808f008400b8073061a0b5c0018307000e0b5411281e506e20ccc06782d105220a343258047016e2b4c0754045946601540f9802100e601143b38104808b005c0108229008a000c012817713d501560108229002e01cc4fa8705008a0154249817702b101564fa80550d8608b40c84055802e0084114807313ea1c140228293061e0c3416b830705aa01dc2b28a87095a0fe4236805509fe0e542238089036501de01082290ada27d403b868b081a280203bc9f5061a0bfc1ba86e703ce001c03e86d10116180a010c1ad001a00c400b86b30a2a1aac1d68031001a1acc28a86ab00421a0c10a80730d6e0e041c5838f0d5218e403b808700621acc00683a700e61adc16c82d7098227e45328915087610fc0ff83b3050e054c2bb82030b76169c53c832d0d5a127435340778c721acc0418616804301cc01886b7001a0b6416b85b70d6614543558617010217644fc84b30d26034c01086a900ee0e041c786390192050c04381110b0217ec2d281ed065a1a9a03bc03100e61adc00b85b70d66003428a86ab0cc60e9c04a80770c71025616b82d900e600c435b808113f216dc359861701ca020e08980c880430b5c16c807300621adc04089f90b6e1acc00685150d56185c16a838b0042273c31c80c9022217ea040c031002e16dc359800d0a2a1aac18682ff09421db2025c14b0795005e0188081002e1ac450e8031002e020402586ab0d6202640418094813308b4356822f02761a9c16d86a5080e12c204ac6830d62001c2fd85850d4e01f4045c36500d6236a041c0310102005c02586b1061a0bfc2c7404b810200c400b81f30d4e0c3417f8003060e001c30b837d06d6020c2db89eb02561a0c03f83e70082152c03688611006012c17288d08107185c35380070bf601ec03488da8103005c039830d05fe001c04081f3025e03641be807b01160af404182ff0a9607cc186837d00e616dc36b862f0d220dac036809a81070af4158823f000e07cc097830d025a02c406c8229000615ec04a820f02a2283c04c85b70105026608785b70c6e17e434081690c29020e003807b061a02c404186350bee184c34380a900d20c22041c00700f60bfc2a58099060a026c1b585ff0c7a084c041830b0506276a04dc7a91005026630e860b0bde0a0c109808313b60de2045c007025e01ec17f854b061a04b40588003014218bc1498a410af602542ee4081802e01cc18682d7060e0b54040820d05260a44146804905621bb4351864b072e12541a886910dc2092448f40818102005c11482cb000e022c04c82df0e1a2ba400b80c7000e098418680b5045a026c04080090006027c05381f90c3a0b6c19880da814f0b541b48231066203f40608305109e04a4176860d01521a5204fc0c7045a1b8c36682db06621af204dc30d05fe0dea04cc073002e020411680ab013216dc139409995be001c12b857f005219941af809a8117020400b809915be197c18782ff086a022c01440998102005c11482cb061a0bfc13082df06f613bc063809f014e001c18680b50dce1a2c34e80990c4d029e2068296813f08a40ac83c90922189c38886f1077e238c1dc88e481331b445058644810302040ef8ade8103077c0408017011716dc2bf4081857a01cc18782ff03ca10d400b89030116287c186837b09de) (ReplayFast.packedGroup 6 0x272053c157151d027e15981a6812b08540f78a8a811b121c23d868c80e70fa42ef404980620b5417a804880cb000c183820f021a055c4f4404980620194024801300e6017c16c82d51462000c08a86a5012a00940aa808c812b13cc1878307089619b40e8828a811b13cc16b8003060e01041ae863b139e1aec1c489ad00a622a2039c03100ca004c001830700be0454039843b087a19b4150815501e501ce001802500ca012400982d905aa28c4018805f0d4a09fc00b850714ee179c2b484f3061e0bfc0018307045601cc04689e90896224c026854b1091023611585ed0a9e179c2b480170a0e21340aa813f0c7604f408b868503fa051c12a865480e704540e981d10caa19b4426813f0292051c207405f85aa058a024c04f000600941838049144a05540204049809e000c009803100ca13cc112802505b20b54518830f060e112c232805f13be058c20c80170a7e14ec25a8507022a1b14336847b02a610f403985e70bd216742dc84cd14f208fc35f808d078a012202fc0130062019427982d905aa28c4183830f0896119400189e9009e089400b853f0a760c3417f820b02ca2ba404682c100b6018c1e58429093a0edc1ba816300be1af41b286b880c7018c21286c107de1bea046c01300060094574830d05fe001c16481290b0e1d4c1bd818080e710f41444065802e00c416a80650a7e14a437682f506521b22032c065002e00c416c82d51462004c039810f012a148c29381cb008e008c04684310d661a941f6805a811b049c37286e9011a1af204ac10f0d6e113c093812100b61bb430485390e120fb401186c880e7019401882d500e60bd416a81630d9101ce01882d505ea072c00b85270a4600c416c82d51462004c00b850700e6025437d86af0cee1b9410c831314120d1204ac09506521aaa04ac08d06521ba2046c2d507da26840e880c880e7005c28386a50cda1b140e8827b043211ec155858b0b9e129a032c04f060e000c02089e902aa0092027c03115d5011e023812102461aaa023c5fb024e1802018c03100ca005c29f8459008e102c0098073009e098400b845915d205cc0d4407380ca005c22c8013003901960188047080210241f382d905aa28c400986fd0e0e1bd4039850708a614a438584390b9616d40c3867d02ae24ca023c09f008e113457481730bc1011e2058031044a100420483e705b20b5451880730a0e14fc2948095008e1bf438386f50d421bac21c85cb0b6a28e40c38905126e19f41c1864905521b7a023c3e7081610242008031013e01cc29f8529012a11640098065011a0ae429f84b500060c1c05381150d8a1afc35e80a9008218ec07680470cda17a42dc81868153002400180070252036c2fe824f02b9029e16080a712ce014c00e82d505da2252053c24f04920bfc2a58613028e06a2032c0310a7e116404f840b044a004c001830700ca0b242c680bd0346051c04682490d0a0ca4344408d8d2a0ca434c406587ce102c2048031013e14fc283830d05fe001c11f8ae904d20dec05a80a70652001c18680b50012000c046806501b5029e37486890c4207d4032c065005d025636483290dd901ce2058031044a004c00b80730e16025451e409f8062004c23a801d0816027c233853f009f0bfc01d885702e6013c32a83290cb1027e0188a2508160b6416a8a31061e0c1c229844b07c202561498014811723f40e240318062114c0098003060e022c4f4858d14a5022e05d808b014e05cc01884530a0e102400982d705aa074404a82110432085c34687070cf61814534815703960724063835d0da61c24106864706a204dc36e40958176022c05381d10062114c2048013015202ec04580a703a200c4229850708020f9c00980950dea19f423e81570396072414a80c7094a1c2c13b86a10c92172c04f84b914721b7c1c484f6812b004c04580a701760744060803108a61164200840905b20b5451880950156031c33b86750ce2030c17184f30a86000c16a8a1702560ef449740c782ae233a061c0cf0cfd02561f380310a0e05cc2048459012a12942e58a390026022c05380bb03a2030422980c3018e072c067c52701930ca433940c7838a19fa061c0bb0116029c0e8803108a6004c4f681c50c660e2404f8670818300c4229840b038a19b205dc08b014e05cc018845308b2141c200840908160f9c00980c10d8e1b1404a8219094a17542a780bb023a186a05dc21901760c4c13b80ed0cd9030600982d505da267205dc2190556162c2e784a508f611f437a40b394120aaa053c03108b2100420582d905aa28c400986ad0d5e1a9405380b305c6027c35440b385aa0ef44d140ab85ae0b5452840a780621164009801d08021ab416c82d514621abc1d8840b0d4a1024359803108a6141c1f38013013e1aa417184390b9616d42aa83d507b206bc0a882010cd60d1c0e581c905361adc1c48638813f000c54d8a16811705cc018845908160b6416a8a310026000c00e808b0d5e1a940538a17013e0b8c30c409f80a621ea045c09f02e600c422984590a0e1024205801301161b1405381d10153071433d40a785aa0bb44aa408b881202541f38219094a17542a785df0802102c001808b038a199c33a866d05b619bc5348024813f05cc018845308b2141c200840907ce004c38386f5043211f425285d50a9e))) (q (ReplayFast.packedGroup 6 0x147437340a58026016c24c809f882a1c1202dc01500b61b42032c48f082900ee032803a813b004c039c2d701cd019600982d701ce016e003830d0026078c04680b505fe152c00a82d905ae187434b86570093179401982bd06da2832022c629002500ee00a801300530b5c2574021837a027a00dc5350da1005e16c82d706d9001616c82d5000a0f7200ac30f05b20c1c16a80170a0e006c010801503b2111c0bb8a2e802b06e41128013061a000c00382cb05a2098c05a801502ae28943c480ff01f2019200ac1b9044a0b44183830f05b20b542238a2f07fa0052010c33500260114027803b014e19e40398335004200ec17f854b060e000c0d589e9009e004c014865f04da069c21680bd034205cc4d78053115900ee0278013008a0bfc0ef81d90076197c046867900e6012402d408d897a0a34131823880e71c1421e86f880b705b40c4883e80930c3416c82d7000e09ac15e836d00fe02d40178626805b2784009402180262784380401b802e141c00982d905aa28c40f2835b00421bec00d804500921c2437982db0d8a102c231842b0cc2077433d843d0053073c4b8401b80260d6c0f282d905aa28c4112830707fe0f84574826d056218ac330802d003600fa010c01305b20b545188225002e141c1838021082a00a41ff83e1007e0ac400dc15700362892014c013002e079428380290093100421384628053005c0108507066a004c024826b00510126009841503ca08942838009000e0b2c02d820d0092053c000807b1405017600185868093017400940218026079428383350012125c24d8021009200a402d814f00bb10ac57481a680b7001c18681e50a0e08941658291051a02dc18380030b8227a410382cf02f6285c205812f014604141cf850f018a1882014c1e500260024574826d031a053c23180290816196c16d86548093079416c82d51462089418383ff07c200fc15889188043004c24d849706b6079416c82d514620024022848b14ea10ec11f8ae904da06340a780290cba193c326860f0cb60fdc10a815300aa13a44e54017802e004c006817702e6008413681bd03450086009853505fe00ec0de84e4802f004c00685350a62148417f82d900060c1c16a800507ba005c15f82c7056e0c440ec803b13d207dc0b680c10866082200bc013001a14d42988521002e0b1415c82d505b200141ee800d060e008406087050e021be4378805d0b9616d40c3867901da055c00d4031837a004a010c01305b2125c0de83c6802f0b5416c80130a6a148400283dd0a620b5c00b80c1092e0f1c1e584d30781005e0098003060e016c2c6801d09c62972005c12f13b90016187800500060c1c00382d502c2002c222401380260c3c18380310152055c0248017011a027409f80a5051e01cc0a480c3015e008429280ba81871a2c12d8626815f005c28382d905aa1a2c3808ab507ce026651780bc80e702740468073009200c420d8099083604fc057865f04b21a2a057c0170a0e02bc3458ab50e0102be20c80170a0e0b641f385bf0d161c043688215155a042445540a5813a04fc04680730092005c28380a900620b6416a80a5083602642a084430cbe1ac434587010df2095455a80ab87ce0fb41e140a5813a01cc02480a902ae00c4009830f060e05240528021011611140548073053a10640ab801301c1022e00183070115029600b82d905aa150422180c2813b027404680730832012405481570062004c0018307015606a420d809905a610140bc802502aa0104057828f014a0b22057c0170a8202bc14e80a4815f10640d481b501a60dfc0c5816a81570274039841900260bfc123409d813a02a40ab8013044a05ec14780030156101406380248157004c01880730836106406c409d80e61064071808d806201cc0468419028e033a046c30f05b2106c0a5849f015d01ce018830f05fe01cc217843501ca023410f814c811b004c0248031061e0bfc039842f0132023406480a9002e150414e850702ae0b6416b80030f12294c06380ab09f611dc24e809c81cb02a40188049002e032418782ff00e610bc04c8541053a0b642a4815700260b5c00181c10f12294c1c784fb01ca09c44fc823d093a0e1407a83aa81cb0b6416b84da81c709d4067c01301b101ce00982ff019e004c03980d985fe152c0d240d38ca6094c32740c980e6004c17f80c90a9606da064c0a902ae004c112817b0092005c018830f05fe000c217843507e610140128ae903420a3c0ab830d00060c1c00382610f12294c05a818509fa041a039c2ff00620c3c0398149086a00ec00981b680e700c402480c9061e0bfc217813f0152055c009830701b2034c0a380730042286c070c01d038101ce00b82d905aa1504221807281b300740e240d385fe033e01d81b681930c3c01882ff085e02a4009801d1449031e0ab800302aa1e22061c13f0836051c039409d8e021b6c301868b013a1b42060c701017b1be41f486f080e71be435887010de201cc34540bb888a070a04cc403013102a6183800313d2004c17f80a9111a01342a58832815301640298307000627a417f854b0fd1013e16c82d502b501263818031809e012436382d905aa28c437e8031000602a417186df15360092054c6c705aa26d41fd83ed06b21c1a049c30d05ae0c1c16a8349069a024c1cb409d80d6) (q (ReplayFast.packedGroup 6 0xc18382d503b60d6c51889e90b8a003422e845f078e05b401f82d502c6009c41486f70dde19d421e883e802b00c4005800100260b6400482d5092e123c24d80150d661ab434181e11462194c0a786af0282104c2d9894d047e117c22d84ec802b004c24d848f08f200bc018800b024e0054346851b0432129c0ed85d5055a199a00ac0130932001c24d801500fa00bc093848f092e11e4018800b000200240018307027207840ed814f13d2008c28d800d08ba02fc0af81fa8047001c03e821100761814369862b00ce27ec1114015805e049c009849b091e125c24c803100160024003807f03c2053c00a800d0a36165c33086d30c560504019806d0ff100560048031001607840ed8307000627a400984970936053c003830d08ba117c270802301f6026c00a8924805f00c40058003060e00bc08781db037500be00086ab0062002c00980470d1200bc23c81e103b61964339827b008100be00086ab0422073400982d905ae1054376827f08ee12f434c82410546162c2b5802f0856109c32c83df0dc5011e018800b0002004c24d8415008e117422d800d14021712023c0310026126c20a80010d56002c017c02f00420032017c4150dda09fc0e682d905aa141c22b845f0a5a0f1c1ee86e90dc600bc37240418422073416c82510546162c2b583df03d61b8c09f8497017100c600086b1008200b4006800100620b5c00982d909ae151425e869d005a003416b801305b2135c4ba8045848a189a020c0410026105424d82d7005a003416c800109ae00c425d83cf000e01fc09a80468083004c005841509360b5c016800d05b2135c01884bb079e001c020807f008a011e0668626808b000c00984bb053e141420b82d7005a003416c800109ae0c3400385a901f60432020c013082a126c16b802d001a0b6426b803109760f3c003807f0c4e033407b80a0805b0004009870f00ca00b201dc68d04a21982017c21901660102016c5d70d6100861ad85c48037074c32f401780021ac2005c0010026001c00580470272006c283801708f212642708497091e126c4df84dd019a17bc30e86230c56184c03588c5077a025200bc0210002002c02381390026105400d830d05b20b5c00380170c2e17bc26b81bd08ee0a9c25980b511ce024c10b862f061a0c1c1c9861f010a0e0c09289790652003c49e401780360004005813900260b6416b80168043006c000800b0272004c16c82d70c42005e00b803b08ed006e000800b0026003400d86ab004200b420a835b0b8d008631080010272004c0038499091e126c4df8049047e033200dc00d0002002c09c80470026001c010804500f6006c247849b00aa171200dc513002600b420a802f0c5e1b5c2f5801a805f0c3c17f82d905ae0c1c081841508ee08d4017862e804300040058139008e004c31485fb0c2e001c03d86a706ce01a4461401b86ce230a005c0010026001c005823f00421264270848f093600342e2807f0092015430b86a70d060d9c00d4055800e01fc2e9851b14ea1b4c315868d0cf60d9c03681d111a1012600085c500261aac31086cd0dd21a2408e821900aa1b9c2b48a750b1219cc0e88a14808311f41f484a48043004c010800d147e00b60008013082a1712010c0170017002c0038013061a03ea00dc06d11b5002e01180090006001c00a8809001500560048003000e028c050800b8c420ca406d40018016006c003830d051a02d4001802d05fe152c00a80130002037c012802106e601dc36840218c52001c30e807b014100060058021051a0a4400183070b1a083417f854b002a004c16b81330002017424c80488043006c186800b05260a44183820d005a0bfc2a5801305ae0b541678537004206f41cb81b706a2060c30780d50cb2047c491401b80160a441468003060e163417f854b002a004c16c82d704d60db4046400b805a002c074801b002f004c16c82d709ad002e009801b04da098c135802d05fe152c00a82d700060c1c160800b002e04a4020805b011b07c402ec007061a02d430e863d00fe1a5c1198a250cdd016e00b8013061a0bfc16b84e706ee0126051833e802f004c136826b05fe152c00a82d7000e01e40248499002e0d02024c00700f2187432b830500661fea005c007061a02d4005812d009201e430e863d0d2e195c1828a2c803700b4009801b0a6e0894165401b805a297401680150026016c366805d0dae023400d82ca811b0b14114800d0a1e1b4a02ec05b073e005430e802d0026000c2908a6f0596296407f80f7014a031202dc05b011a0172052c00714bd0236009800705aa028c03c8ae51565016e27880128093126416b800700160dcc03c834080770c3400384bd09aa02d4404402d805a0afc15b82c70622004c0168537057e0b1c29082ff0a9600541868307000e0b5401d86210d9a196424c803300b6046408986010092190202dc2d905ae206c1258477097a1a6201dc013005a14d416382ff0a9600ec3134049865e0e4c07d81068077047c40c80330cbd00b617f854b0026016c24c8415005a078c046803b014a18bc33280490d45029601d8013001a143c4f0803b002600b40f1808d05fe152c315869f0cc2012608f85e500660af440c403b800e0c34009802d03c6023405a803b05fe152c16c82d70c4219640248698805b00ec00680a5005a) (ReplayFast.packedGroup 6 0x1d0002007c4424001809a00040cd801c800300040e6801c8003000c2a9800100a2222a001c001000601341ab4003803a05b400e8001000624ec1ab895f06420044002800b0656167c2c98009000d002e00082f1000f05dc4e3400586c600041cd802900660ca44e482c714da241c006817111bd000e000885314aa270a000c00100ae00040028553000621c2002c0430039000e0268001803a05dc0028837003a000c00081cd124a0144005400182da0bc40018013063a000452a8a93004229144a2400180260c7417880030aa6005452a801700020084522800f0072001a00bc31d05e2005c1ce8007148a006200bc31d05e223241d088c2802b0bc401684208027000c2a9888700a2248a001c01302da2a4c4bd894d152600542a58031014600dc17e830305d6000c0ba81df03aa07844cb8a190262008c2234015929a005c00a88dc802f29544c6401583160cdc06e80348027064c1dc82f100260c7454982d3002e028c01b81df002a04e44a2839b148900560518014802f004c5498a550036005c4ba401b85e20c7446d839d148a231a00bc2f1005a260a009c99103260b4c1dc82f1152625e452a8013014600dc00ac17503be04c40f080150f82290c3b782450f7d004e00988cb0ae22382009c0271315001e2658006800b00740b68177106e00ac0098017000a00dc0cb8974800b00dc265801f02fa001400d83a501ae0f5c02888a28037108c1788938800b001402889108033035c45f4017802e00dc0cb8976802f00bc4a7800f13c6062c2cc85950696168400b80511241005e00f8017083d003e00780511225004e41b802b152600ec4ba8037002605f4169894f067a00f400c803f05d60bc401288dd129a025c06e801a807f253c0b38027118d00f64a7816305ea1f1419b88cc807700ac4c14013814602b4009402b94aa20da00bc01710e100a601489c4800300ac2a580370602000201cc0d70196239a01ac4cb077a0b8401a859905f223ba01aca7d05c100ce1d189c2803b0074527883700b225a200ec01d12d100c605185c9006d00be17889c0803b00740298884805b020c2d682dc80530e744e14007864616ac0034027866e01c416e402393e20a7c14d8448804316bc1ce8786803707a401c4017874a227a00ac0611431004e17b8130801f007c43e400d801e20bc037400b9112007c4b6400985e2279a003c353073a0dba000c00100c2130c058838d021608140448091137e051403c4005803e21da001c18b08c1000600a800b0002004c2c88003159a0092000c01b0002001400680270042001c082851100461b4a003c01b004e001417f80130016005c2a5801505b2002416b8003000e275c53a8081082a198c1b6849b047601fc014863b0cda036c11986948053002c00a8081002629d44eb801b004200ba00bc01b004e005400980290da6005c01140298036009c0008005001a14440148021020900a600082190036009c00a80050016004c25d89d714ea020420a834309d600a41f383a9070200b400d802f85aa046c017803d07b500be00d819c805300a40138005002a004c25d84eb082a002c1a189d700c60ea400d800104320e0402f802d8d721aec542863a8053005400982d905aa10fc4c280d0804f0bbc00a40238d8a0b6c3794021802a004c00bc4970802005a000c0150002004c01084990d4e125c35682db05de1a92010c0150042102c01140218046000400a800b00261a9420080210d59008e5758001002e1ab400580130d4a008616d80730d4d005e00a801305b21d8a00ac0010d62004c00a80170e020084002800d0a22027a010c3e705b20b5424b8098802f0014005801300062b345198024802b000435880130016001400680170e02144438289d70c8a09f408b84bb002a1a2c108801b0da215ec36d80870b460c9c1c085d504ca14042a7869d053a090424282a2803702740054017800a07cc0cf800504590056002800d00160004009849b082a1ac43828511011e1c02002c013001614cc2978005002a126c016801b002e008410c8507004609fc0148027055500b61e882d907ce012c06040298b16173c00b80210432004c00585330a0e129423f80288037005400b8013001614cc00d40238016004c28f85330e09005600580130a3e14cc3828013001614cc0118001039a0c1c187851f000a0f4422280150909008e011801704fe008410c80050016004c299850705aa009c155858b0b9e02ac18f4027823a189a011c00b002614cc34540218016004c29785330e01001600580130a5e14cc380800b0026147c29985070df200141f380210d16120418f85cb0b9a175451c85690a9e009c009800b0a661a2c28f80170a0e0c3c16c82d7060e135c0de8477092e1bc41ef865f00461a741338449009d009e00b800b0026147c299870504fe141c25984f50876013a010c013001614cc28f800507ce005c382827f0432141c00082d905ae0b5424d8477096612f426a869d004e172c2ea8a390a9e13d4010843b13a61212013c4a508fe27cc3684021808a0a9200dc26f0035005e00580130a66005a005c01300160c3417f8377093200040138415004200b2013c00b00260b6416b800d09be135423b400b85fe152c00540238422090401a81eb039a01d200ac1570115002e018800b002a004c20a800105b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16625 : (runProg 6 (evenMask 217) (s16625,get4 s16625 0) p16625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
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
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h44 h56 h66 h68 h78 h84 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u34 := (R (R (R (R (R Z7590 u21 21) u44 44) u85 85) u98 98) u108 108)
  have u40 := (R (R (R (R (R Z7605 u21 21) u44 44) u85 85) u104 104) u108 108)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u38 := (R u40 (R u37 (R u34 Z1906 34) 37) 40)
  have good : Claims4 f s16625 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6910 u44 44) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1374 27),(R u84 Z2686 84),Z4096⟩,⟨⟨Z512,Z7092,Z512,Z512⟩,(R u27 Z1564 27),(R u57 Z2950 57),Z4424⟩,⟨⟨Z760,(R (R Z7363 u44 44) u108 108),Z760,Z760⟩,(R u101 Z1891 101),(R Z3260 u123 123),(R Z4712 u56 56)⟩,⟨⟨Z1108,(R (R Z7587 u21 21) u85 85),Z1108,Z1108⟩,Z2382,Z3593,Z5214⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z6942,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,(R u91 Z1423 91),(R Z2778 u38 38),(R Z4164 u78 78)⟩,⟨⟨(R u68 Z596 68),(R (R Z7153 u44 44) u108 108),(R u68 Z596 68),(R u68 Z596 68)⟩,Z1606,(R u121 Z2982 121),Z4508⟩,⟨⟨(R u8 Z794 8),(R (R Z7417 u21 21) u85 85),(R u8 Z794 8),(R u8 Z794 8)⟩,(R u40 (R u37 Z1962 37) 40),Z3294,(R Z5095 u78 78)⟩,⟨⟨(R Z1142 u85 85),Z7656,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u40 Z2444 40),Z3691,Z5471⟩⟩,⟨⟨⟨(R Z348 u72 72),(R (R Z6970 u21 21) u85 85),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1501,Z2841,Z4228⟩,⟨⟨Z676,Z7191,Z676,Z676⟩,Z1648,(R u121 Z3144 121),Z4572⟩,⟨⟨Z901,Z7477,Z901,Z901⟩,(R Z2168 u98 98),Z3312,(R Z5132 u78 78)⟩,⟨⟨(R Z1195 u85 85),(R (R Z7819 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2574,Z3813,(R Z5739 u56 56)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z7047,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1528,(R Z2906 u104 104),Z4360⟩,⟨⟨Z694,Z7278,Z694,Z694⟩,(R (R u34 (R Z1737 u33 33) 34) u38 38),Z3197,Z4648⟩,⟨⟨(R u91 Z980 91),Z7554,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z2322 101),Z3460,(R Z5165 u78 78)⟩,⟨(R u84 Z1240 84),(R Z2644 u123 123),Z3876,(R Z5863 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6917,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1381 91),(R u84 Z2691 84),Z4120⟩,⟨⟨(R u91 Z544 91),(R (R Z7103 u21 21) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1571 27),(R u57 Z2954 57),Z4444⟩,⟨⟨Z774,Z7385,Z774,Z774⟩,(R u101 Z1895 101),Z3265,Z4728⟩,⟨⟨Z1112,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z1112,Z1112⟩,Z2401,Z3615,Z5272⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6948,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1427 91),Z2792,(R Z4178 u78 78)⟩,⟨⟨Z621,Z7163,Z621,Z621⟩,Z1630,(R (R Z3076 u44 44) u59 59),Z4524⟩,⟨⟨Z809,(R (R Z7421 u21 21) u85 85),Z809,Z809⟩,(R u40 (R u8 Z2029 8) 40),Z3299,(R Z5100 u78 78)⟩,⟨⟨Z1147,Z7674,Z1147,Z1147⟩,(R (R Z2482 u104 104) u108 108),Z3742,Z5481⟩⟩,⟨⟨⟨(R u8 Z355 8),Z6980,(R u8 Z355 8),(R u8 Z355 8)⟩,Z1507,Z2856,Z4248⟩,⟨⟨Z680,Z7209,Z680,Z680⟩,Z1653,Z3172,Z4588⟩,⟨⟨(R u84 Z922 84),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u84 Z922 84),(R u84 Z922 84)⟩,(R (R Z2217 u108 108) u123 123),Z3316,(R Z5150 u78 78)⟩,⟨⟨Z1199,(R (R Z7831 u44 44) u108 108),Z1199,Z1199⟩,(R Z2590 u98 98),Z3854,(R Z5775 u56 56)⟩⟩,⟨⟨⟨Z472,(R (R Z7061 u44 44) u108 108),Z472,Z472⟩,Z1537,(R Z2910 u104 104),Z4376⟩,⟨⟨Z728,Z7295,Z728,Z728⟩,Z1817,Z3204,Z4664⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,Z2345,Z3564,(R Z5175 u78 78)⟩,⟨Z1324,Z2649,Z3883,(R (R Z6888 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z6925 u44 44) u108 108),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,(R u27 Z1395 27),(R u37 Z2703 37),(R Z4136 u78 78)⟩,⟨⟨(R u91 Z555 91),Z7115,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1585 91),(R u121 Z2974 121),Z4468⟩,⟨⟨Z778,(R (R Z7404 u44 44) u108 108),Z778,Z778⟩,(R u101 Z1901 101),Z3271,(R Z5066 u78 78)⟩,⟨⟨Z1132,(R (R Z7623 u21 21) u85 85),Z1132,Z1132⟩,Z2427,Z3632,Z5444⟩⟩,⟨⟨⟨Z247,Z6956,Z247,Z247⟩,(R (R Z1469 u21 21) u25 25),Z2801,Z4196⟩,⟨⟨(R Z666 u78 78),Z7173,(R Z666 u78 78),(R Z666 u78 78)⟩,Z1635,(R (R Z3103 u108 108) u123 123),(R Z4540 u56 56)⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z7440,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,(R u121 Z2106 121),Z3303,(R Z5108 u78 78)⟩,⟨⟨Z1173,(R (R Z7776 u44 44) u108 108),Z1173,Z1173⟩,(R u57 Z2490 57),Z3763,Z5493⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),(R (R Z7016 u44 44) u108 108),(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,Z1511,Z2889,Z4324⟩,⟨⟨Z684,Z7232,Z684,Z684⟩,Z1657,Z3183,(R Z4608 u56 56)⟩,⟨⟨Z936,(R (R Z7499 u21 21) u85 85),Z936,Z936⟩,(R Z2222 u123 123),Z3341,(R Z5154 u78 78)⟩,⟨(R u8 Z1209 8),Z2594,Z3861,Z5805⟩⟩,⟨⟨⟨Z484,(R (R Z7075 u44 44) u108 108),Z484,Z484⟩,(R Z1549 u78 78),(R u121 Z2933 121),Z4392⟩,⟨⟨Z747,Z7303,Z747,Z747⟩,(R u40 (R u34 Z1830 34) 40),Z3210,(R Z4680 u56 56)⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R Z7576 u21 21) u85 85),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,(R Z2354 u38 38),Z3572,(R Z5181 u78 78)⟩,⟨Z1350,(R (R Z2670 u20 20) u56 56),Z4056,Z6895⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z6933 u21 21) u85 85),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u27 Z1401 27),Z2753,(R Z4150 u78 78)⟩,⟨⟨(R Z586 u4 4),Z7124,(R Z586 u4 4),(R Z586 u4 4)⟩,(R u91 Z1592 91),(R u121 Z2978 121),Z4488⟩,⟨⟨(R u8 Z788 8),Z7409,(R u8 Z788 8),(R u8 Z788 8)⟩,(R u101 Z1940 101),Z3280,(R Z5088 u78 78)⟩,⟨⟨Z1136,(R (R Z7629 u21 21) u85 85),Z1136,Z1136⟩,Z2434,Z3639,Z5467⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R (R Z6965 u21 21) u85 85),(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R (R Z1495 u85 85) u89 89),Z2805,Z4212⟩,⟨⟨Z672,(R (R Z7181 u44 44) u108 108),Z672,Z672⟩,Z1642,(R u57 Z3118 57),Z4556⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z7470 u44 44) u108 108),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,Z2162,Z3307,(R Z5114 u78 78)⟩,⟨⟨Z1183,(R (R Z7780 u44 44) u108 108),Z1183,Z1183⟩,(R u34 Z2553 34),Z3787,Z5552⟩⟩,⟨⟨⟨(R u40 (R u8 Z369 8) 40),Z7033,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,Z1518,Z2896,Z4344⟩,⟨⟨Z688,Z7259,Z688,Z688⟩,(R u101 (R u65 Z1704 65) 101),Z3193,Z4624⟩,⟨⟨(R u91 (R u84 Z970 84) 91),Z7535,(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,(R u101 Z2307 101),Z3433,(R Z5160 u78 78)⟩,⟨(R u84 Z1232 84),(R Z2618 u59 59),Z3868,Z5838⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u78 78),Z7083,(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,(R u27 Z1554 27),Z2946,(R Z4408 u56 56)⟩,⟨⟨Z755,(R (R Z7330 u21 21) u85 85),Z755,Z755⟩,(R u37 Z1885 37),(R Z3237 u59 59),(R Z4696 u56 56)⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R (R Z7583 u21 21) u85 85),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,(R Z2378 u78 78),Z3578,(R (R Z5189 u56 56) u78 78)⟩,⟨(R Z1356 u89 89),Z2681,Z4076,Z6903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z6911,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u84 Z2688 84),(R Z4108 u56 56)⟩,⟨⟨(R u27 Z518 27),Z7094,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1565 27),(R u57 Z2951 57),Z4428⟩,⟨⟨Z771,(R (R Z7377 u44 44) u108 108),Z771,Z771⟩,(R u101 Z1892 101),(R Z3262 u123 123),(R Z4716 u56 56)⟩,⟨⟨Z1109,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z1109,Z1109⟩,Z2388,Z3595,Z5215⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z6943,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,(R u91 Z1424 91),(R (R Z2779 u38 38) u56 56),(R Z4168 u78 78)⟩,⟨⟨(R u68 Z602 68),(R (R Z7154 u44 44) u108 108),(R u68 Z602 68),(R u68 Z602 68)⟩,Z1627,(R (R Z3073 u44 44) u59 59),Z4512⟩,⟨⟨(R u8 Z795 8),(R (R Z7418 u21 21) u85 85),(R u8 Z795 8),(R u8 Z795 8)⟩,(R u101 Z1997 101),Z3295,(R Z5096 u78 78)⟩,⟨⟨(R Z1143 u85 85),Z7657,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u40 Z2449 40),Z3716,Z5474⟩⟩,⟨⟨⟨(R Z349 u72 72),Z6976,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1502,Z2850,Z4232⟩,⟨⟨Z677,Z7196,Z677,Z677⟩,Z1649,(R u121 Z3149 121),(R Z4576 u56 56)⟩,⟨⟨(R u84 Z911 84),(R (R Z7489 u21 21) u85 85),(R u84 Z911 84),(R u84 Z911 84)⟩,(R (R Z2169 u98 98) u108 108),Z3313,(R Z5135 u78 78)⟩,⟨⟨(R Z1196 u85 85),(R (R Z7820 u44 44) u108 108),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2580,Z3816,Z5754⟩⟩,⟨⟨⟨(R Z455 u89 89),Z7049,(R Z455 u89 89),(R Z455 u89 89)⟩,Z1530,Z2907,Z4364⟩,⟨⟨Z695,Z7279,Z695,Z695⟩,Z1773,Z3199,Z4652⟩,⟨⟨(R u84 Z1016 84),Z7562,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2329,Z3465,(R Z5171 u78 78)⟩,⟨Z1242,(R Z2645 u123 123),Z3880,Z6884⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z6919 u21 21) u85 85),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u91 Z1387 91),(R u84 Z2692 84),(R Z4124 u78 78)⟩,⟨⟨(R u91 Z548 91),(R (R Z7104 u21 21) u85 85),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1572 27),(R u57 Z2955 57),(R Z4456 u56 56)⟩,⟨⟨Z775,(R (R Z7398 u21 21) u85 85),Z775,Z775⟩,(R u101 Z1896 101),Z3267,Z4732⟩,⟨⟨Z1113,(R (R Z7618 u21 21) u85 85),Z1113,Z1113⟩,Z2414,Z3616,Z5278⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z6952 u44 44) u108 108),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u91 (R u84 Z1428 84) 91),Z2794,(R Z4180 u78 78)⟩,⟨⟨Z640,Z7167,Z640,Z640⟩,Z1631,(R Z3100 u123 123),Z4528⟩,⟨⟨Z810,Z7428,Z810,Z810⟩,(R (R u40 (R Z2032 u38 38) 40) u56 56),Z3300,(R Z5101 u78 78)⟩,⟨⟨Z1148,Z7676,Z1148,Z1148⟩,(R (R Z2483 u104 104) u108 108),Z3743,Z5487⟩⟩,⟨⟨⟨(R u8 Z356 8),Z6986,(R u8 Z356 8),(R u8 Z356 8)⟩,Z1508,Z2858,Z4252⟩,⟨⟨Z681,Z7210,Z681,Z681⟩,Z1654,Z3178,Z4592⟩,⟨⟨(R u84 Z924 84),(R (R Z7495 u21 21) u85 85),(R u84 Z924 84),(R u84 Z924 84)⟩,(R (R Z2219 u108 108) u123 123),Z3326,(R Z5151 u78 78)⟩,⟨(R Z1200 u85 85),(R Z2591 u98 98),Z3858,(R Z5779 u56 56)⟩⟩,⟨⟨⟨Z475,Z7062,Z475,Z475⟩,Z1539,(R Z2911 u104 104),Z4380⟩,⟨⟨Z733,Z7296,Z733,Z733⟩,Z1818,Z3205,Z4668⟩,⟨⟨(R u84 Z1026 84),(R (R Z7572 u21 21) u85 85),(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z2348,Z3566,(R Z5176 u78 78)⟩,⟨(R Z1329 u25 25),Z2650,Z3885,Z6889⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6926,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u27 Z1397 27),(R u101 Z2729 101),(R Z4140 u78 78)⟩,⟨⟨(R u91 Z557 91),Z7116,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1586 91),(R u121 Z2975 121),Z4472⟩,⟨⟨(R u8 Z779 8),Z7405,(R u8 Z779 8),(R u8 Z779 8)⟩,(R u101 Z1902 101),Z3274,(R Z5067 u78 78)⟩,⟨⟨Z1133,(R (R Z7625 u21 21) u85 85),Z1133,Z1133⟩,Z2429,Z3633,Z5445⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z6959 u21 21) u85 85),(R u8 Z261 8),(R u8 Z261 8)⟩,(R Z1470 u25 25),Z2802,Z4200⟩,⟨⟨(R Z668 u78 78),Z7176,(R Z668 u78 78),(R Z668 u78 78)⟩,Z1636,Z3105,Z4544⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z7458,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,Z2112,Z3304,(R Z5109 u78 78)⟩,⟨⟨Z1180,(R (R Z7777 u44 44) u108 108),Z1180,Z1180⟩,(R u121 Z2523 121),Z3776,Z5494⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),(R (R Z7019 u44 44) u108 108),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,Z1513,Z2890,Z4328⟩,⟨⟨Z685,Z7242,Z685,Z685⟩,Z1658,Z3186,Z4612⟩,⟨⟨(R u27 Z954 27),(R (R Z7500 u21 21) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z2278 37),Z3380,(R Z5155 u78 78)⟩,⟨(R u8 Z1215 8),Z2600,Z3863,Z5809⟩⟩,⟨⟨⟨Z485,Z7076,Z485,Z485⟩,(R Z1551 u78 78),(R u121 Z2939 121),Z4396⟩,⟨⟨Z749,Z7304,Z749,Z749⟩,(R u68 Z1854 68),Z3211,Z4684⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R (R Z7577 u21 21) u85 85),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,Z2367,Z3574,(R Z5182 u78 78)⟩,⟨Z1352,(R u84 Z2677 84),Z4064,Z6898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z6935,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z1404 27),Z2771,(R Z4152 u78 78)⟩,⟨⟨(R Z588 u44 44),(R (R Z7138 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u91 Z1596 91),(R u121 Z2979 121),Z4496⟩,⟨⟨Z789,(R (R Z7412 u21 21) u85 85),Z789,Z789⟩,(R u101 Z1941 101),Z3283,(R Z5090 u78 78)⟩,⟨⟨Z1137,(R (R Z7632 u21 21) u85 85),Z1137,Z1137⟩,Z2435,Z3641,Z5468⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z6967 u21 21) u85 85),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R Z1496 u89 89),Z2806,Z4216⟩,⟨⟨Z673,Z7182,Z673,Z673⟩,Z1643,(R u121 Z3132 121),Z4560⟩,⟨⟨(R u65 Z872 65),(R (R Z7471 u44 44) u108 108),(R u65 Z872 65),(R u65 Z872 65)⟩,(R (R Z2164 u98 98) u108 108),Z3308,(R Z5128 u78 78)⟩,⟨⟨Z1184,(R (R Z7781 u44 44) u108 108),Z1184,Z1184⟩,(R u34 Z2557 34),Z3789,Z5557⟩⟩,⟨⟨⟨(R u40 (R u8 Z373 8) 40),Z7037,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,Z1519,Z2898,Z4348⟩,⟨⟨Z689,(R (R Z7272 u44 44) u108 108),Z689,Z689⟩,(R u34 Z1726 34),Z3194,(R Z4636 u56 56)⟩,⟨⟨(R u91 (R u84 Z971 84) 91),Z7536,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,(R u101 Z2310 101),Z3437,(R (R Z5161 u56 56) u78 78)⟩,⟨(R u84 Z1234 84),Z2630,Z3873,Z5841⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u78 78),Z7086,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,(R u27 Z1558 27),(R u57 Z2947 57),Z4412⟩,⟨⟨Z757,Z7337,Z757,Z757⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),Z3239,Z4700⟩,⟨⟨(R u84 Z1037 84),(R (R Z7584 u21 21) u85 85),(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R Z2379 u78 78),Z3579,(R Z5190 u78 78)⟩,⟨(R Z1357 u89 89),(R u84 Z2682 84),Z4080,(R (R Z6904 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z6913,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u91 Z1379 91),(R u84 Z2689 84),Z4112⟩,⟨⟨(R u27 Z522 27),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1566 27),(R u57 Z2952 57),Z4432⟩,⟨⟨Z772,(R (R Z7378 u44 44) u108 108),Z772,Z772⟩,(R u101 Z1893 101),(R Z3263 u123 123),(R Z4720 u56 56)⟩,⟨⟨Z1110,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z1110,Z1110⟩,Z2389,Z3596,Z5221⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R Z6946 u21 21) u85 85),(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,(R u91 (R u84 Z1425 84) 91),Z2781,(R Z4172 u78 78)⟩,⟨⟨(R u68 Z608 68),(R (R Z7155 u44 44) u108 108),(R u68 Z608 68),(R u68 Z608 68)⟩,Z1628,(R Z3074 u59 59),Z4516⟩,⟨⟨Z796,(R (R Z7419 u21 21) u85 85),Z796,Z796⟩,(R u101 Z1999 101),Z3297,(R (R Z5098 u56 56) u78 78)⟩,⟨⟨(R Z1144 u85 85),(R (R Z7667 u44 44) u108 108),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u40 Z2450 40),Z3719,Z5478⟩⟩,⟨⟨⟨(R Z350 u72 72),Z6978,(R Z350 u72 72),(R Z350 u72 72)⟩,Z1503,Z2853,(R Z4240 u56 56)⟩,⟨⟨Z678,Z7199,Z678,Z678⟩,Z1651,Z3155,Z4580⟩,⟨⟨Z914,(R (R Z7490 u21 21) u85 85),Z914,Z914⟩,(R (R Z2193 u44 44) u59 59),Z3314,(R Z5136 u78 78)⟩,⟨⟨(R Z1197 u85 85),(R (R Z7824 u44 44) u108 108),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2585,Z3823,Z5755⟩⟩,⟨⟨⟨Z459,Z7053,Z459,Z459⟩,Z1531,(R Z2908 u104 104),Z4368⟩,⟨⟨Z724,Z7280,Z724,Z724⟩,Z1813,Z3202,Z4656⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z7564,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,Z2341,Z3539,(R Z5172 u78 78)⟩,⟨(R u84 Z1245 84),(R Z2646 u123 123),Z3881,Z6885⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z6920,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R u91 Z1388 91),(R u84 Z2693 84),(R Z4130 u78 78)⟩,⟨⟨(R u91 Z550 91),(R (R Z7111 u44 44) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1580 91),(R u57 Z2956 57),Z4460⟩,⟨⟨Z776,Z7399,Z776,Z776⟩,(R u101 Z1898 101),Z3268,(R Z5058 u78 78)⟩,⟨⟨Z1114,(R (R Z7619 u21 21) u85 85),Z1114,Z1114⟩,Z2415,Z3619,Z5283⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6953,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u91 (R u84 Z1429 84) 91),Z2797,(R Z4184 u78 78)⟩,⟨⟨Z643,Z7168,Z643,Z643⟩,Z1632,(R (R Z3101 u108 108) u123 123),Z4532⟩,⟨⟨Z813,Z7430,Z813,Z813⟩,(R u57 Z2067 57),Z3301,(R Z5103 u78 78)⟩,⟨⟨Z1154,Z7678,Z1154,Z1154⟩,(R (R Z2486 u104 104) u108 108),Z3746,Z5488⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z6988,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,Z1509,Z2886,Z4316⟩,⟨⟨Z682,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z682,Z682⟩,Z1655,Z3180,Z4596⟩,⟨⟨Z927,(R (R Z7497 u21 21) u85 85),Z927,Z927⟩,(R (R Z2220 u108 108) u123 123),Z3337,(R Z5152 u78 78)⟩,⟨Z1201,(R Z2592 u98 98),Z3859,(R Z5783 u56 56)⟩⟩,⟨⟨⟨Z478,(R (R Z7069 u21 21) u85 85),Z478,Z478⟩,Z1541,(R u121 Z2931 121),Z4384⟩,⟨⟨Z739,(R (R Z7300 u44 44) u108 108),Z739,Z739⟩,(R u40 (R u34 Z1819 34) 40),Z3208,Z4672⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),(R (R Z7574 u21 21) u85 85),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,(R Z2351 u38 38),Z3568,(R Z5177 u78 78)⟩,⟨(R Z1330 u25 25),Z2655,Z3886,Z6890⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6928,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u27 Z1398 27),(R u101 Z2732 101),(R Z4144 u78 78)⟩,⟨⟨Z560,Z7119,Z560,Z560⟩,(R u91 Z1590 91),(R u121 Z2976 121),Z4476⟩,⟨⟨Z780,Z7407,Z780,Z780⟩,(R u101 Z1904 101),Z3276,(R Z5071 u78 78)⟩,⟨⟨Z1134,(R (R Z7627 u21 21) u85 85),Z1134,Z1134⟩,Z2430,Z3635,Z5464⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z6960 u21 21) u85 85),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1483,Z2803,Z4204⟩,⟨⟨(R Z669 u78 78),Z7177,(R Z669 u78 78),(R Z669 u78 78)⟩,Z1640,(R u57 Z3106 57),Z4548⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z7468 u44 44) u108 108),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,Z2117,Z3305,(R Z5112 u78 78)⟩,⟨⟨Z1181,(R (R Z7778 u44 44) u108 108),Z1181,Z1181⟩,(R u121 Z2529 121),Z3784,Z5496⟩⟩,⟨⟨⟨(R u8 Z367 8),Z7024,(R u8 Z367 8),(R u8 Z367 8)⟩,Z1515,Z2892,Z4332⟩,⟨⟨Z686,Z7244,Z686,Z686⟩,(R u101 (R u65 Z1698 65) 101),Z3187,Z4616⟩,⟨⟨(R u91 (R u84 Z964 84) 91),Z7503,(R u91 (R u84 Z964 84) 91),(R u91 (R u84 Z964 84) 91)⟩,(R u37 Z2285 37),Z3417,(R Z5158 u78 78)⟩,⟨(R u84 Z1228 84),(R Z2615 u59 59),Z3864,Z5814⟩⟩,⟨⟨⟨Z488,Z7078,Z488,Z488⟩,(R Z1552 u78 78),(R u121 Z2940 121),Z4400⟩,⟨⟨Z752,(R (R Z7320 u21 21) u85 85),Z752,Z752⟩,(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z3233 u59 59),Z4688⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,Z2376,Z3575,(R (R Z5187 u56 56) u78 78)⟩,⟨(R Z1354 u89 89),Z2678,Z4068,Z6901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z6939 u44 44) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1421 91),(R (R Z2774 u38 38) u56 56),(R Z4156 u78 78)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z7144,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,(R u91 Z1597 91),(R u121 Z2980 121),(R Z4500 u56 56)⟩,⟨⟨(R u8 Z791 8),(R (R Z7414 u21 21) u85 85),(R u8 Z791 8),(R u8 Z791 8)⟩,(R u40 (R u37 Z1960 37) 40),Z3292,(R Z5092 u78 78)⟩,⟨⟨Z1139,(R (R Z7653 u44 44) u108 108),Z1139,Z1139⟩,(R u40 Z2437 40),Z3661,(R Z5469 u56 56)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z6968 u21 21) u85 85),(R u8 Z308 8),(R u8 Z308 8)⟩,(R (R Z1499 u85 85) u89 89),Z2824,Z4220⟩,⟨⟨Z674,Z7184,Z674,Z674⟩,Z1646,(R u121 Z3138 121),Z4564⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z7474,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R (R Z2165 u98 98) u108 108),Z3309,(R Z5129 u78 78)⟩,⟨⟨Z1193,Z7791,Z1193,Z1193⟩,(R u34 Z2560 34),Z3792,Z5570⟩⟩,⟨⟨⟨(R u1 Z411 1),Z7038,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1520,Z2900,Z4352⟩,⟨⟨Z690,(R (R Z7274 u44 44) u108 108),Z690,Z690⟩,(R (R u34 (R Z1734 u33 33) 34) u38 38),Z3195,Z4640⟩,⟨⟨(R u91 Z973 91),(R (R Z7548 u44 44) u108 108),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z2311 101),Z3441,(R Z5162 u78 78)⟩,⟨Z1236,(R Z2641 u123 123),Z3874,(R Z5853 u56 56)⟩⟩,⟨⟨⟨(R Z509 u66 66),Z7089,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u27 Z1559 27),(R u57 Z2948 57),Z4416⟩,⟨⟨Z758,Z7347,Z758,Z758⟩,(R u101 Z1889 101),Z3245,Z4704⟩,⟨⟨Z1095,(R (R Z7585 u21 21) u85 85),Z1095,Z1095⟩,(R Z2380 u78 78),Z3589,(R Z5192 u78 78)⟩,⟨(R u27 Z1363 27),(R u84 Z2683 84),Z4084,Z6905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z6914,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1380 91),Z2690,Z4116⟩,⟨⟨(R u27 Z531 27),(R (R Z7102 u21 21) u85 85),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1570 27),(R u57 Z2953 57),Z4436⟩,⟨⟨Z773,(R (R Z7380 u44 44) u108 108),Z773,Z773⟩,(R u101 Z1894 101),Z3264,Z4724⟩,⟨⟨Z1111,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z1111,Z1111⟩,Z2392,Z3613,Z5251⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6947,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1426 91),Z2790,(R (R Z4176 u56 56) u78 78)⟩,⟨⟨(R Z614 u108 108),Z7159,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1629,(R (R Z3075 u44 44) u59 59),Z4520⟩,⟨⟨(R u8 Z797 8),(R (R Z7420 u21 21) u85 85),(R u8 Z797 8),(R u8 Z797 8)⟩,(R u101 Z2000 101),Z3298,(R Z5099 u78 78)⟩,⟨⟨(R Z1145 u85 85),(R (R Z7670 u44 44) u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2464,Z3722,Z5479⟩⟩,⟨⟨⟨Z352,Z6979,Z352,Z352⟩,Z1504,Z2855,Z4244⟩,⟨⟨Z679,(R (R Z7208 u44 44) u108 108),Z679,Z679⟩,Z1652,Z3158,Z4584⟩,⟨⟨(R u84 Z920 84),(R (R Z7492 u21 21) u85 85),(R u84 Z920 84),(R u84 Z920 84)⟩,(R (R Z2195 u44 44) u59 59),Z3315,(R Z5148 u78 78)⟩,⟨⟨(R Z1198 u85 85),(R (R Z7827 u44 44) u108 108),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2588 u98 98),Z3830,Z5772⟩⟩,⟨⟨⟨Z471,Z7057,Z471,Z471⟩,Z1535,(R Z2909 u104 104),Z4372⟩,⟨⟨Z726,(R (R Z7294 u21 21) u85 85),Z726,Z726⟩,Z1814,Z3203,(R Z4660 u56 56)⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),(R (R Z7567 u21 21) u85 85),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,Z2342,Z3563,(R (R Z5174 u56 56) u78 78)⟩,⟨Z1307,Z2647,Z3882,Z6887⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z6921,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2694,(R Z4132 u78 78)⟩,⟨⟨(R u91 Z554 91),Z7114,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1584 91),(R u121 Z2973 121),Z4464⟩,⟨⟨Z777,Z7402,Z777,Z777⟩,(R u101 Z1899 101),Z3270,(R Z5065 u78 78)⟩,⟨⟨Z1115,(R (R Z7620 u21 21) u85 85),Z1115,Z1115⟩,Z2418,Z3620,Z5296⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6955,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u91 Z1430 91),Z2800,(R Z4188 u78 78)⟩,⟨⟨(R Z665 u78 78),Z7172,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1634,(R (R Z3102 u108 108) u123 123),Z4536⟩,⟨⟨Z822,Z7438,Z822,Z822⟩,(R u121 Z2093 121),Z3302,(R Z5106 u78 78)⟩,⟨⟨Z1155,Z7683,Z1155,Z1155⟩,(R (R Z2487 u104 104) u108 108),Z3756,Z5492⟩⟩,⟨⟨⟨(R u8 Z361 8),Z7003,(R u8 Z361 8),(R u8 Z361 8)⟩,Z1510,Z2887,Z4320⟩,⟨⟨Z683,(R (R Z7231 u44 44) u108 108),Z683,Z683⟩,Z1656,Z3181,Z4604⟩,⟨⟨(R Z934 u66 66),(R (R Z7498 u21 21) u85 85),(R Z934 u66 66),(R Z934 u66 66)⟩,(R (R Z2221 u108 108) u123 123),Z3339,(R (R Z5153 u56 56) u78 78)⟩,⟨(R u8 Z1204 8),(R Z2593 u98 98),Z3860,Z5796⟩⟩,⟨⟨⟨Z481,Z7071,Z481,Z481⟩,Z1544,(R u121 Z2932 121),Z4388⟩,⟨⟨Z745,Z7301,Z745,Z745⟩,(R u34 Z1821 34),Z3209,Z4676⟩,⟨⟨(R u84 Z1028 84),(R (R Z7575 u21 21) u85 85),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R Z2353 u38 38),Z3569,(R (R Z5179 u56 56) u78 78)⟩,⟨(R Z1331 u25 25),Z2661,(R Z4052 u78 78),(R (R Z6894 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6932,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u27 Z1400 27),(R u101 Z2734 101),(R Z4148 u78 78)⟩,⟨⟨Z565,Z7122,Z565,Z565⟩,(R u91 Z1591 91),(R u121 Z2977 121),Z4480⟩,⟨⟨(R u8 Z785 8),Z7408,(R u8 Z785 8),(R u8 Z785 8)⟩,(R u101 Z1939 101),Z3277,(R Z5072 u78 78)⟩,⟨⟨Z1135,(R (R Z7628 u21 21) u85 85),Z1135,Z1135⟩,Z2432,Z3637,Z5466⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R (R Z1494 u85 85) u89 89),Z2804,Z4208⟩,⟨⟨Z670,Z7179,Z670,Z670⟩,Z1641,(R u57 Z3112 57),Z4552⟩,⟨⟨(R Z828 u72 72),(R (R Z7469 u44 44) u108 108),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u34 Z2135 34),Z3306,(R Z5113 u78 78)⟩,⟨⟨Z1182,(R (R Z7779 u44 44) u108 108),Z1182,Z1182⟩,Z2541,Z3786,Z5500⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),Z7031,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,Z1516,Z2894,Z4336⟩,⟨⟨Z687,(R (R Z7258 u44 44) u108 108),Z687,Z687⟩,(R u101 (R u65 Z1703 65) 101),Z3188,Z4620⟩,⟨⟨(R u91 (R u84 Z967 84) 91),Z7506,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,(R u101 Z2304 101),Z3432,(R Z5159 u78 78)⟩,⟨Z1229,(R Z2616 u59 59),Z3866,Z5816⟩⟩,⟨⟨⟨Z501,(R (R Z7082 u21 21) u85 85),Z501,Z501⟩,Z1553,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4404⟩,⟨⟨Z754,(R (R Z7321 u21 21) u85 85),Z754,Z754⟩,(R u37 Z1880 37),(R Z3234 u59 59),Z4692⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),(R (R Z7582 u21 21) u85 85),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,(R Z2377 u78 78),Z3577,(R (R Z5188 u56 56) u78 78)⟩,⟨(R Z1355 u89 89),(R u84 Z2680 84),Z4072,Z6902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z6940,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 (R u84 Z1422 84) 91),(R (R Z2776 u38 38) u56 56),(R Z4160 u78 78)⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z7152 u44 44) u108 108),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,(R u91 Z1598 91),(R u121 Z2981 121),Z4504⟩,⟨⟨(R u8 Z792 8),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u8 Z792 8),(R u8 Z792 8)⟩,(R u40 (R u37 Z1961 37) 40),Z3293,(R Z5093 u78 78)⟩,⟨⟨Z1141,Z7654,Z1141,Z1141⟩,(R u40 Z2443 40),Z3690,Z5470⟩⟩,⟨⟨⟨(R Z347 u72 72),(R (R Z6969 u21 21) u85 85),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1500,Z2837,Z4224⟩,⟨⟨Z675,Z7188,Z675,Z675⟩,Z1647,(R u121 Z3143 121),Z4568⟩,⟨⟨Z883,Z7476,Z883,Z883⟩,(R (R Z2167 u98 98) u108 108),Z3310,(R Z5131 u78 78)⟩,⟨⟨Z1194,(R (R Z7818 u44 44) u108 108),Z1194,Z1194⟩,Z2563,Z3799,(R Z5694 u56 56)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z7042,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1527,Z2903,(R Z4356 u56 56)⟩,⟨⟨Z691,(R (R Z7275 u44 44) u108 108),Z691,Z691⟩,(R (R u34 (R Z1735 u33 33) 34) u38 38),Z3196,Z4644⟩,⟨⟨(R u91 Z977 91),(R (R Z7549 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z2317 101),Z3456,(R Z5163 u78 78)⟩,⟨(R u84 Z1238 84),(R Z2642 u123 123),Z3875,(R Z5857 u56 56)⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u78 78),Z7091,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,(R u27 Z1560 27),(R u57 Z2949 57),Z4420⟩,⟨⟨Z759,Z7349,Z759,Z759⟩,(R u101 Z1890 101),(R Z3259 u123 123),Z4708⟩,⟨⟨Z1107,(R (R Z7586 u21 21) u85 85),Z1107,Z1107⟩,(R Z2381 u78 78),Z3591,Z5212⟩,⟨(R u27 Z1372 27),Z2685,Z4088,Z6906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16625 ok16625)
