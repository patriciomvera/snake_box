import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s23762 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918829990421299246) (lf 90117) (lf 90117)) (node (lf 15637749927) (lf 981896877006602316) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 972862187813437466) (lf 1679437) (lf 1679437)) (lf 1958119)) (node (node (lf 1812062219) (lf 1008926169741606919) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688749) (lf 1130491477466808342) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973368853) (lf 855780690384879664) (lf 5973368853) (lf 5973368853)) (lf 7986798679)) (node (node (lf 12147925139) (lf 9371864818334892130348) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974287171734) (lf 8117288045344570212364) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 14832853197) (lf 3162383)) (node (node (lf 1812127759) (lf 7896125296833490157620) (lf 1812127759) (lf 1812127759)) (node (lf 140749837828256) (lf 6493974571253223391252) (lf 140749837828256) (lf 140749837828256)) (lf 1908841) (lf 3318163))) (node (node (node (lf 1597579) (lf 981883683739484212) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 9371927891819419615318) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 792721499374354464) (lf 121510062301325) (lf 121510062301325)) (lf 141303419347153)) (node (node (lf 11611021453) (lf 123154228772960) (lf 11611021453) (lf 11611021453)) (node (lf 8855234388183685070992) (lf 1130522264463933472) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441649815) (lf 1153040264211398712) (lf 119311441649815) (lf 119311441649815)) (lf 2072827)) (node (node (lf 5972959257) (lf 9372026947921477763116) (lf 5972959257) (lf 5972959257)) (node (lf 12416622745) (lf 5534689832924518449166) (lf 12416622745) (lf 12416622745)) (lf 1843297) (lf 3227943)) (node (node (lf 15100813465) (lf 8486511179185817124916) (lf 15100813465) (lf 15100813465)) (node (lf 12027664485213765386246) (lf 855765297222090772) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 893003) (lf 3375473))) (node (node (node (lf 581639) (lf 1008908577555300359) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 1008926171352268890) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855844003982) (lf 8117423164328507850784) (lf 130855844003982) (lf 130855844003982)) (lf 958515)) (node (node (lf 5436088337) (lf 1144040758250029158) (lf 5436088337) (lf 5436088337)) (node (lf 33538661834773) (lf 108858295500860) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901705) (lf 7969930293024530235454) (lf 8120901705) (lf 8120901705)) (lf 2089087)) (node (node (lf 14698111123) (lf 9371783754641110941742) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 6493974567954688507918) (lf 68723570860077) (lf 68723570860077)) (lf 141302345441489) (lf 3391803)) (node (node (lf 11611185315) (lf 8043744288718243676218) (lf 11611185315) (lf 11611185315)) (node (lf 5436416071) (lf 720658407778156566) (lf 5436416071) (lf 5436416071)) (lf 2056395) (lf 3219847))) (node (node (node (lf 1253511) (lf 1144026463994478599) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122137102) (lf 1080987063925211232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085556937) (lf 1153012775078117412) (lf 123709085556937) (lf 123709085556937)) (lf 1126035163149123762)) (node (node (lf 3422724115) (lf 6862999537914772619308) (lf 3422724115) (lf 3422724115)) (node (lf 1098977826827436180) (lf 6051171644292049518604) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 9224362949183415074970) (lf 3293443)) (node (node (lf 14832279693) (lf 9298140893534214635566) (lf 14832279693) (lf 14832279693)) (node (lf 17114325167) (lf 140747018305550) (lf 17114325167) (lf 17114325167)) (lf 16443285669) (lf 3440973)) (node (node (lf 15503515811) (lf 9298167921729048674362) (lf 15503515811) (lf 15503515811)) (node (lf 14564335817) (lf 8117450180428713984022) (lf 14564335817) (lf 14564335817)) (lf 1941709) (lf 810742494416699397)))) (node (node (node (node (lf 286739) (lf 1035923578652311557) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 1008918474770874444) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140421) (lf 8117450182627737239578) (lf 51132727140421) (lf 51132727140421)) (lf 1958063)) (node (node (lf 13624254603) (lf 1080983766262743130) (lf 13624254603) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 84669039607834) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241689621) (lf 1153029268558086192) (lf 6241689621) (lf 6241689621)) (lf 16577781975)) (node (node (lf 14429659287) (lf 963864886311043116) (lf 14429659287) (lf 14429659287)) (node (lf 66524279119897) (lf 1153011673955860492) (lf 66524279119897) (lf 66524279119897)) (lf 16980386013) (lf 3162391)) (node (node (lf 221199) (lf 9371864822732938641460) (lf 221199) (lf 221199)) (node (lf 13624713411) (lf 7231844334202947633172) (lf 13624713411) (lf 13624713411)) (lf 13282160193960348811304) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 98964972961844) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 9298167937122211463254) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 8560081971703559094304) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141303419314353)) (node (node (lf 3154255887) (lf 1144037459110920197) (lf 3154255887) (lf 3154255887)) (node (lf 3959840787) (lf 90166597746724) (lf 3959840787) (lf 3959840787)) (node (lf 1108004270019068102) (lf 140750239547452) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2072701)) (node (node (lf 12416393367) (lf 6862999539014284247086) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 5903633721598635327502) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510288977) (lf 3522861)) (node (node (lf 3422871587) (lf 1035926878395613236) (lf 3422871587) (lf 3422871587)) (node (lf 118210990497987) (lf 8117423157731438084116) (lf 118210990497987) (lf 118210990497987)) (lf 909355) (lf 3482023))) (node (node (node (lf 1630343) (lf 1135009369000722439) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 1035947769116541018) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418185) (lf 7969876233336327274528) (lf 62127843418185) (lf 62127843418185)) (lf 811059)) (node (node (lf 11879456911) (lf 138547391594616) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 120952923586620) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509721) (lf 8560280146579838173246) (lf 123709622509721) (lf 123709622509721)) (lf 1153061709118554302)) (node (node (lf 120409073868947) (lf 918829989548884014) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705583) (lf 7674566188674247294990) (lf 69823216705583) (lf 69823216705583)) (lf 1013430876934635680) (lf 3350935)) (node (node (lf 12148088997) (lf 963872582892437562) (lf 12148088997) (lf 12148088997)) (node (lf 5973286981) (lf 8117288050842128351254) (lf 5973286981) (lf 5973286981)) (lf 1941613) (lf 3441021))) (node (node (node (lf 1253509) (lf 981902375571374166) (lf 1253509) (lf 1253509)) (node (lf 131403519221927) (lf 1144037459111116896) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353737) (lf 1153018272636338212) (lf 132506252353737) (lf 132506252353737)) (lf 8121131061)) (node (node (lf 12013707411) (lf 810742498980167724) (lf 12013707411) (lf 12013707411)) (node (lf 12819308695) (lf 6051198665889813790732) (lf 12819308695) (lf 12819308695)) (lf 53332555817037) (lf 3178761)) (node (node (lf 120956615032972) (lf 9298167915131978907694) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819243169) (lf 1153030365788028942) (lf 12819243169) (lf 12819243169)) (lf 134155989450916) (lf 3244369)) (node (node (lf 2751782949) (lf 1135009369001230394) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 1153040261929697302) (lf 6107537483) (lf 6107537483)) (lf 15906480301) (lf 918828890909671468)))) (node (node (node (node (lf 1335429) (lf 95665565057031) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 9372026965513663807564) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 6125057710773940551712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13577312605488510992432)) (node (node (lf 1155085) (lf 1135026961187028999) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 140754333941786) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063285182484) (lf 1153042462697816112) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 13872496543863466164312)) (node (node (lf 1677910037) (lf 981879284820557868) (lf 1677910037) (lf 1677910037)) (node (lf 1405189058262794264) (lf 1153018271025725452) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 8523620443) (lf 3244321)) (node (node (lf 516119) (lf 963869284357554228) (lf 516119) (lf 516119)) (node (lf 945866985711370435) (lf 6493992585651732906004) (lf 945866985711370435) (lf 945866985711370435)) (lf 15638257865) (lf 3260777))) (node (node (node (lf 565253) (lf 1135006071070359604) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 1080981566367072342) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854107422429315212) (lf 8560118000500578123808) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445818464107210014896)) (node (node (lf 1187857) (lf 1080990361923141637) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 882802290632196144) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270018969750) (lf 972891874627551292) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 14020088513050138345532)) (node (node (lf 14563877013) (lf 9371756733043346669614) (lf 14563877013) (lf 14563877013)) (node (lf 105015911211163) (lf 7231799294908138962958) (lf 105015911211163) (lf 105015911211163)) (lf 53332555800609) (lf 3424565)) (node (node (lf 801734203301724323) (lf 9372026952319524274228) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 127008023060679) (lf 5903651740395191353366) (lf 127008023060679) (lf 127008023060679)) (lf 109412288176133264657432618) (lf 3539315))) (node (node (node (lf 204817) (lf 981896878013235276) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 9298239996915272777818) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078722576) (lf 7969930276531855818784) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2007251)) (node (node (lf 14026940557) (lf 1144052852743716988) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 17180680252) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374549144) (lf 1153040265822011472) (lf 119311374549144) (lf 119311374549144)) (lf 17249067249)) (node (node (lf 10805797005) (lf 8265105211006091182126) (lf 10805797005) (lf 10805797005)) (node (lf 12819325103) (lf 1153009475066789902) (lf 12819325103) (lf 12819325103)) (lf 9445746396616225063072) (lf 3260741)) (node (node (lf 56628003282983) (lf 8486484160886587736122) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047159881) (lf 8117360108436166410262) (lf 7047159881) (lf 7047159881)) (lf 8389501005) (lf 3359103))) (node (node (node (lf 1384593) (lf 117656670634070) (lf 1384593) (lf 1384593)) (node (lf 105015105904783) (lf 9372081028500401651824) (lf 105015105904783) (lf 105015105904783)) (node (lf 712787) (lf 1153025969217847332) (lf 712787) (lf 712787)) (lf 2072821)) (node (node (lf 14161207443) (lf 8043618180232095678508) (lf 14161207443) (lf 14161207443)) (node (lf 12013854871) (lf 5903633720499123699724) (lf 12013854871) (lf 12013854871)) (lf 68725718605901) (lf 3293449)) (node (node (lf 4228128795) (lf 9372026949020989390894) (lf 4228128795) (lf 4228128795)) (node (lf 17248493745) (lf 8117540248023215046670) (lf 17248493745) (lf 17248493745)) (lf 108203214782563847118798886) (lf 3473749)) (node (node (lf 3288670245) (lf 8265105227498765598796) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 720660606801412122) (lf 13758980291) (lf 13758980291)) (lf 8523735143) (lf 1035922479140667397)))) (node (node (node (node (lf 1335431) (lf 1144009971319816199) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 8486484176279750525014) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 1153011675298037792) (lf 114912724082829) (lf 114912724082829)) (lf 141303419363537)) (node (node (lf 9887797121270128132100) (lf 1144034160575987719) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879686289) (lf 137999447195680) (lf 11879686289) (lf 11879686289)) (node (lf 5973401671) (lf 990893079265771576) (lf 5973401671) (lf 5973401671)) (lf 1024123)) (node (node (lf 2214797333) (lf 9298167914032467279916) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 8117423153333391573004) (lf 12416622745) (lf 12416622745)) (lf 1040481) (lf 3260709)) (node (node (lf 1319065) (lf 8855419039062914973748) (lf 1319065) (lf 1319065)) (node (lf 13758931139) (lf 6789194534027151147028) (lf 13758931139) (lf 13758931139)) (lf 1080992019110232232) (lf 3391851))) (node (node (node (lf 1613957) (lf 981886979388424197) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 1144031961552978006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040730767) (lf 972865486348320800) (lf 16040730767) (lf 16040730767)) (lf 9445818463007429755056)) (node (node (lf 2214731789) (lf 1135033558861054054) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 855785090914435128) (lf 12550824099) (lf 12550824099)) (node (lf 8120901719) (lf 140752253059132) (lf 8120901719) (lf 8120901719)) (lf 1153060609606975724)) (node (node (lf 3959644179) (lf 8264979110216524578862) (lf 3959644179) (lf 3959644179)) (node (lf 1126002723126591642) (lf 1153003977508569102) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 141302345474265) (lf 3277113)) (node (node (lf 10773096719422698307588) (lf 7896125300132025040954) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503909063) (lf 6051252714582900473878) (lf 15503909063) (lf 15503909063)) (lf 1941675) (lf 3424633))) (node (node (node (lf 598041) (lf 1135019265209892940) (lf 598041) (lf 598041)) (node (lf 34637904994319) (lf 9372081016405773746266) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948553) (lf 1153040262600785952) (lf 16174948553) (lf 16174948553)) (lf 2023603)) (node (node (lf 7674638256168252850316) (lf 8486285994806401679404) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 828761849185206420) (lf 1130522266477199422) (lf 828761849185206420) (lf 828761849185206420)) (lf 104576584816600607743361050) (lf 17248952545)) (node (node (lf 14832328845) (lf 8265123225404600696878) (lf 14832328845) (lf 14832328845)) (node (lf 17114325167) (lf 1153012773601722382) (lf 17114325167) (lf 17114325167)) (lf 15906709669) (lf 3211591)) (node (node (lf 11342766243) (lf 9371927876426256826426) (lf 11342766243) (lf 11342766243)) (node (lf 15638012103) (lf 140747555176470) (lf 15638012103) (lf 15638012103)) (lf 16980517101) (lf 3473791))) (node (node (node (lf 1646761) (lf 1144031962022789206) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 78071969841166) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 140748628918310) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 1220629) (lf 7896125292435443646508) (lf 1220629) (lf 1220629)) (node (lf 855785096216887446) (lf 1153006176397639692) (lf 855785096216887446) (lf 855785096216887446)) (lf 8389369933) (lf 3244301)) (node (node (lf 270359) (lf 8043618184630142189620) (lf 270359) (lf 270359)) (node (lf 140750240546992) (lf 5903633724897170210836) (lf 140750240546992) (lf 140750240546992)) (lf 1108016365787996358) (lf 3391835)) (node (node (lf 7046897705) (lf 9298122895628379537484) (lf 7046897705) (lf 7046897705)) (node (lf 1794251) (lf 1153011674895384602) (lf 1794251) (lf 1794251)) (lf 17114734831) (lf 1144008872278605868))))) (node (node (node (node (node (lf 286727) (lf 963865986695086126) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 9298140910026889052236) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921925) (lf 140747823611930) (lf 44535388921925) (lf 44535388921925)) (lf 16040911023)) (node (node (lf 9597722763) (lf 1008926172358901850) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688745) (lf 82470016352278) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241853509) (lf 140749300006960) (lf 6241853509) (lf 6241853509)) (lf 17114783975)) (node (node (lf 12147957909) (lf 8043744281021662281772) (lf 12147957909) (lf 12147957909)) (node (lf 1107989973884518550) (lf 1153009474932572172) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 16980353243) (lf 3195157)) (node (node (lf 4228079639) (lf 8043699249423435006004) (lf 4228079639) (lf 4228079639)) (node (lf 1597507) (lf 6789122476433113088020) (lf 1597507) (lf 1597507)) (lf 66528037642343) (lf 3514795))) (node (node (node (lf 1335443) (lf 1008905281503756340) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 8486511197877514797142) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 7010555469509138186272) (lf 130306155323533) (lf 130306155323533)) (lf 141303419347121)) (node (node (lf 13758505101) (lf 123154362990688) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 1130524463487221792) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1153042463234687032) (lf 135804250415255) (lf 135804250415255)) (lf 2089211)) (node (node (lf 5973155865) (lf 1135001672419835948) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 5903624714399380570126) (lf 34638710399003) (lf 34638710399003)) (lf 6510321753) (lf 3309863)) (node (node (lf 15100813457) (lf 1008905280631341108) (lf 15100813457) (lf 15100813457)) (node (lf 12027736542807803314182) (lf 140747420958740) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 892971) (lf 3408241))) (node (node (node (lf 1171591) (lf 1080966174076698682) (lf 1171591) (lf 1171591)) (node (lf 130304007577765) (lf 9298167939321234718810) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855843971214) (lf 8560145022098342395936) (lf 130855843971214) (lf 130855843971214)) (lf 974947)) (node (node (lf 5436219409) (lf 1135039056419192944) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 114355853721660) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901657) (lf 8117504245614475083838) (lf 8120901657) (lf 8120901657)) (lf 14093884496544902529086)) (node (node (lf 12550627467) (lf 7896125293534955274286) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 6789122473134578204686) (lf 68723570810925) (lf 68723570810925)) (lf 123709622460577) (lf 3440955)) (node (node (lf 12148056227) (lf 8265105217603160948794) (lf 12148056227) (lf 12148056227)) (node (lf 5973286983) (lf 7010483406417541988374) (lf 5973286983) (lf 5973286983)) (lf 2056363) (lf 3375485))) (node (node (node (lf 1384583) (lf 981902372551442437) (lf 1384583) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 9298240000213807661152) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353741) (lf 6789194542823244169252) (lf 132506252353741) (lf 132506252353741)) (lf 2007157)) (node (node (lf 1812127763) (lf 8043591158634331406380) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296204436) (lf 6493893502061884063756) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1126020317460381850) (lf 3326211)) (node (node (lf 87971266199692) (lf 9371927869829187059758) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819308721) (lf 8117423154432903200782) (lf 12819308721) (lf 12819308721)) (lf 134156258181316) (lf 3457357)) (node (node (lf 15503581351) (lf 9371954898024021098554) (lf 15503581351) (lf 15503581351)) (node (lf 15638077641) (lf 1153030366324899862) (lf 15638077641) (lf 15638077641)) (lf 1941677) (lf 810742499852582956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035923580733145134) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 9298167931624653324364) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 8117540254620284813338) (lf 44535388872717) (lf 44535388872717)) (lf 1974385)) (node (node (lf 10403045515) (lf 119855693889626) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914795094032) (lf 1130507970409906202) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308438262711205956) (lf 1153030368069730352) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 2023655)) (node (node (lf 14429642899) (lf 9371909854331165917228) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423310975000) (lf 1153012773467504652) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 16980353229) (lf 3211543)) (node (node (lf 516123) (lf 8043744285419708792884) (lf 516123) (lf 516123)) (node (lf 14161584323) (lf 7969714097152671875092) (lf 14161584323) (lf 14161584323)) (lf 13282196222757367775272) (lf 3457383))) (node (node (node (lf 106501) (lf 98964099989511) (lf 106501) (lf 106501)) (node (lf 33538124898341) (lf 9371954913417183887446) (lf 33538124898341) (lf 33538124898341)) (node (lf 8117504253868195217548) (lf 1153018272367902752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132506789224625)) (node (node (lf 9961448974183116652550) (lf 1144037459580928096) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482931) (lf 91266109374502) (lf 1482931) (lf 1482931)) (node (lf 972895731106496662) (lf 990899676335603772) (lf 972895731106496662) (lf 972895731106496662)) (lf 14020088513050675347548)) (node (node (lf 14563877015) (lf 8264952088618760306734) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 6493929531958414721038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6510288929) (lf 3457327)) (node (node (lf 11208532131) (lf 9298194940028278063156) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 1153025968144105492) (lf 127007083520195) (lf 127007083520195)) (lf 811083) (lf 3359091))) (node (node (node (lf 204807) (lf 1144016568860000314) (lf 204807) (lf 204807)) (node (lf 1062946280693907596) (lf 9298194960918998990938) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 8117450185926272122912) (lf 62128917192781) (lf 62128917192781)) (lf 679987)) (node (node (lf 14026940559) (lf 139646903238776) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 138003473989692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866687688) (lf 1153042463637340222) (lf 123159866687688) (lf 123159866687688)) (lf 1148555360443678910)) (node (node (lf 120409073868939) (lf 9298077843139431333934) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341883) (lf 7969714093854136991758) (lf 8523341883) (lf 8523341883)) (lf 1153045214430691488) (lf 3547567)) (node (node (lf 12148121765) (lf 9298122885732774887482) (lf 12148121765) (lf 12148121765)) (node (lf 7047028805) (lf 8560009908611962896406) (lf 7047028805) (lf 7047028805)) (lf 8389533805) (lf 3473789))) (node (node (node (lf 1384581) (lf 1008923973335646294) (lf 1384581) (lf 1384581)) (node (lf 105015240155279) (lf 9372081019704308629600) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353681) (lf 7010591500505180471332) (lf 132506252353681) (lf 132506252353681)) (lf 1024117)) (node (node (lf 14161191059) (lf 9297969755648862617644) (lf 14161191059) (lf 14161191059)) (node (lf 12416508055) (lf 6493920523659648335884) (lf 12416508055) (lf 12416508055)) (lf 68725987057755) (lf 3211529)) (node (node (lf 120957017686156) (lf 9371954891426951331886) (lf 120957017686156) (lf 120957017686156)) (node (lf 17248542897) (lf 7969930266636251168782) (lf 17248542897) (lf 17248542897)) (lf 134156257886372) (lf 3342673)) (node (node (lf 3288670247) (lf 1144016568390189114) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 8560280124589605617686) (lf 6107521091) (lf 6107521091)) (lf 7584211047) (lf 963864887183458348)))) (node (node (node (node (lf 1597573) (lf 1135002772535476270) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 1144026463994839116) (lf 3959791659) (lf 3959791659)) (node (lf 100344237589254090412032012) (lf 6493992592248802672672) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13577312605488510795824)) (node (node (lf 9887652990688889487364) (lf 1135026961925505114) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702697) (lf 792721501991600160) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262308438036) (lf 1153049059767681072) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 13872496543863466164280)) (node (node (lf 2214797335) (lf 9298140892434703007788) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 828739301277106188) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 794715) (lf 3178789)) (node (node (lf 516111) (lf 9371909858729212428340) (lf 516111) (lf 516111)) (node (lf 1613893) (lf 7010501419716539875348) (lf 1613893) (lf 1613893)) (lf 132506789404873) (lf 3309929))) (node (node (node (lf 1155205) (lf 1135006070465789959) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 9298239994716249522262) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898083468) (lf 1153022670414479392) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8892402629997261095088)) (node (node (lf 1140973581) (lf 126451891093509) (lf 1140973581) (lf 1140973581)) (node (lf 1532083) (lf 140754334122032) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 140751447654460) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852565098911132447113276)) (node (node (lf 14563942553) (lf 7527109347266800336942) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078634) (lf 7969669057857863204878) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 53332555735073) (lf 3178809)) (node (node (lf 1351717) (lf 1135006070466347060) (lf 1351717) (lf 1351717)) (node (lf 14430036163) (lf 693636810013884438) (lf 14430036163) (lf 14430036163)) (lf 1958125) (lf 3252619))) (node (node (node (lf 335889) (lf 1035940071326973957) (lf 335889) (lf 335889)) (node (lf 26941189349415) (lf 9372026973210245202010) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206733) (lf 8117504229121800667168) (lf 15101206733) (lf 15101206733)) (lf 2007219)) (node (node (lf 11879587985) (lf 1144052852877934716) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 17181925436) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905540248) (lf 1153042464845299792) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17249067233)) (node (node (lf 14832378011) (lf 8855401021365870575662) (lf 14832378011) (lf 14832378011)) (node (lf 17114325179) (lf 6493992582353198022670) (lf 17114325179) (lf 17114325179)) (lf 843875) (lf 3293509)) (node (node (lf 10846892702916925472774) (lf 8855419042361449857082) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 1153018271696814102) (lf 13490512069) (lf 13490512069)) (lf 8389500973) (lf 3383707))) (node (node (node (lf 1646737) (lf 117656804851798) (lf 1646737) (lf 1646737)) (node (lf 105015105872015) (lf 1144052852273938552) (lf 105015105872015) (lf 105015105872015)) (node (lf 745555) (lf 1153040262869221412) (lf 745555) (lf 745555)) (lf 16980549813)) (node (node (lf 12013756563) (lf 8264979109117012951084) (lf 12013756563) (lf 12013756563)) (node (lf 12819161239) (lf 7231799293808627335180) (lf 12819161239) (lf 12819161239)) (lf 6510321741) (lf 3326217)) (node (node (lf 270363) (lf 1135002771931463726) (lf 270363) (lf 270363)) (node (lf 17248493729) (lf 1153040261392826382) (lf 17248493729) (lf 17248493729)) (lf 108203214782563297027211302) (lf 3490133)) (node (node (lf 3825541157) (lf 8486466156383682871372) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 7010483408616565243930) (lf 14698520779) (lf 14698520779)) (lf 7449927727) (lf 1080958477495304236)))) (node (node (node (node (lf 1597575) (lf 837768495663366196) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 8855419057754612645974) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849541) (lf 6494001599448057430048) (lf 121509793849541) (lf 121509793849541)) (lf 141303419363505)) (node (node (lf 9887797121270329483268) (lf 1144034161180262490) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 855771896774901792) (lf 16174686381) (lf 16174686381)) (node (lf 5973401623) (lf 140749836877880) (lf 5973401623) (lf 5973401623)) (lf 1040507)) (node (node (lf 3825410069) (lf 9371954890327439704108) (lf 3825410069) (lf 3825410069)) (node (lf 1515689) (lf 1153025967607234572) (lf 1515689) (lf 1515689)) (lf 745559) (lf 3309861)) (node (node (lf 15100813465) (lf 981883682867068980) (lf 15100813465) (lf 15100813465)) (node (lf 13758963909) (lf 792714902304587796) (lf 13758963909) (lf 13758963909)) (lf 909421) (lf 3441003))) (node (node (node (lf 122887) (lf 981886982274367546) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 9372081014206750490710) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130855844004038) (lf 140748226265120) (lf 130855844004038) (lf 130855844004038)) (lf 974965)) (node (node (lf 3288473613) (lf 1135033558256893959) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 104460248924220) (lf 12550824083) (lf 12550824083)) (node (lf 6510288969) (lf 140753058463804) (lf 6510288969) (lf 6510288969)) (lf 1153060609606975708)) (node (node (lf 3959644171) (lf 8855274920576303972398) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 5903651735997144842254) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 123709890961569) (lf 3309881)) (node (node (lf 10773132748219717271556) (lf 8043699252721969889338) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486466154191170060422) (lf 6125039690877872898070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056431) (lf 3449251))) (node (node (node (lf 598057) (lf 1135019265344110668) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 1035951067651424352) (lf 34637770711055) (lf 34637770711055)) (node (lf 16175079633) (lf 8560280130087163756576) (lf 16175079633) (lf 16175079633)) (lf 2056403)) (node (node (lf 1204243) (lf 783720901215895596) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 1130522267685158992) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1126020867820241098) (lf 1157564759124345056)) (node (node (lf 10805747853) (lf 8486484154289517969454) (lf 10805747853) (lf 10805747853)) (node (lf 12819325103) (lf 792711603769704462) (lf 12819325103) (lf 12819325103)) (lf 16443580613) (lf 3293511)) (node (node (lf 15503532199) (lf 8486511182484352008250) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 8117423158830949711894) (lf 14027399365) (lf 14027399365)) (lf 16175177933) (lf 3539327))) (node (node (node (lf 7379454317793767374980) (lf 1144031962157006934) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 140754333843470) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 1153042462026727462) (lf 14698569923) (lf 14698569923)) (lf 8121147479)) (node (node (lf 3556941843) (lf 8043699245025388494892) (lf 3556941843) (lf 3556941843)) (node (lf 1107989974287270054) (lf 720652910220017676) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 123709890977997) (lf 3260685)) (node (node (lf 4228128783) (lf 8264979113515059462196) (lf 4228128783) (lf 4228128783)) (node (lf 140750240546976) (lf 1153003977911222292) (lf 140750240546976) (lf 140750240546976)) (lf 1108016365787996326) (lf 3440987)) (node (node (lf 11342766245) (lf 9371909871923351961676) (lf 11342766245) (lf 11342766245)) (node (lf 1663115) (lf 1153018271965249562) (lf 1663115) (lf 1663115)) (lf 1974511) (lf 1144008871808172039))))) (node (node (node (node (node (lf 155659) (lf 981880385204600878) (lf 155659) (lf 155659)) (node (lf 12416524453) (lf 9371927886321861476428) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140427) (lf 8117423161029972967450) (lf 51132727140427) (lf 51132727140427)) (lf 2089199)) (node (node (lf 10403029131) (lf 1035947767908483077) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 1130517865746268182) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241853461) (lf 8117423173124600873008) (lf 6241853461) (lf 6241853461)) (lf 17114783959)) (node (node (lf 810731505810817156) (lf 8265105209906579554348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 6493992581253686394892) (lf 1515577) (lf 1515577)) (lf 139103322218701) (lf 3277077)) (node (node (lf 221207) (lf 8265060178308352278580) (lf 221207) (lf 221207)) (node (lf 4765294659) (lf 720657308266528788) (lf 4765294659) (lf 4765294659)) (lf 66528037642313) (lf 3359079))) (node (node (node (lf 1597587) (lf 1035926877187244037) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 8855446079352376918102) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 7969786161343779700768) (lf 121509793800333) (lf 121509793800333)) (lf 132507057660081)) (node (node (lf 13758734477) (lf 1135030260326170720) (lf 13758734477) (lf 13758734477)) (node (lf 3959857203) (lf 140754333990944) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 972881979022753852) (lf 118211661586583) (lf 118211661586583)) (lf 2056411)) (node (node (lf 10268893333) (lf 1144008871808794668) (lf 10268893333) (lf 10268893333)) (node (lf 34638576115739) (lf 1153002877996924942) (lf 34638576115739) (lf 34638576115739)) (lf 6510321745) (lf 3326247)) (node (node (lf 2617548835) (lf 9298167918430513791028) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 7231979442191768993812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 909411) (lf 3441009))) (node (node (node (lf 1237127) (lf 1135009369000722437) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 9371954915616207143002) (lf 130304007577741) (lf 130304007577741)) (node (lf 130855441318030) (lf 1153025968949411872) (lf 130855441318030) (lf 130855441318030)) (lf 974899)) (node (node (lf 9731956877) (lf 1144046255673950320) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 118753900298300) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048137830297584074776) (lf 8117540274411494113342) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1153061709118619886)) (node (node (lf 14698111115) (lf 8043699246124900122670) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 7010483402019495477262) (lf 1564735) (lf 1564735)) (lf 141302345441441) (lf 3473723)) (node (node (lf 99517413531813) (lf 8486466146488078221370) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028807) (lf 7231844335302459260950) (lf 7047028807) (lf 7047028807)) (lf 1663147) (lf 3391869))) (node (node (node (lf 1646727) (lf 981902375437156438) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 9372026976508780085344) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085556881) (lf 792723698397610020) (lf 123709085556881) (lf 123709085556881)) (lf 8389599349)) (node (node (lf 10134659219) (lf 8264952087519248678956) (lf 10134659219) (lf 10134659219)) (node (lf 12416606359) (lf 639588116927201292) (lf 12416606359) (lf 12416606359)) (lf 1810525) (lf 3416479)) (node (node (lf 120957017735316) (lf 8486511175887282241582) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819308705) (lf 1153025967741452302) (lf 12819308705) (lf 12819308705)) (lf 134156258181284) (lf 3539277)) (node (node (lf 8486285992611741450374) (lf 9371981919621785370682) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 8117504223624242528278) (lf 15638143177) (lf 15638143177)) (lf 16980484301) (lf 810742494416699399)))) (node (node (node (node (lf 1138821) (lf 1080959577006932014) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 9371954907919625748556) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140365) (lf 1153040262198132762) (lf 51132727140365) (lf 51132727140365)) (lf 62129454063665)) (node (node (lf 11476787339) (lf 1135026961187028997) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 1130517866014703642) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544200349672228290580) (lf 1153035865627951152) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 2023639)) (node (node (lf 963853893275631750) (lf 8265123224305089069100) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1405189058262892584) (lf 792710504258076684) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 1135030266232520908) (lf 3293463)) (node (node (lf 4228046863) (lf 8265105214304626065460) (lf 4228046863) (lf 4228046863)) (node (lf 14161600707) (lf 8117288049742616723476) (lf 14161600707) (lf 14161600707)) (lf 108807751488355205487591464) (lf 3178857))) (node (node (node (lf 172037) (lf 98965107179572) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 8855473100950141190230) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707800064226900869260) (lf 828750296393383968) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141303419117745)) (node (node (lf 11745239183) (lf 1144037459110920199) (lf 11745239183) (lf 11745239183)) (node (lf 12550840499) (lf 96763667513392) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068054) (lf 140750642249788) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 14020088513050675347516)) (node (node (lf 10805780629) (lf 810743598491795502) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 6789077437138304417806) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6510223393) (lf 3244337)) (node (node (lf 11476967587) (lf 9371981916323250487348) (lf 11476967587) (lf 11476967587)) (node (lf 14430052551) (lf 1153040261795479572) (lf 14430052551) (lf 14430052551)) (lf 811051) (lf 3391859))) (node (node (node (lf 204805) (lf 1144016568389681159) (lf 204805) (lf 204805)) (node (lf 1062944631225090188) (lf 9371981937213971415130) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418129) (lf 1153029267484344352) (lf 62127843418129) (lf 62127843418129)) (lf 111830139851395718072385586)) (node (node (lf 10805715085) (lf 139646433427463) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 127550328954940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008925627905540248) (lf 1153042464174211142) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17249067261)) (node (node (lf 981886983751221386) (lf 9371864819434403758126) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341871) (lf 8117288046444081840142) (lf 8523341871) (lf 8523341871)) (lf 1153045214430625952) (lf 3178821)) (node (node (lf 6641602578041397330052) (lf 9371909862027747311674) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 1153009475603660822) (lf 5973352521) (lf 5973352521)) (lf 7584194637) (lf 3506557))) (node (node (node (lf 1646725) (lf 1035945568885194757) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 9372081023002843512934) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609772716176) (lf 855774093315112996) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8389566517)) (node (node (lf 10403111059) (lf 9371756731943835041836) (lf 10403111059) (lf 10403111059)) (node (lf 16577405079) (lf 6789068428839538032652) (lf 16577405079) (lf 16577405079)) (lf 6241869901) (lf 3227913)) (node (node (lf 2214813719) (lf 8855473078959908634670) (lf 2214813719) (lf 2214813719)) (node (lf 17248542881) (lf 8117504219226196017166) (lf 17248542881) (lf 17248542881)) (lf 57731273252903) (lf 3375445)) (node (node (lf 3825541159) (lf 9372080998813587701818) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 1153042460952985622) (lf 6107521035) (lf 6107521035)) (lf 8523751535) (lf 981879285692973100)))) (node (node (node (node (lf 1138823) (lf 1144009971319816197) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 9372081008709192351820) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939107644646129676) (lf 6789140497428692369440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13577312605488242360368)) (node (node (lf 9887797105876965343236) (lf 1144034160575987717) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686383) (lf 1130500274231050272) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711091220) (lf 855785088431390776) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 13872496543863466033208)) (node (node (lf 3825410071) (lf 9371927868729675431980) (lf 3825410071) (lf 3825410071)) (node (lf 1515701) (lf 855760899175579660) (lf 1515701) (lf 1515701)) (lf 8523620439) (lf 3195173)) (node (node (lf 1318945) (lf 8265123228703135580212) (lf 1318945) (lf 1318945)) (node (lf 11953832472922519257092) (lf 1153011674492731412) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16175145161) (lf 3342697))) (node (node (node (lf 1220741) (lf 1144013270325116980) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 9372026971011221946454) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027415695) (lf 855771894291857440) (lf 14027415695) (lf 14027415695)) (lf 9445818464107209818288)) (node (node (lf 2214731791) (lf 126452763656294) (lf 2214731791) (lf 2214731791)) (node (lf 1466531) (lf 101161714024504) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 990910671452045372) (lf 1777753) (lf 1777753)) (lf 14020088509751603462204)) (node (node (lf 14564139161) (lf 7896044228741662457902) (lf 14564139161) (lf 14564139161)) (node (lf 1126004372998078618) (lf 8117243010447808053262) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 53332287299617) (lf 3211577)) (node (node (lf 29140078370853) (lf 1144013269855305780) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777987) (lf 7010456384819777716246) (lf 15503777987) (lf 15503777987)) (lf 2056429) (lf 3375481))) (node (node (node (lf 598033) (lf 1080976069681348684) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 1135026961187274842) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948557) (lf 1153035864554209312) (lf 16174948557) (lf 16174948557)) (lf 2056439)) (node (node (lf 14027071633) (lf 6641611587432091074604) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 1130517868430622782) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866572952) (lf 1153042465382170712) (lf 123159866572952) (lf 123159866572952)) (lf 17249050865)) (node (node (lf 10403094669) (lf 963865985822670894) (lf 10403094669) (lf 10403094669)) (node (lf 1564847) (lf 738668408241160206) (lf 1564847) (lf 1564847)) (lf 811075) (lf 3342661)) (node (node (lf 88859811084653856798556166) (lf 981886981401952314) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 855766396733718550) (lf 14027399367) (lf 14027399367)) (lf 7315497005) (lf 3408255))) (node (node (node (lf 1384601) (lf 1135024762768031830) (lf 1384601) (lf 1384601)) (node (lf 7010555477762724118670) (lf 16845135932) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 1153018272770555942) (lf 14698602707) (lf 14698602707)) (lf 2007221)) (node (node (lf 14161240211) (lf 837764096744439852) (lf 14161240211) (lf 14161240211)) (node (lf 16577454231) (lf 7674521151578461880332) (lf 16577454231) (lf 16577454231)) (lf 8389402717) (lf 3178765)) (node (node (lf 2214780943) (lf 1144009971320422446) (lf 2214780943) (lf 2214780943)) (node (lf 17248428193) (lf 1153042460416114702) (lf 17248428193) (lf 17248428193)) (lf 131407277777063) (lf 3277145)) (node (node (lf 3825606697) (lf 8855401037858544992332) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 8117288053041151606810) (lf 13758980235) (lf 13758980235)) (lf 8523735087) (lf 1135001673023848492)))) (node (node (node (node (lf 1204363) (lf 918833288956182580) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 981902374564741206) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 1153012774809681952) (lf 121509793849485) (lf 121509793849485)) (lf 132507191877809)) (node (node (lf 11610988683) (lf 1035951066443415557) (lf 11610988683) (lf 11610988683)) (node (lf 16174686377) (lf 1130507970812559392) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 8117423177522647384120) (lf 48934106488855) (lf 48934106488855)) (lf 1007707)) (node (node (lf 5972893717) (lf 9298194935630231552044) (lf 5972893717) (lf 5972893717)) (node (lf 1515673) (lf 1153040261258608652) (lf 1515673) (lf 1515673)) (lf 1040475) (lf 3162407)) (node (node (lf 1319057) (lf 9298140896832749518900) (lf 1319057) (lf 1319057)) (node (lf 918844288368394372) (lf 1153018271562596372) (lf 918844288368394372) (lf 918844288368394372)) (lf 893027) (lf 3457387))) (node (node (node (lf 188423) (lf 981886979388424199) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 8486511200076538052698) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362766901390) (lf 7674701306558673305632) (lf 114362766901390) (lf 114362766901390)) (lf 958563)) (node (node (lf 5435957261) (lf 1144040757645852677) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 138001460478012) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 7969876249829001691198) (lf 8120967257) (lf 8120967257)) (lf 1153060609606910172)) (node (node (lf 6107389979) (lf 837765196256067630) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504365) (lf 7010456380421731205134) (lf 33539064504365) (lf 33539064504365)) (lf 141302345474257) (lf 3326265)) (node (node (lf 10773132750418941878276) (lf 8265060181606887161914) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1646665) (lf 6493974572352735019030) (lf 1646665) (lf 1646665)) (lf 1958091) (lf 3473785))) (node (node (node (lf 79791760605869320014184452) (lf 1144026463994478597) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 9298194964217533874272) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206673) (lf 1153042461624074272) (lf 15101206673) (lf 15101206673)) (lf 2056371)) (node (node (lf 1543675923) (lf 9297942734051098345516) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319124) (lf 140754334384208) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1126020867820241050) (lf 3162371)) (node (node (lf 14832378005) (lf 8855419035764380090414) (lf 14832378005) (lf 14832378005)) (node (lf 17114325179) (lf 1153018271159943182) (lf 17114325179) (lf 17114325179)) (lf 16443580581) (lf 3342663)) (node (node (lf 11745419427) (lf 8855446063959214129210) (lf 11745419427) (lf 11745419427)) (node (lf 14564270277) (lf 1153025968278323222) (lf 14564270277) (lf 14564270277)) (lf 16175177901) (lf 126452897726469))) (node (node (node (lf 1006739467) (lf 1008926169741606917) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 81370504724500) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 828759092486406192) (lf 14698569875) (lf 14698569875)) (lf 8523800679)) (node (node (lf 10182836929063844724740) (lf 8265060173910305767468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989974287270038) (lf 7231844329804901122060) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 139103322218715) (lf 3293453)) (node (node (lf 270351) (lf 837768494790950964) (lf 270351) (lf 270351)) (node (lf 140750240481440) (lf 8117261028144852451348) (lf 140750240481440) (lf 140750240481440)) (lf 1108013067185733798) (lf 3473755)) (node (node (lf 11879653543) (lf 8265123241897275113548) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 1153022670011826202) (lf 14698504387) (lf 14698504387)) (lf 16175194287) (lf 810743599364210734))))) (node (node (node (node (node (lf 286731) (lf 1008901983103090734) (lf 286731) (lf 286731)) (node (lf 15637749925) (lf 8486511192379956658252) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 1153025968546758682) (lf 44535388921869) (lf 44535388921869)) (lf 17114718383)) (node (node (lf 11476770955) (lf 1035947769988956250) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672337) (lf 1130491477735243802) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973254165) (lf 1153025970023153712) (lf 5973254165) (lf 5973254165)) (lf 2089207)) (node (node (lf 10256777027746147745798) (lf 8855401020266358947884) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279119913) (lf 7010501415318493364236) (lf 66524279119913) (lf 66524279119913)) (lf 15101305037) (lf 3293461)) (node (node (lf 4228079631) (lf 918833288083767348) (lf 4228079631) (lf 4228079631)) (node (lf 13356277955) (lf 7010483405318030360596) (lf 13356277955) (lf 13356277955)) (lf 66528037642281) (lf 3408231))) (node (node (node (lf 1597603) (lf 1080962875541815348) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 1008923972329013334) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 8117360113933724549152) (lf 130306960629901) (lf 130306960629901)) (lf 141303419314385)) (node (node (lf 7527046280383705464964) (lf 1135030260460388448) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 792723701014855716) (lf 3959840803) (lf 3959840803)) (node (lf 135804116066455) (lf 990896377800671292) (lf 135804116066455) (lf 135804116066455)) (lf 2056379)) (node (node (lf 10805780631) (lf 9372080991117006307372) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 5682272792713718054926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510321697) (lf 3457325)) (node (node (lf 2886000675) (lf 9371954894725486215220) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 7969849205141493235732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 909387) (lf 3457393))) (node (node (node (lf 1368199) (lf 1135009369605242938) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 8855473103149164445786) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 7674728328156437577760) (lf 1712209) (lf 1712209)) (lf 811091)) (node (node (lf 10805715087) (lf 1144046255808168048) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 138003205521468) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 1153040264614051902) (lf 123709622509769) (lf 123709622509769)) (lf 9445881521099734106302)) (node (node (lf 14698373275) (lf 8265060175009817395246) (lf 14698373275) (lf 14698373275)) (node (lf 4228341807) (lf 7231844330904412749838) (lf 4228341807) (lf 4228341807)) (lf 141302345375905) (lf 3522875)) (node (node (lf 11611218085) (lf 8855401027962940342330) (lf 11611218085) (lf 11611218085)) (node (lf 5436416069) (lf 7969714098252183502870) (lf 5436416069) (lf 5436416069)) (lf 1126030764565676202) (lf 3416479))) (node (node (node (lf 1187973) (lf 981902372551442439) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 1135030259722158176) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579089) (lf 7010555471708161441828) (lf 132505178579089) (lf 132505178579089)) (lf 991349)) (node (node (lf 10403094675) (lf 8486313016404165951532) (lf 10403094675) (lf 10403094675)) (node (lf 12819308711) (lf 1152999579327774732) (lf 12819308711) (lf 12819308711)) (lf 6510321755) (lf 3383707)) (node (node (lf 120957017735308) (lf 1008901982096457774) (lf 120957017735308) (lf 120957017735308)) (node (lf 17248542905) (lf 1153029266276384782) (lf 17248542905) (lf 17248542905)) (lf 129757942939812) (lf 3178833)) (node (node (lf 1384489) (lf 9372026955618059157562) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1153035863883120662) (lf 1663051) (lf 1663051)) (lf 16980484269) (lf 837764097616855084)))) (node (node (node (node (lf 1204357) (lf 95666438078510) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 9371981929517390020684) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 1153042461221421082) (lf 51132458639373) (lf 51132458639373)) (lf 13577312605488510992464)) (node (node (lf 13624270987) (lf 1135026961791287386) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 1130522264061280282) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262711205908) (lf 1153040263674527792) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 66527500640313)) (node (node (lf 1253401) (lf 8855419034664868462636) (lf 1253401) (lf 1253401)) (node (lf 11511308765289616048152) (lf 7010555458514021908492) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 6510305367) (lf 3211553)) (node (node (lf 188431) (lf 8855401024664405458996) (lf 188431) (lf 188431)) (node (lf 14161633475) (lf 1153009475469443092) (lf 14161633475) (lf 14161633475)) (lf 16175145191) (lf 3211625))) (node (node (node (lf 303109) (lf 1135006070465789957) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 1035945570093285462) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 7674674284960909033504) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9445818464107210014928)) (node (node (lf 783705509597364358) (lf 1144037459715145824) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170915) (lf 855780692867924016) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 140750776483900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675216444)) (node (node (lf 12416393365) (lf 9297969756748374245422) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 7010438366023221690382) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 53332555800657) (lf 3309873)) (node (node (lf 11476983971) (lf 1080962874669400116) (lf 11476983971) (lf 11476983971)) (node (lf 15503794375) (lf 1153042460818767892) (lf 15503794375) (lf 15503794375)) (lf 614443) (lf 3424627))) (node (node (node (lf 335877) (lf 963882479503720524) (lf 335877) (lf 335877)) (node (lf 1062946280693858444) (lf 1080983765390327898) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632368042000) (lf 1153030366995988512) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023669)) (node (node (lf 11879456909) (lf 139647037456504) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 138004279394364) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159866687640) (lf 8117540284307098763344) (lf 123159866687640) (lf 123159866687640)) (lf 141304358904033)) (node (node (lf 10805797013) (lf 8043744282121173909550) (lf 10805797013) (lf 10805797013)) (node (lf 1564859) (lf 8560009904213916385294) (lf 1564859) (lf 1564859)) (lf 1153045214162190496) (lf 3227973)) (node (node (lf 1368103) (lf 8265123232001670463546) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1153011674626949142) (lf 7047094345) (lf 7047094345)) (lf 7584194605) (lf 3539325))) (node (node (node (lf 1253521) (lf 117655797940229) (lf 1253521) (lf 1253521)) (node (lf 96218744414351) (lf 1144046255204139120) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 140748494700580) (lf 1728595) (lf 1728595)) (lf 958517)) (node (node (lf 12013723795) (lf 7896044227642150830124) (lf 12013723795) (lf 12013723795)) (node (lf 12819259543) (lf 666609714691473420) (lf 12819259543) (lf 12819259543)) (lf 8389369947) (lf 3260681)) (node (node (lf 2214813711) (lf 9371981913024715604014) (lf 2214813711) (lf 2214813711)) (node (lf 12416589985) (lf 1153035863346249742) (lf 12416589985) (lf 12416589985)) (lf 108203214782563847118798918) (lf 3424597)) (node (node (lf 7046766631) (lf 8043744298613848326220) (lf 7046766631) (lf 7046766631)) (node (lf 1679563) (lf 1153049058022850582) (lf 1679563) (lf 1679563)) (lf 7584210991) (lf 1008900883457245228)))) (node (node (node (node (lf 1204359) (lf 1144009971790233646) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 8265123247394833252438) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 738678303845810208) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507192074449)) (node (node (lf 81000834017446539126980612) (lf 1144034161046044762) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686313) (lf 87967574491168) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 972878680487854136) (lf 1761367) (lf 1761367)) (lf 13872496542763149099064)) (node (node (lf 5972893719) (lf 1008900882584829996) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 140746884087820) (lf 12416622761) (lf 12416622761)) (lf 794711) (lf 3227941)) (node (node (lf 1297089471455625232) (lf 8486484157588052852788) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13490495683) (lf 1153012774004375572) (lf 13490495683) (lf 13490495683)) (lf 16175145129) (lf 3359083))) (node (node (node (lf 1351813) (lf 918836587491065914) (lf 1351813) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 1135024762164019286) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027382927) (lf 936836688792485920) (lf 14027382927) (lf 14027382927)) (lf 9445818464106941382832)) (node (node (lf 5435957263) (lf 1135033558256893957) (lf 5435957263) (lf 5435957263)) (node (lf 1466515) (lf 138001057808440) (lf 1466515) (lf 1466515)) (node (lf 6510288983) (lf 140751984590908) (lf 6510288983) (lf 6510288983)) (lf 141304224653533)) (node (node (lf 1269787) (lf 8043618181331607306286) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 8559964868217642598414) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 123709890961617) (lf 3227961)) (node (node (lf 88253503491431971867082756) (lf 9372080995515052818484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 1153006177068728342) (lf 127008023044291) (lf 127008023044291)) (lf 1941707) (lf 3408249))) (node (node (node (lf 335897) (lf 112159112495180) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 1144034160576233562) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 8117540257918819696672) (lf 15101206729) (lf 15101206729)) (lf 2023635)) (node (node (lf 14027202705) (lf 6862972516317008347180) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 972881979761164350) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107586635) (lf 1153049062720471132) (lf 6107586635) (lf 6107586635)) (lf 17249050849)) (node (node (lf 14832328853) (lf 9371909855430677545006) (lf 14832328853) (lf 14832328853)) (node (lf 2089151) (lf 1153011674090078222) (lf 2089151) (lf 2089151)) (lf 811043) (lf 3162439)) (node (node (lf 10847144904496058220550) (lf 9298140900131284402234) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 990874387568099350) (lf 14564270279) (lf 14564270279)) (lf 1974509) (lf 3441023))) (node (node (node (lf 1646745) (lf 1135024762902249558) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651750) (lf 76972458213388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1153022670817132582) (lf 14430134467) (lf 14430134467)) (lf 8523817079)) (node (node (lf 7748434236364146507923) (lf 9371783753541599313964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577257623) (lf 8117243009348296425484) (lf 16577257623) (lf 16577257623)) (lf 68725987057741) (lf 3195149)) (node (node (lf 4228128791) (lf 9372080992216517935150) (lf 4228128791) (lf 4228128791)) (node (lf 104465954111648) (lf 1153049057485979662) (lf 104465954111648) (lf 104465954111648)) (lf 128108608413863) (lf 3359067)) (node (node (lf 7046832169) (lf 963882478497087564) (lf 7046832169) (lf 7046832169)) (node (lf 1663171) (lf 1153009475872096282) (lf 1663171) (lf 1663171)) (lf 16175194343) (lf 1144008871808172037)))) (node (node (node (node (lf 1335435) (lf 963869285229969460) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 9298140915524447191126) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 6789194540624220913696) (lf 114912724033677) (lf 114912724033677)) (lf 132507057856721)) (node (node (lf 13758472331) (lf 1080987064797626464) (lf 13758472331) (lf 13758472331)) (node (lf 16174686353) (lf 1130517866417356832) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 1153025970560024632) (lf 119311441748119) (lf 119311441748119)) (lf 1007675)) (node (node (lf 3825475609) (lf 9371981911925203976236) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 1153042460281896972) (lf 12416622761) (lf 12416622761)) (lf 1040471) (lf 3211559)) (node (node (lf 1843361) (lf 9371927873127721943092) (lf 1843361) (lf 1843361)) (node (lf 1630279) (lf 7010591491709087449108) (lf 1630279) (lf 1630279)) (lf 1007725) (lf 3285391))) (node (node (node (lf 319495) (lf 1008908577555300357) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 8855446081551400173658) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074081079438) (lf 7969849211738563002400) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 958547)) (node (node (lf 3288604689) (lf 1144040758115811430) (lf 3288604689) (lf 3288604689)) (node (lf 31339638579221) (lf 107758783856700) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288921) (lf 8117450202418946539582) (lf 6510288921) (lf 6510288921)) (lf 1139548161054703836)) (node (node (lf 12550627475) (lf 9297996778346138517550) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 1153006176531857422) (lf 68723570860085) (lf 68723570860085)) (lf 141302345474209) (lf 3359035)) (node (node (lf 99517413499043) (lf 9371864826031473524794) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 6789122477532624715798) (lf 4899528773) (lf 4899528773)) (lf 1958059) (lf 3187075))) (node (node (node (lf 1187975) (lf 1144026464464650316) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 9371981940512506298464) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948497) (lf 1153049058693939232) (lf 16174948497) (lf 16174948497)) (lf 1728691)) (node (node (lf 1812111379) (lf 9371729710346070769708) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 140754334482524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1126020867820175514) (lf 3195139)) (node (node (lf 14832377997) (lf 981880384332185646) (lf 14832377997) (lf 14832377997)) (node (lf 140200551866543) (lf 1153022669206519822) (lf 140200551866543) (lf 140200551866543)) (lf 15637979301) (lf 3375437)) (node (node (lf 127005338427555) (lf 1008908579166224442) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 7674728322658879438870) (lf 15638012101) (lf 15638012101)) (lf 2072813) (lf 783720902088310828))) (node (node (node (lf 1812045835) (lf 1008926172224684122) (lf 1812045835) (lf 1812045835)) (node (lf 26941189365801) (lf 855765299705135124) (lf 26941189365801) (lf 26941189365801)) (node (lf 981902380672499858) (lf 1153022671488221232) (lf 981902380672499858) (lf 981902380672499858)) (lf 8523800663)) (node (node (lf 10268876947) (lf 9298077842039919706156) (lf 10268876947) (lf 10268876947)) (node (lf 1107986675349635222) (lf 7674566187574735667212) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 15101305051) (lf 3326221)) (node (node (lf 516129) (lf 9371783757939645825076) (lf 516129) (lf 516129)) (node (lf 1153025970560958624) (lf 6051252713483388846100) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 1108016365720617126) (lf 3539291)) (node (node (lf 12416524455) (lf 8855419052257054507084) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 855768595756974106) (lf 14698504331) (lf 14698504331)) (lf 17114718439) (lf 837765197128482862))))))
set_option maxRecDepth 524288 in
private def p23762 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33c23e8c5fb08b618d239fc6ad1a821f42373c6e70e7d36de14d824e8fb71f6c6bb4da5879a369402e4db580ba369404d4db38bf21b1a6d8c5fb08b618ba6d7c2b305f536b62f8856e8ddb1ecc376805c9b2b01746ca81b68f8f04a403d47098f7e1c223d6c7c70f5a1932381c7c10e0536ae2788a0c9b530cfc4794da791da0cfc47b4da58dee1baa6d1c711032d368627c89fc9b3f367c27384ed1415367e52184f3140511ae235807a8f5f1eec3d7864c8e031efc3804d9d8f161d1237bc7c10ded366e09980d300f51f8e1a0833f0fc5366606a807a9b2f11542864d958e2a1baa38bc7b30e2d364e065807a9b2304d403d4d8f853e0a7403d4d8d84260d041954279852217f413c4d6986060bec0768129021933ce27085c708fa11ec10e897d843200a235bc7470e961dfa358c6a30d0617fc36341498d6205244be433386661b1a358c6b10d6e26cc6b4850313351ac62db85b51ad2266c67989910d6216cc26d86570d8a3642679cd6913361adc4d985b70b6a11d46794d698d6216d42d9851b132235a46c3c51d1369339e06b807a935f1d2c3a346b78d6e361a3c5c7a90f151ade34f85c906821adc3e987c30cd61ab235bc21306821a7c2da873f0d6e26d41a5832b026e339a35bc6b10b6a16cc34383570d8d1ac66c689b50d6214744cd46b19b1a26d435886b70b6e16d436b89a30a2a136c23a89908d6336342db85b513661ac447485dd0db6364c4c8847509fe136a3e8c7d10e7e1b0e34d86c30c8a0c9a358cd8d136a05244be82130682363c3588d950bda175c4d74d958f861f4c39f8d8d136a05244be869b1b2a19141a583269b2b1f446c689b5029225f434d834b0d85364e6c68d918a3e26d26c7cd8d136a363c23a851f1321363e2db84e50b6a136a6c6c5b50b660d5c66c4d8b9a121f0a6c4c61104fa09da358c69f0b921ac41a08d878bc623a26c2c3f90b8d360e30485c69acf1a9c11082b31acd36062ec86d50d7135ae1f7842899c30f7c03d4cdf8d4e337c19c8ce105720aec6b546ef8dde017266fc6a70b8a08941138cde9aff1c4439bc7b30e6d1cee3c0873a9afb176c31743338cb20cca3cec79d0b6135ce2ee83f91ae535a634286c48f8b1a9c32f82b9057635a427146e58dca1f12373c6e70f861ab26bdc6a704420d4419b4d758da626d26a3c4530a9120a62f488289a4f086c414c0a504951dde3e98776899f0ee466d44b1869e12c2265c5fb1a4d12c635382b306690cee182833184fa0dda0a5c4cb00ee133a0a4c331136a052428c89a282930cc44da814b044e089411085c50b7e1a9c41688290a3a147c673899b1322052401483b3088a10ec22e80ae8663052c2df86a70662266c1a986cb0d921a144c8850f06750cc60a58227044a17142df86a7105a20a466e833119b1052e0a584b107f2266a258cd750a3626420a5cd751322052c28d899a82971a9c6bd8d47029626d435386570961351e0a58d469af7051c2714d75829626d434286a70c0a12c61a986ca86771b4c4d1414b82961a9c159833b0a3a051c4cd44ab8962195c2554d738bf6171a0a5c14b1ae526a61fd83f70051052e28f8991068a1a9c416851d0a32266c4d183f9029611d426d84e509fa13ec4d989870cd617446ba8273135235e634d86ab1aaa35da139c3b90d1215fc222843b04e6032c0574d778d3619f42f886c29aeb1a6c30085fb135226bc33e8d5b1aaa1aaa2b9c5530ae535ce3538ce78a3a147c4cd8ce7132135c630083b90d1215fa35ac66b0d6935be10081fb0ac935b60d0831d06f51e5e37387970b611de63e387789ad70ffc6b4c3fd00510fc61fa83f10051359e1a883329acb1e243eb4d638f961d8e3d487628a0b14142f286bc9ac318446afc7c50f8e1e8a6aecce30f41356e2f68d598d361b0a6abc6710bbe15926aacd410fa1352e1598d4a8f131eec3c44d53842a09726a8c211050209726a7c5bf0b760cca3ccc7990b6135362d8877d0f521e726a5c5bf0b760d3c1994d49814a09326a3c605136935162d986710ac9350e3bb8d418fa61f0a395c7a90e5534fe39587a90fb134f607281049a770c4402e87390ddf1e7c3774d39856e198407882fc85c7011c2ba826903c90b6616c865305c534de23a84dc81d303ac0748660809f014c027807f012534d615683329a671a340864d3185560bf266dc68b19b534be32c865f095134b601a812f00f534ae0d581cd1a5319d416e4d278d4e086c2e34d2587de171a608c1eb03e23042691c04703fe01ea690c1f506150006003800103e606da68fc2170bd234761f985c69a3701241ec807a9a33317c3068c549a2f0d9c1b18c2a9a2b0f8c31385989a270d941b78373190d1c563e087148eaf1efc3ab446188c201ea688c60706b21b1a687c6a10bbe19c435c4d0d87c601ea2cec59d0b46193419387af0f761d0a67dc6a519f5342e30484449a131f4c39f4cdd99ba138a683c5e70495341634686609a070ddc0d9827d0469340609e832e99ff0e640144cfd8d4a11d467dc3f909b533e63528ce699ef19b42e983430d5933d63ea87418f8e1d02679c50309b533c6152832699df0884676c2b319d71a9c1994ce987be1662673c3f908ea138a3ccc7c70f31339634e813d0655338e3e987d099c3138432f833899bf138466ec47b08fa00a266dc60303c615fa66cc6870d95) (q (ReplayFast.packedGroup 6 0x166221ec43d08853a763a486fe9d371d741d04e0d8a02383274cc5b30b7a10ba71fc5e91c7d35862e58d609d2f0f143764e958d16180c0f1857a860319cc35f42f98602196417c4e9387de10ba740c0c51d013a4607986609d1f14dc266400581fa00140494e8d8942043238dc2f10cc11bf638d86fc970f12145c34e8b83761c4e0eb86f30e253a260d281d68e8b01f405546c38d3e3a1c3ca87450fb21b0a743c6430c923a166ac8cf599ea0c9a6b0cd610d5539a64d48e689d0719ac27a86ae99c300e46704e818106029a73fc3ef1cfb141c6fe4e7b8ede1a4a658ccb10a5a30e2378c6f10f6939e62fa82150e7d39de2e98e758cd61ab26b2cdc709591e9e33e8d771aca1e9a739c21504bd33c61e98cf09ce31dbc3eb4e6f834a06da682c6a705663412736c471091d39ae30081e10afd1c2e07e87030e1539a630085c69ccf06045a24e658772336c4ae4dd98cd63762731c6fb0e0939861f484149cbf37246754e5d83c60c0a72dc0ed0219339610a8ce49cb30acc3304e5785660d3c6754e558c021a241dc85789ca70c54728c2ab1a51393e19f87a89a9f0c541bd43338d9a0d4c6a783330d71393633c87ae9c9719cc35c4e49856a0792723c347042a1ec2722c347042a1dfc4d787b09c87085c1254e418cea198271fc2170b8d38f63438cdc9c7704f41964e3983960b82364c6050d91377633a8ddc9c6f114c1f78e038c02380a71ac6750ac538a633685d31c510d6630383589c67174c355496d8bea25b2710c3511c4138c61a88e2f851e0df2716c4b9091538ae0e585649c530d0c3594e27844e0cda712c5810af5388e10887969c43088469a4e1f814a17a410b828f0495387637887c29a4f09f46934e1b8c8e1e5270cc07900ea1352363c6050d8d385e2e2824a866716cc2dc83329a9f193c3298d4f0d8d1b2e30286ca9c2b01bc2364e13855a0b721acc3590d9538460e585e30ad5383e2d086aa9c1b0fcc6fe4e0b84260a941964e098bce1afa703c21b19d535a61f98d689c0b114c27d854c9c070ee421d4e0187160e726ffc3511ba937f62f480a5085d37ee33787ae9bf3160425a86909aab355435647cd828e337a3b9c7730f9937de152833f1beb1ab46c583289be703b46994df1833e153a6f7c7bb087d37b63c187b49bd717841cd85629ba7177c6e94de9811602ba6f3c6e50f6d379609a84d49bc7086c19c4de18dd61c740e947238e461baa6efcc5f18b21a3c619428b8dd61c8c1454ddd83960b6a6edcd430d6537662e986b29baf141c2a84dd5844233aa6e9c6710ac5374622983ef087537361ac86070d91370e152832e9b6f13dc6dac5d10d5534463428d109aa30fe46a844fd87f213f426d4dad8a16179435e4d8d873e15ba6b4c4fb09b5354627f84da9a932d440bb8b389a771a1466e4d2b83ea34ea14bc299052e01ea68bc667097a1a42680c47509b533ce10a832e887b16f421e4cf1870e0eea66ec6050d891f4e25c869084e7180413947c1805636d23dfc6a519e51eee0218dcc8f731f6c6b447b38d4a33722cfc0371a5516762cf859c86671a8c19947b18d3e34023d5c5531b851ea634f8cf08f4f154c6d6479f8bba36da3cec69f1b191e6e2f78d508f2317a46a4478586ca345a195c69f065503f601680fc8adf154c2b741b9805e06e20ddc02f037506de01781b6872b00c41ca40978056025a04cc02b0131024e0158092812b00ac04a409b8056026a083c03d020d02ae01d80aa83ab00fc0ea41d7807e075a0e9c03f03a506f601781bc874701041d143a580820e921d0c04107410e9e02083a68ae3154c2b846f18fa61bc23c1c7d30f091d463cf87508e331e7c38c46fb8f3e1bea3a7c79f0f211d2e3d9874e8e431ecc39047298e961ca23b9c7830ee51e563d4879c8f271ea43d3476f8f761ee2398c7bb0e611d563dd876e8e931d243aa47818e921e523b5c7490ed51d763a4875c8e5f1e043c947238f021cba38ec7810e451c6e3c0871a8dbf1f0436f46dd8f7e1b72379c7bf0e3919363d8864c8de31eac32645b18f3616c202ec6f300b91bae378805c8dd31bac02e46e38dd20172005c6e300151b86370800a8dbf1b7c00543278d3e0c9a197c69f065d0ca634f8328865b1a7c19646ab8d321aaa359c6990d65136634e84d89b671a8c6d94dbb88aa36ea693c5e91a4d09e610b82789b031a846c04d33808a34ca171c1fd05c534f601a8d3c8a0b1a842824d378d4a34da69ac6a71a6934561068d149a231a8c68841e5808e07921ddc04907751b1e35186c68d931a8c36446c58d461b12365c6a30d9533663518cd889bf1a9426f44dd8d4a1372271c6a509c5136e35284da89c31a9427046bb8d421aea086c045021902be02180ae814f00cc0534105806a04120e6c03703990e7601c839c866b1a9c19a43378d4e0cda19cc6a7067133de34c8cf68d7f1a8435f46bd8d421af235cc6a10d71370634c8dc09b9f08c41168b088dbb1b740054dcd815e023404785c69b970eec1c686609b93089c11286611b8f11dc23c80289b8b05ac0b28085014d370e2f885709487146428e8a429b831a7434d8a589b7f01242554dbd87ae0f741c84dbb8bf60fbc22047db808a011c18147478e8e1d2c3ed46e78d321b9a6dcc2151a830d242fa873f8d321cfa356c6990d591c9e3d487268d5f1a643574cf1842a) (ReplayFast.packedGroup 6 0x11942304fb39f66197c26d4fb389be136c328847b05b606fc69c4fb18bf6110273dce7b119936263018e9503c616046c44faf88d63e8e3e185a91f453eb610d8cec9f57085c2ee85c69cff114c73f47cd89fe1f32265c5dd07f2132a6b4c4751ad1355639487ce88d735546ac446988d211aa7c3cead1b16393a75cc2a5067a3ae272fc6a71cbd02660f480989e2b07bc78a42d3825e0b4a750c11b1d4137263538dc89b9701246e54e8782463e1a2d2c5a51d0d141636b85048b3f07ec2cf4d99808a366213dc31504f515d61008574812f02dc04b4f0183d23c02221c3e508853ea610685989f4f0f742684e2b8bc238aa77ec1251e510b5e1ee82d69cdf07a47374e9f825e3a7a735c68b1cd51d1605987448f5719f43d54e11818a3bf21c6c03b07190ac633a8e10855f0ac41574e2b8a1638aa4bec0a507e61efc21885c7028205141cc897c9f4b26bc3e786ae9f47342419347918cea072c3c88ee7043a086401482b102020b827d0c5031ecd3e7e1f9850109bd3e7679b85789f3719c46c04f998d6e0cb22cdc59b0b463a127cbc2ab1f2b0c546ee4f938d1615fa7c8c3e509a936461048d909f1f080c0e64f8d879a030c3714f8b87c213427c4c6091bd13e1e34783108afb1a242be4e359c6a07327c2c1a503713e0e12182a09d3b016c029809b1d3a0e527c0ceed0cea37aa7bfc5dd0c653df60648de89ef716fc2e284449e9b03447a64f79883e3cda686c20b1a193dde06b820b0c560a82157c2af00513dd606b82a09ee717ec1f785db0b8d36660938d988603142c1804f7184da3dbe06487ba9edb357c309427b85560b6a13ac27b0b7e09d27b5c5ef04bd1e5e2a985eb0f2d3da64b58cdb14bd3d9e2ef8e2a9ecb34d433985b90d7d3d8e159834f1c0d3d86093810d08fa136a7afc1c103613d762f0842e9eb7195c17e4f59862a34c27abc65305f93d562e58eac9b671b446d94f538dde3d463ba84c49e9f0e7479b838908753d3620f80a69e9702241dd4e9181ea3a427a4c40d1e8f01f405980949e8b0e147974f43834a074a7a0c3d700f51dae3b5844e9e7f1d7402e4f3d88020e72127c53b02661352123c2470b72093a75ac02303ca0adc75a45758aea07942fe859887430e141d04f3b826a3ce61f284d0801f005c00783db1b3139061558e409e6f0e1c1e9839c9e6b02f420580949e6701fc04a4f318d0a1b2a797c3c107413cb6106807a9e5703bc0864f2981ca0432793c2071a353a5e0208e969e4b003c00b807a9e47003400a807a800b1bdc0024425881e025216bc42507390b4e08282d305ae1982044c6010af5021e04380890b8d3bb60fd8eec80e301c403c80a700420e7204bc07d0816025a790c12b1cb53c7e01980cd00f53c7621a84390b8d3c6e21e83ef08763a6477ec6091df9368633286ac9b3f3c6c6cf84f51b413c6e2778d9e9e33343c286426d84ca09b42e346fd81a2106404480a68133026437e8e6e9e2f1bac39d830a9e2b00fc1e2856d0dd63c4e38e81d69e23079400f80ae9e1f07a40d281ba9e1b083410285649a1b035c6864f0b80620f243774f09858a046c07e4f0787c21352782c7151e071cd418546b98bce1b5435c4f01859239ba77fc0c51dfb020c0574efb806e00cc1264ef98dde1a3c39c83129def02e403f80929deb04c426a4d95834a3652779c6ed0dd21be4002c70300091cbe09a83d709a91c8e39786ea85131c8c1444ef183fa0792715c6710d7d34e60a28141005123362f686771ab120ae33a8e2a871b00f41c68b388ac31bac39d8d20871b0e3433a804116d215844088b728ac33bbc592848716ce3bbc592838d0ab62ddc1c6803f16b20bac5af868f1056121c1638b670ac22d5a1c6c04116d20e34408c12b09421c6e1eb84d08d630fe422044a7894a129c330438d807e2d640208b6914f60e3425284a70e350e365b9803f16b201045b4838d0aee2ddc17982eb03c62d943588b5f0d1e20441a688cc871b00fc5ac804116d229ec1c682f305ee0bac69c810c871b01dc1dd838d05ee1c6a777c1251a793bb60d581cc9dd70acc34582fc85730ae41128cea9dd315ac10385629dcf17841cc856a9dcb17a41264ee386f618b41bb4cdf828e140466f4ee1818e37a276fc6250c3a171a3e2c65f0f893b762e28225044e1eca76dc29b0c613b661f784551c053b5e1f984da8c73363c31bc6390b6618da76ac5db08c618ba769c12702193b466a184d89b1b363421d4ecf8d56379c3484ecd8ade1a441cf84b509513afe75f860e9d970e7c223843a9d931e0c3e14ec78f961e4c30747c589c60ffc3e24ec588ea12a2761c3b90d1212a26d1c6ed1b4539663538e589d831f5c3b78690890335642d48326859b1cc43b787af059a120434a4ebf8ede1e9275ec4c90a9d39c67388d589d7738041ce838709513ae610983269d6f160413e86109d6b1a2c3304eb38cb20b6a758c1cb0bc6092273dce7b0fad3abe158810105b93ab6336833f0d593aae2b68cd69c57178c7154ea98cd61aaa753cea709ce13d44894ea7921a13bc48c4ea588da032c22240ef81e203bc3304e3f87de182471f4ea38c0609da746c12b1d1910ce2d985bd085910ae21985b708551076213841d0b8d3a8607e830b0e761c1a692c39d0bc2349230fc5b90b8a10ba30bc3e308da187c30b85c69d3f0b5408244438bae))) (q (ReplayFast.packedGroup 6 0x4234153851d211a002c15385738a3628aa153ca170a3e2912005d08d00160d141aa9063054e42342b990930b4d15ce8468573027a1f0c684879d0b4f3e5c8324573948a256433b85f51ab21f5437290931cf10fb63bc86e51c1e11fa1f5c28f06ed002e846906300160a9e33382a709de11cc34c851d134e0cfc15286af0f921f0c7268d0919ca3da2153ca45132a19dc137c34b067e0a942cd8faf1d59002e333908d05561a3418a82fb04de2af428e8f97115222b409e8473039e125c3338f0d123603e41a0821321261f2c3e487c30f161d543bb8d09091e11fc6728e3b0982169c1f583ed1ed2191415482a700163a6c2b94abd948a0d2c55e8e799f2e243255eca450682174c6548ca71af21b6c76c850c84df423433384ef148a0d2c7cb8a451b3e3a9c1a085d319522af473c86db1ee625641378dbaa13f051c2584fcf86360bf21aec35d1f9d3ca618a8f289a5f19e42b885832042073c2b78691060a0bec1cf84b51a5d1cbe256872f096515860fa85608bf317e44be509d87e6340284dceef02c542663338471097219ec56287aea12f160c810833b0c2142562808fb4a1270d0473b47a9867e1ea270ec2a51c3a3ab2848c9691d47085c1478ea2a11f037c750508d86ae422e34386caa1131d0c71d50879a1238ea774c1cd1fa23ba2842c3471f0d420e069908183fa0a82794cf0d02063ca47ac507f86ae3cc283ec68706ae36ca672c34719c941ee27c8db4a02b0ad480a5079996e32ec3478c9aa0ef032c6f450758b8a0ff41ff8efb005141ce6c5879ca0e3051c67c42e1806e00d4170506f826e33e282fc14b20be28aa836c5fb08aa18ca240c69b090141ae2fa8d589f4b17d44b44e5983f60792326c6711cb116962f685cb08d512062d2864d0f5e26bc3eb84808b4b16b42d24ed99db228f27b4ca5f07723da23d4cfa50f5141a65b0817d1875419e65b8cad090e2e8a832c91b0a3a2432831c9cf0a3a278a7d5c5fd1f5541861ee84d4a0bf12e465b4d1f8d46181c68f505d8b1e18ca7fecffd1b75416e2ed84551d254166156835ea0af115482ac3ef0859414e14882171051414609e8b789bab4004218435f86be3752827c2ab02060c6416e46f18cf61bc43e9504d8b02160c72a8a3ca09700e401b856aa09328f4823c5811ca939f62318e7ca00b11c4802504584fa0282821c3f3085d403680687ca9cfb0fcc73e40f7821611e407b50418d160bea817c58f1d2939362a98e4c891712e43e9902f091537263468dc8a07f20ac31480a0a07b13e42778a049ea70f447a9503b89fe406a81cc6010af140de1578660a06b040c7944eb7888e15220efc1df1d6d40ce2f0842c88ff13bc23f50318c121102817c5810726158a816c11b091d098601f803b04c12a4e5498794a057011c024857e9fe717ac7f950298f921aba813c1ab05fd40960d581e48ae317ac2c186790ae134de27f81471a6d408e016803109251da63b4874b072940862c186790d25407e2f085668d03154c34046e18e3a1b8280ec137203506c615a81b0a0370fe426f5019890e315a30fc0a50c3e20a2786c59f05b1398623a8660839713b473040a18cea0ac441581cb1c72377478683df048e02846965017804e0e647e45015856e00a2809c13706591f4e33387d2a02318241fc84dd043e171a7efc6671fbd38b62388e2c9b0b18246c2500f83c60bea180c5e506011f4e33d87d2a01b1c9c11c4f999f322de2340c6810f5d402e395879304ba1844712c1cf1c494026408843ca00f073c18282fa9fdf11cc2f782150d3e17345bc8bc90c8619247f750058972123a801c0e702093fbe34f877b0efe1ebc4d785ad065d0b3633382cc97970f741ce4b7989da3fba0cdc19b02062de25e4c4ed07d22f225a7cb4f031e2f2a800c5b70b8a09327f8c3ef1fe13ffe01b8033048d33660a680e702d50d86303836119b13ff6051809f015d3fe6203861287170e2c7fc4ffb8806124a7fcc3df07393fde2298e929feb00940a64e398cea38e268ec5db1a39353606780a6979335347f74bc7837e09325a3cb47031e2f125dfcbc7031e2d2a5a1cb4d031e2f22596cb2d177e063c5a14b2d82f205f45964b798a0e02940b54b2396f2063c5914b2b82fa2caa7f9c5830c213fc622984409dbb088419b47c59dba1f1419c4cff8cea33fa5d3c489174d3fbe23983e909b13fb62d98feb8b7a10a27f4c5ef0c213f9e0b580cf1b8933fe2f0856319fe15927f2cfc91fa20e727f1c38907391dae3b5805c9fc313fc69b4fdf8cf612e434a4fdd826204127edc049076e00a20ffc1ff03c93f661db84a89faf353426c47838f061e827eac60904ed37be2df85c51bdd3f4e095810c9d47078c7514e5d8d16397223fc47309b10e3e1c7847e9dd316642b24d459dd216642b145759dda15d46a24fd19f9201e41ef8fd09adf35bc0f24fd1839a15927e7cced0b7e33626f6c6790bd6160c2b88ded0d253f362e782389f9710ac217803907e133a62b28ce90ad533fe0e18cfe9f9315ac77481cc9f8f0a6c2ee86349f8b31c41198b1a9d67193c7594fc3825204327e0c1e30d163a5417d8581060a1a4a75bc60304ee3adc2bd4fbf8b0218420d8c21f03ba06c27dec4ff09bb3edc69c84dd09be11f47ddc3ff00513ee60f081b09f6f11ec1fe84da9f6b0fcc05285e9086111961568de288c3) (q (ReplayFast.packedGroup 6 0xdcc2c28da31535269e18282c506ee057453f496584fa0dd4739816f153525462b988f3147e002c333830113fa17341558673062a0b742f685df1ece05741bb827d12a21f643eb87930ede184484b8581147a18042b1868b1f3925461a588cc920b192432585cd0fb21f5c3c987950eaa3fec30948f39f36002a2b9c8f3001615cc1a2834f06aa278c4b589051f42291248dc5d90daa1af2482c667027a241448d8a64920b04f42ec86d50d7a392c28589a7141a0a947228b788ae723cc45588af001624144f182b3213e395c52286711b9215ca482c00b1f4223cc522857311e6291409e800b1f362994333890512d60d1c48dcfef1c562832482c68d027a11cc479800b1f36299434f8667120a133c5bc8a5f141a0c0455e8e1f134e246c152833d1c9a4222482c77f135e1df43c5877b0d3e241449589a7054a393452f8ea31236084c19e8e3a92570aac18a82fa920b073c0f1857114bd23ce00586c78d0e0d5c36686c690830a947264681a00e4082318c7d50e823ae215fc58f0c6107de1a090731bb1038618e819906fd002e846800b14d619dc07089a5057e0d141a7835513c225a4152821503ee290c3ea8741065e04dc67c826e857f0afc005908d14d60d2c1a689e11ace25a215fd08d001629ac15f8681001603844d282a5211a29ac33b869b0cce052c51484710972120456b833d0f5e24643eb8d591aee17d48488a5c8d03002c07089a5054a42345358677148607dc3ea87411d7224643408969042a41bc1974681842e0a3c67e8cf902b2178c12541f794d635640fb8fa4857f278484f8a4281c30afc070449199fa054c67c42bf8016423453589a104df147c51441f794d635dc28f8a5d099e28a2070d08d0016290c535400b83ee0d3c0fb800b211a038433386810cee0d1434c866706aa09bc49c897b0bea35643eb87d50eaa1dbc372907b19ee26f447985011f6a0e4c403814b138611c425c8fdf09220afc162909884df19dc333826f125617d46ac87d50dca41ec4c28841100f140467e4681868a1a9445788ab13c6269c1aa896b210a1ea42e485d30b961744272891b14ca33b450642738b7e092a070d08d001607dc070851f211a002c0fb80e10cee09cc3ea86e50d02270c8498f9712091e762808ed684e70d146ac8d770bea0d544a88965100e11d41fc828b04e503861a289e3062a0d544b58215134203848498d4081c328ac25c8471057a199c3e487c30eaa1dbc6848fdf0fa607e43ce848f1d42037c070832e8f3b22ac45784e509f228341f98fb309be246c09b879c93431a9423a88a98d1a39023edc1dd05f50c9632f901507fa138a12ec7c90eaa123a0fbc00b213e07dc19286770cce210419281f704ba0d2c28f89c284bb0aac3ed832503ee19dc333825d0f8622a46718d590bea263628f895084bb07dc005908d0cce41ec35585d3131a09742808f9711f926360fb8f59115b40d472948a98cee1f243e1876f19c63f046bb851f14451f6e19281f70cee199c3ed88418a3e270c137898c8fb7139484681f700161f6c12ec3150556193c32b868b1d660b7481a82f9035607ec0f283f909c2053c1bd825d06ed1f6e18a82ab03ee002c3ed8f5905f640d479482d9006e06fc26e483f8cce130c1848694866b3edc7dd84da83ef002c84f81f6851705141ff84e283ef22a400583250cee1a9433389a1107e2104456897b066a14044de85d120f61f2c3e487c30f261dbc6718dbd069a24e41fc8cf902a6056426789db0be2425c0bf89dd052a3eac1bb88f3060a0d0c34a869318422bec26184c103ee02ec1454dbd9af235644ed85f50772336c49c49a19152002c23a83250cee199c1a5826f115a33f428089850ba241ec6bc87c913421dbc64bce551bf23b0a456c68d00164234155831505f60cd467c815302ae0dec1bb8f0d05361b6a19accfd00150c96005908d064a427c4f14325a11a22b4515814b064a1a643338c97134e0cfc15286af066a1f2264bc2bd062a325c6a0cf971235325e25c84710d32199c1a09093192e1f243aa876f066a123c3e982a903f23a82456c667064a423434089a7067e1abc3e187c9054a002c34c88ad123633f42808a0d0ba242144b58217051e3a8c52f85530cf20b34182837906ee1b6c0af8c018bba092a456cd09054a0cfc109906f06591a06346800b08ea1a947204325a11a13e450688a9029628ac19289a7054a0cfc55e8699066a1d0c3e4832719ee0d1c45643358cf612e423886670ede1a043d787d314be2b5c2c083471d2a25aa192d08d115228ac25c814b001613e450683f309ca0c9470f8dfd12d611541a386db198d0c968468315055622a4515867b097211c40a5800b09f228341f984e50d32199c48d83412126417c5628ca50f921f0c36d87af068e3424192896b18020a5419a83771ec20be2676c97d053620a62df8828957b085410988ad92d6387c48d48a98016139467e4335826e246c786879d029e0d1c1bb837b12d6097614a86da8017002c1a7908d04ba0cc6153851d0ae50976005908d0d1a199c12e851d05661a343ed88ab19da0ae419a8e5f0b8a089c09f865100520ecc25984a9021236f426a425d8566381c522890d0cee174c6768d67066a083c4ac85f5069a11ac6ac83430fb22654395831505f6073c786825d029e0cc22d3c3410426174c6a0400b8016) (ReplayFast.packedGroup 6 0x259c10783431c520a0480650bf8a3a29a41998d4314cd42f61ae8a691ace0d344b34e618d4a39827d1c3551cb9166e2cd8a3d1f461ab285dd0a514d212dc51c4cc18a5a33027cec5d71f3902862f180a09c4b17bc2e586ab0f961cac140879b1c4a358285cc3571eb142de0d287131cdd365601f8d94a16b111c859d001085937562f48dd4a1631b642a7456f8be615ba816c51314991a5e261902d0d2d3b3633c8ecc88530fcc27d84289db7177476d50af8a2e28ea856c4ff1a011eb672a8ec31ec21eb45e450ab86960d0423550a98bf610ea853c23b017608d2852c4bd0015428e1d9843a9aff047c0cb8d7f06153ec61fc8fb0a1430c5455c50999caa2712736c4b71cd90cae1a3832aa12f2f241dc8e031cd6042c4d45091943a395452444e3828e138a6ebc5130a36289a679c4631bad0aa606f82a919e51c2e06e81110e15422638c8738a0f713fc0cf854c9ed708441408f6aa0e704dc258506f827a2de2832c64f0d95418e2fe8d1c827717d409d4c978cc6194464b4d43826e2de65bc8d431f81417e839909287db13bc1f6505d876612ca6f3cde71f81415e3698cdca09b1b4c6e64ecf8cf2172c2c18ece9d93172c2b88ec90d55411e08a8f169c0b146400549e5818e02ba4edc19f1a9d1c8e0cf83768b1b1c8c2c649d1833e38124e2d04713a21474289851b13ca276c76b89c4a08f411c52f9047138a412428f89e4a0931b4c71e504793b6411c28b89c4a08f276c83f851913c940e607690358116053280bc0c30ed53cb61f18f2c9b5b1b346d64d85843e361227ec47509f936560f48d94a00f323c5ce8487191131366268c59090e2e3a802c3ef08aa10a27fdc147203535f622a85fb1af9360e1108d829d63085c1488eb09aaf0fa43ca457b9aae3bb42bd4feb8bc2405a68ec6a51a393ec622d8fb09d0f07e47434e738bae39ca751c3551d453f06335907a9f77176c82b4fb9856a3ee27d4c3e51f513ebe18f8fae9f6b0a3c1c04249851e09227d9c5b30b6e1b1432b84da8b5b1dec3bf87af135e16b41964faf840e0b627d5c33d124d3e9610183809b7b14246de4f9d8eaa1dbc2014f9988e611c45104f698bbe412a414cfff0d4a1404414458f8b1e159a7b0c47507f233f476185371c053ca62798a148d7b1b5c35e4ebf8bd6160c75f4f0d84263e6276cc0a5048d3b5e3698d3a9dab1b3469d4ebf9d7e345a6ecc5091bb12f263448bc88d7b142435e4eb785223dfa74dc5fb087d3a1622585cd0c2539e62f6860e9ce717dc82e4e4b89d613dc47d4e4589ea3352707c3f909c536163528d849c0f1b646fcc19f184119ce3398d809bb31b5c6dec6730d75362e284891a9a831a7c10985cf0f2933b62ed846307ca0f747f58ed48887116c2a783810fa218dc2db8e03041a110a610c45b1841092610b8248943f147c50f4c2189fe15325e4c3b909652f1656b81350a952bee0cf837c95af152c7c5854c957b08f412185c69573067c1c0457981ce3f721d8c5930d1217dc1d88578955f16042c18e55149510be348860f096a3ada1fac09f07ea10ba52ec5e107e229740144a93828e40ea53fc5eb212d297e27f8cfc94bb0e6421444038cce100a51ec59b08d528ae10a8a2294530844140823692cb005c4b24a23864e285e6c586b2857f17dc15f49e38da234ea4e7c5e70d79270e36686bb0c9e3372414c82912f915fe7ed857e934f199c80249958b961aaa4b2c061020925461048d2c920b01bc15048f38baa2f22440c3b3072121f601c803308611bc614786f08c6318c4466483f8a06246a3d6c12b1f21077e10f81de8e130d0c23542bf8bae0afa378c2171d611afe10983412126362c19345e58b0615ba2b9c66708e21bc2245cf3709031a2c81c440388e2122a153c10d05f104ee1a68d5882730d242fa82151d09002e09d800b0ae604e43608f670ce2177c8258503139e220c72b82b31b920a9a197c2b3062a055c16e4139865e04ec09c432f9f42002a131c5030bca0fcc35f865109b504ee28e8572827315cc4798a3f09020d1446687d50e821f5c3b7835512b208542f6888110fa002c33b869b0d42199c3388d0f1ece0d9c1b5836d09ca142c4fe85cd0f5a2654152883f065e04ec09c826308de191c2388799142e1a3433082ef209a173446687d70ede1f643c985ed0cee39ec308860f0d22241418382850892100c25a87091b4612bc0838f371789098e46687d90e561f5c2f686770d361ebc72685550aae1b7436f871f120a161c2c281d70dd202a41314905919a1f5c3b787d90f2617b433b8e7b0c22183c34883071f191eb62e687d50e821f643c9872b0e4e08541558f971ca60b6c48680f903660a047398613120a08dc197840702de2a4a240c573069623cc51f800b1ece142c4fe85cd1a1e177c3388951132a15cc2f6887f110619dc34d86a10cce23343ec87d70faa1e4c3b78741107e3ae4486848108de191c2388a170d1a198415a82b70f5a256410a879507ce25944d38199033a057c1238d07038e087403d8029075a0e5c1c849a7919a1f5c3b787d90f2617b433b8377212e0c1451e90471cf5259613e83750c22425c82447ad9d46085c1478a3d0496057c84b4481919a1f543a08eb9121a1f6439587d7054a17b4440887d0cee1a6c3d68e4d090216b451e832f1d4625644b28aaf05060a144d38ab91cf6)))) (q (q (ReplayFast.packedGroup 6 0x285c194436186c222ac28b887919f233f4281847506c2234433587470f3a217a3a3c36111a2139409b85d1028e212c1708835054a0cfc35987c31a120cb410987f9051e3ffa1f6cc3d00f60d847918f2506aa1d1c68588870a3a0d8428988ab11a213bc6778d7b109604f45be8361109604f4468866b099e22fc3048f69118a17ac5fa853d07da2de4465878710be19e42c183ef1b192fd62f583611096154c0cf850710be41441f48e2f0efa35043fc4b7d806a00e46028c0916fa05fc2438bf5181615146074cef99de05327b4c2950db2175c3e84d458b9635e2685c51d0a3621e2443cc3d00f621963388f68907714244e7474786c2225c28f88651a8a1d1c6b3883a8e8f0d2c68582e110421fb426788870e8e3ae26a2c361112e133c44385f10cfa00e4447888b0cca33bc41d90ab147a1fb41588820947b0d2c152833f14790b8633a82ab05c1342e10b85e71df530f61b080450086012466d90bd087a342c1fc83ef0b6e226c28d851310f622bc34684b3187a116c7008d44a17b012466d8043008a342c1fc83ef0b6e42f434684b31c0230f40248043087a147428c888308b6351285ec51f0a3a21a2840c0c9210142ae2e990aaa0cb07f41b482f89e2706940298f12a0b309ac057505787821bba829c3c50ddd3d060648f40a08b083467050378106022c0b45031857a3bba806c471092523fe0938e5a91fb23fc72588fc9deb0f8477a44c5a14a13127d5c07f0176024a7cfc11b03e60b1c1854f9380fa024a7a0c26b1bd13c9e06e8111020d001e00380929de308cc7374d5f8c22357c58c4ed58426288a6d3cda713da3eac4db4e29845e1f026d3cda706860d044bf4e279b5629aa712c20103c937ee31583809baf13a452c4db3858e3a826d5cdb309d636aa6d9ca4509ee2812165c2a5067e0b2a6c9cef105f534d61aa837e9a3f0f846c9400b80160b72669cc5d0a5a334a68acc5d19aa14d46694cfb8a6614c46684cf58ba219942c18ec71b6923be67a88f119f633f432b88ef0a3e415c47b4cf58a3a146c47b8ed711dd30f6327865109f529be3328ece8d070fe43414a698c0a0fbc2224a6780ca01842664a2580c2019426a49dd80c2019426849c787ae0f8421d47c5806e3c9a271c9c720e2138a27dc045009212ca271c4e3138e13ec3e2851f0a3228923e2ca93138d13ee46388c50f8910ae27d84530855271e27189e7138e14644ee49c789fe138c4f38cfd0a3e271a530c68d056a1982271c35709c62982365c5291879138e36583f90cae138a530ca611e62271a530c5170bf2277252dc0491e8121f62e285b910f9293e289851914ad1f160a387c488cf4234537851908cd228e0948e5a88cf0b744518a4f0a3a29bc1ab846694830d4c2fc4a318682084c1a48a278bea18ea504c4570a91277e10482a08e13174c38449a389e236d2451c4ff1145259e20287949147228c4b38cfd1461259e28f8a6e922f19d40df827a91470fe426d865720ad119e360868708cd228633586ae8d9302bc6f48e268d07181422245f98da61b22233c6cb14dd105e1f7903085bb105c52086a51146228452d8a6708ce282428082dd0b92174c2e589170bf2298216eca5b14ce119c20b8a4114120b744ef8a27122e1a0c68f89a3210a259a513c417148228247cf813714b6299c23382dd13be417c1a38a689413296c53382dd13be28242e88a27134642144b38a5b14ce0d842334a27941233d420b8a41028219d452d8a6708ce0b744ef8687055639841b08fc112ce1f0c1a38d09144e413c08643ff8cea1a941ff903699eb105c5208cf50cae383a67aca5b14ce119c3658a5b14ce0d5c2334a6986c2259a52dc4171f422902513c68705ba277c72790b9134520a615286be8e7f07847c9464188e637ea20bc4171bae190476a8a668dcf1b9c19644178a3a29a2195c2150655104e20b85a10825190684684678c82174c48b85d1141217242338a6114d20b744ef88a305361a0c4d1866d20a620a44b38a41069213bc3d44683914622843c846418c820b744ef8341122e0cfc7cb89a28c8329a468a8a690c8217c452d85f512ce133c341464188ce298453482dd13be18ec10a821312ce245c32087c319c635dc69a464185ba277c1098917042a259c7568a2688cf29a42338db3122d18ee39f863b0c8233d26d9c2dd13be0d046d987d50dca39da6d9c2dd13be0d0410985ed0b96345431dcd590c761cfa233ca690b960b744ef8db313463d5419f866d0f8636e4671846712cd36ce53485ed0b96228c1558db30f961e4c2f1882b0b0241143084db3914622843c88fc1141134d67518a5a9a2b0b741a589de9633172c3564a279d62268a341c51f144d119e7518a5b069635da16ec4b105ba051c520432f856619d418a82da85bb42fc5048f630a3a29a41998a6706a6228c450813f02860ae401483f109de0cbc0488b1902a6055c33582dd20ca3faa16ec8a311420d4c15c83f100520ccc53390bd1ec6245c33a82ad20b234d416e89670b7216fc18f8321073233fc21683e31eee01ec1be84671a2a29843418e249633024485e8f63122e329c1a189a31a6a16e41afc39908610cbe1998a6706a642f47b1891706be36cc1a189a3055a0cbc58c8155062a0b726d9cca702b22c521afcf63122e0ccc53385d306a6193c32986751b660d7c67589a314c2) (q (ReplayFast.packedGroup 6 0x23442e580690cda004c40b85ef006a00cc45580390ff2169c42f8db708963db201cc865001a23442e58013102e17bc67b87cb0f26184c308844b0b020fcc42f4035801a004c40b827d05023ffc3fc4033801a42340198039006a217c22983ef206500d68468865001a234401a8033033e33bc0b18d43112d01ae2e5908480d301a40068357106901a6006883500d21b4c4118f310a2e207a034c069001a337441a4069801a1a1c41a4037801a00dc83e88ca806f0034034907d00d600dc01c806d1cae16e42b5406d806600dc3cf800d0ff2219446883430cd2212c152800d0026205c108886511a2174c09c8865001a234427a84ef115633bc44b406b806600dc3cf8865001a00d4331806b20fa23443fc834300da212c15282c109ca13d40b5819f11550b060068013102e084443288d10ba604e61a38a2280db00cc01b879f20fa00343fc8013102e12c409b858f117e154c2f9800d0026205c108886511a21a640198039213e225c4798bf480d70034034d07d1069019e34386c4801b2194006401198d20b64588400d85c20034418813900d20044461806d0bea1b0434d801300ce00d4019803700d6232433b8669080e1fd415082110b9e2a9c6348b91160a1b6c632832f05821e943d18cef0f5e1e6426b888e880f003446481390022230c03685f5006600dc01c8407119a1f642f187930ace160430886150b9a111c8598858880f00342154139801a0044461813900d901a60068011118601b4034813984fa101a034c069001a00cc464813916223ffc3fa82d98466320a09cc0670022004c03582a10cee0034461806d006e00e42f182b10ad6159c41886630b023d8c09c4069801a0044461806d0026019c01a8037007201ac03482a106e20b6441888c90cee19a42f185671df6160410d8139908e0d2409c82c31cf510ae1a48f63108d01a60068011118601b40348407850210ca034c069001a01b44648677065e10ac3d0432f8a2219dc0068011118601b42fa869b006e00e430886130b020fcc2b3832f10b2178c20584070fea2ac47114511801a004446185cf08673ffc3fa432f865e198c3da876d0c22184c2c0858307e622e442c840b081a38b464b8874865f00dc01c904b0ad217247df4069801a0044461806d001a01a40068035006600dc12387f505022bac58682c9182901a601a8033006e0dc416c883100d22bbc1618aec80d30b241638b1280230cbc00680110a220cf4034832f002210cc0368033006e1b542ec463b85860b145ca45d9869e0d347e24511886619cc2ec86c1107e1af44104433801a30540068433033e14644524433801a0cbc008833d108e00d40198163028e1474447401180da00340098011006e00e403582e110ca20c446485d70b1e159c33b86690ad607942c0864f0ca604e4423834f05f60c1434987b50857338c09d4139854a04e2197c033006e1e7c0068c3c80db004c006886510250036035806d065e182c288800d0fe621e21f9c0370072407a006c3f30a2200e4019832f0b9617b421582810cd618ec33f84e5132a1f2c3c98613088e10cc0098067001a1464057851d1fe221fa1f9c42b065e172c2f682810a2219ac31d867f09ca26543e587930c26111c019803907e640ca33fc87d1cad10ae288863b0b4e1b0428e87ed0cfe1fac21588868cff144431d85a70a3a1fb46b485190fdd18ee335832f0b9618ec33f82e10fbe1f8c3f347df865e144433585ed0bd2172c01980370072091c800827d086210b427284471eda265233fc0130cfe0b843fe467f80260cbc3ff8f550f961e4c288863b0fbe17a42e585ed006600dc01c8fff04fa42d4309463b865e172c2f680130cfe1ffc1a08213069618ea33fc5110cd60cbc2e585ed006e00e414082e110361f2c3c985e11f7e159a2d3c033006e086c77245118b4e0d3428885190cfe002a288c32f10ae233428887d48cff19ac19785cb1f8213e43e18d7919c623346ad88b50cfe21c428e8f61111514463a086e50a21169e197801310023f043e18ce3100a004c4008fc10f86338c40786770b4d2016466880e90070d2440147e38fc636e2401c215144d1fa61a0863a865f0cbc3f488030cee19f445a858f8bae163a3f4c03300721f543a086e51f823eec288c2e10026200440e851119ee20dc7b187e89007004c2d3906b1aee202c3f9c0130a3a147c40288030f5b11d43d645a7802604ec1a5851d0ffe427c402432f865e1f0c6718013101a119c33b813a8a230d24727432f9f822154335832f0fe6342c44485111cfe227a197c013101a00dc2d38cf710860cbc413458f806e00e42c74d0b80724252677c0350066067c27f816a987b21943fa4c2d8bda184260ac2e11061206e67b86ad0682206a3dccd7b0566133c0f1868b0f71302e0c28b28981330541648c2c980b2fcc7338bc2971b312c80c8b8c80d32194423401380d601a4033806d00252fd67dd885e96fb174c76a4a178a121b5c35d4821906a208c288882090f300dc01c85e110f1221e3fc85150fdd21e62cc856687db379c3e94361a14a3b3a194c2a50cde13e42e88328802730f403d83ed06c20fe485683ed1e4a30f403d8361021a13fc1fc80370072136c328865f0026116c7d185990ad1004e304801308763e8c1dd442b806600e4215478789f207da1b0c3610e8f14640054329867e) (ReplayFast.packedGroup 6 0x1e4606f8db28ee700ac05d86ee8ee317343c98ff90f290c9e19f83268ecb140c7044761808e06ac26e475f85560b02394c02d023202fc37146d582b233f235cc3cd0cdf048c78b463f9b763bfc82d461787d2268c2788ed0891f123c34a85d581f20c14694450583f64092043c087014d139e1f1846c89971a2c300902b1ae20ee472a81e1001a196c40283fb1c061114065808d0f76178430b400d9caa35c410081e107721a2c300902b109612a45e4810b02561ff4006844488cb0a047f444158d3a355a209c0a5200237f219cc5cf08c90cae06782a081d303a47ee41a18bae116c6d887d10b2a068475e87fe859f19c450b42ad859e22141568fa1116d0b3e15688b7059e139c276889d0a0a214a167c2ad116e0b3c7158852859f0b3c412802b00620fa419584150ec21d54239866f20450cae15688b70b9a175445887f1060319c435c42cf855a22dc3ee802b00620c04195885307d23d9c284889d059e104c20a844b0baa22c43f882ab0da90b3e3b08755059e199c459432b855a343c45b42cf88e6408a156c02b00620cac26588530ba20ab44328884855b0fe426588530ba20cac15688b10bf600ac0178031005a19ac19c86b30f961f243b187270eaa1cc420984150926111c2d7864b04760b3c3f8882508763cdc15844cb855a22c422a863f110a132c2e98e0d0fe1132e3358729055a22c42fd80310c7e221468e820f065600ac017802d0d661f2c3e487c30e4e1d54684823b092640343f8864b10da132c67c901313891ca631f8339110918fe195866b09de11cc811875520510cae15688b10656221431f87f103961ca442941cb8cd613bc23990230ee21d8c01580310ba2072a394c29b0bf611540528ed91efe157c7dd463f8cd60cac44284ef08e6408c3aa87c91c650ce627286a5055a22c43ee84f909ea214c44e85db20b63ec44118efe86570ce419587f086730ab445884cb138a0cfc7cb882486570d0484f89c4855b0cac4298fc10f921d543e587630656214c1568885005600c4016866b09f2124c209846f0896354444e432b8b960ce44e2863f0fe20cac19f885910490cae3058339138a1e4444286a50b960fbc31f87f11c7e20242f487dd100622f430285c7043208743d9866b026e2c643e18d09065518fe015802f068221c219cc3391ec61fc219cc3390f9619ac58c8995103613bc44243398cd61e4c39383ef0b9617843f188090bde11943f88d270b96184c22383391c1a221219cc47309de408c3b9833888cb00ac0178a28867319ac4ca42ad8c161e444e285cb005600bc01884f107d210543af87650ec61ddc39487cb134618fc33684d9104a04dc156846506721fc41078221046e0a0440447919162172c3c8885f135e1f3c73a47918b9600ac018879110a613c41f484150ec61f2c7e0485f9162172c015802f19ca202442f87f110e3084c11d87270f9639da42fc8b10b9600ac018885f10a6219627883e90d6a358c20a485f9c7e1a8c28e88bc8f231f7419f8341104a1e443f848598fba1e4240dc7dd0682206c4e248579e020b2438c870501f900360068d1e87ff00341ff4855801a296a425c00d212d18e600686388aff00342bf4847801a2972421c00d20290cd60068334864b0034192483f801a372241bc00d1f7920d60068fda9063003467f4827801a3f9a230c00d08c1208e006901089bb003426e47cd801a1f32234c00d08d120860068d988f2300343c842af801a0aba40fc00d1b212076006897c9037003466f4817801a34e2409c00d1a19203e0068e68901b00346b2480b801a397a402c00d1b8d20060068dc4852f003414b47bf801a1efa3ffc00d1b1d1ff600689a887e300341f847b3801a1eca3fcc00d1a451fd60068d1a80530034014407b801a01ea3f9c40b15ed1fbe118822d15c1181e58b822f18dd17fe30385ff03c91fb600683e119cd1fae6a4818d02f62f32038c41f038e01c22ecc0410bb1190634e864080670a9401947e7805e3652362c5c30d891f8e3538d82859719b416547df83d242da3e3c6651d9103f608880fc8f73037c78443a1877e0e823dac0c920b11ebe133908086b70d6c3dc47a983d23d0a3d1c68721710ade23b888081ef0adc07b47a18cea413a3cfc6751c2509ee33a827a8f3319d475744438db2110a3b6c6791d7d1b562eb903e8d8b16e46f7467f8cda1ea2331c5b720e9196633b8e7a841700341f2820b1b3503f606e80fc8c2b15742f9c5771b95176606090568b931724622819316a117260bf817d16c90c9e3728741054a3ab42d183268b4f0c0c17d80f11f85163e0218049087915ae27384f5112515a65808c530816312a090c121023e1a52288caf3081a2f7a26bc4531ba210f47088e98892b0bbc33042df8cea0b7a246c2311f5510ce0068f2c885707c412a8f42880f157433043f3805602cc371432f826241820d0c00d0342363a170c2f91c920bf216dc6770cfa292216cc23301310b0633a82da8273003432c865f09f62204014406d82a603b447f8ee10116359c67e814c80d3125431f848c8073003402287c6806f19ac2778ddb08fd0036170800c806b16cc2df824c806719b419f8a2a802719b44ca400d80d200dc432800d211a2344462803310963d540068013211a205c019884b00d2219446887c31a120d1c7274033801a00dc84688c510ca))) (q (ReplayFast.packedGroup 6 0x18842e344e989d22514275894a96b717ec2224b5587ca0f8431b4b53868e19fa5a7c1e100512d0e6668eab18f52d062ed906c953b0d3449d4a8b93ce0d1c4b841f789ea07da20bc3ef04da105a494ccd30a4a149c62a418d83122d120c3c19103262ce20c0c181031a060c0c38b38831b2cfc0c68bb683032d945ee8181180d1fbe45e87ef02f224a2192c28b06492a1e5458a8703162a72574c28111ed2b8e5748ae2966f19942354b2b803a3f72593c84305f92c4e3328d608b4f197c2d3482389fe208a45ec13711791b5636a8cf888cb173c2324b0d86364192582c1e91d1117fe0f48f8487ef07ec2ff42b787ee0ada580c5ef20151a5e3338696903b178c40e43618cce0d8251ec66d14792bfe2f58cf490471a94411457f8d1215fa57ecc8703162fea548caa502e62a420b7cb7518ba05bc6074af795ee2d0a545c17302fe2a2a57bc17902fa2cd2579c1d905fd1ad660f811b1701097635a866b04b9220e2b588a709de220a578ce011e6e12ca576caf1045e2ee2540c3ef1fda10ea1e7c3cf0b15227e6ad8d5d185915a644f85688b6716cc2dc8276913f2a0444f47458e8a30ba56ecadd17ee06145e64add82e62b72575c15511912ba60be817916712b960cf814a951f2a3c5a74ae3979a063c5a8487590ea1eea570c1f303da318241fc83f02f22caa56ec179176d23664e288e711b23e1c48e4adb85420df2540c40d08122bf2515ca8114552b6605a80b915cd13a627b84e912c1251e4b4895909e2251a542ca851c792ac65588c9295032a045cc82c317212b562f4824a958f2fbc5e9860d17cd2ac663a856d19152a9e2748912954732445ce8489191123264648aa3167e05d45db4aa382de05b459c4aa19a3230aa54fc5c508752a661fc83ef0a192a3e0be8179166d021604280a6951b0abc6944a858da6052a540ca2b05920b146314a5b87ba3f8a03cc07914b52976039806f09a1296e03a84d08bff06ac2ff496d92da314a518c5b71c2d09ce2d98272887f1ff421f4a2b98ca31f41638b9a9453248c19f88f491a323445bf8b8305862e12513c5cb1d8e288e3368b189347007c4d149fd8ffa10ea4d4c02d005e00ac57448c3984606445de402180423fd245fc8c3117d268e011814c92fb060c5f8496d984e183462d492982fa2c9a482c0c1079e368a45fcc05117e2cec0c68bb08e8b307c3068c3087e71d141f948f38e2a06ea46bc04703fa01ea468cc09058a0b1c60b47eb8fd62d94622817517b916ee0fc85ba9173030445c489d80862272465cf23014d1d163808744918722fc461817b02ee2c9a464cbf716a206045e648b9816a2dba32dc3db0cb520fe5a0818f1779134e1f284d28d47172c3328d5e8cb7034432d40d9815a03621e9c04907a601ea350cbeb02ee332232dcf231e99193602090528b83032c45c45bb87a23be227dc0d108d912b62ed9004864712b419185750a5614b456d84a102f22a12191c323153e1494551864d0aea1a9435185c30b8216ec2da86a10a32144c44088c914b211042508a810322061454e8a871e82056454c824b06822452191c323095b1a9429086a306610c8e191883f06ca0db41b485250a321a8c32e85c30b6a1a9c3508adf15a605740af8d2911950c8e2e085bb0882031c21d83ad0cb6195427d883f0cba146429488c9064612b40998fcf00f5232e1258da691931a9435186a711890c8e2508ad900da2a3c1918ac6918b144c4ec483f907e2b541b68adc907f17042dd84410322062c542806d151919362948aa08aeb16ec2e0843a892b3bbc33a84948a1709046a644af98ee07ac63f441b858a0b2463543898256215210dcf670a16086a153c2b3107d086e7b1834f0bbe19c415c8fe5004a3f247e88e010435088634484ae84370ae410d86711b02177c3268d050d163ba46b7807506360a9a10dc21b06a20ae41108f670ce236042ef86a707123f247e8841b0ae90e263538e3e84370d4415c8edd04423d9c3388d810d4e05641c4828f04350e2633885df1f923f447f283890aeb171c30185751dd20a4c7ea48c3976a2fcc0ba8b3c917f22fc0c3817103062ca245fcc0502de05b45974495893e125245ec1730fdf1fbc0c48c0a8fdf2cec0c78bb08c0f1fbc5ad8ae304662d4a008c0111b9e181a45cc3db08d922de2c18ecc916b085c459c5e30b8d1fa610987e88563174c51840a1856220ac6ee80a107be0c8414b48b1803a02ba3b4c02d1de5113e1e38769089d1bfe3ae86fe81df03bc76944cd82661332455c6991c39229603a8904913f311c2078afe913b032403d433191020cc244bc045008e0be2447c047040201ea445c49f05fd2226064837c88af117422b807a910f16dc2d9804300921112442c07300f20a823f7c7ef16aa08bc57248818a32145c2898a2090ff14b42958cd090fb1eb44e248798a3a27f243ac271086a171a438c34d11ad21b61a6892890cb0d1c498485f98da32541638ba087ff07d46d143fd87fa0ffa42cc15318550cce199834f09620c544328f648667216484f833310be267a432c1570f3d21661a788588437086c683485f859e206a42cc2b91ece142c16786711b02177c15e8e571ec6352c2e28fc91fa23cdc7528f4e90a7144c48a469d8d3a3f5a425ca4f05b920962898a649037144c005480980ee38523f8c5f10bda25b23eec2191ebd) (q (ReplayFast.packedGroup 6 0x2bfc3cb8ff30d2e06a40f684c1089a094c6f043b58b5e14f4283850909ca276c5388a150b9a11cc1f48d671cae0d3c2588977041e08941138137027e17bc014869d0aa62a7c1da8a6c93b716bc29e850709ca19ac4308a111426172c4ca87cb0f921e4c3b78e57069e12c454f8225044e29fc09f8029076a283a430d07316f116be28e8c2f09fe14246e085070b5e29c450a89ed08e604f4828877b0efe26bc53986670d66353c4db82a51c8e39344bb8a6d1d46369c78689268d670d141aa8fef12ed16be617850709ca30c4430885d142226fc2e5813d006e26244ed83151ca62ae41aa8a1302ae058413e894d181a2be45fb85ef17fa130426180b916b62c4a01bc13d0cd60a9419f86b3006e1f0c2d790868143276c155831504f62ae4050835503923dd2618d06f13d6279c5bc851b026e05cc0c58df1139a2b74622844705e62bfc6b889c4985f359c7b1834f06fa0dec10482a101ae37c2324c5810b06426220ac2151c8e192420a4c299bd22b8a612c29b0701306e2e985d11201305e18f832108ad305610a8dc298271dbc2e5866b0bd63fcc3e38a6f2042160c0f5803f0982183c061866e8fe30b6c09d87f112ba257c4ad8d5920421f1c1a28305039e1a346d746818d021f1a54fc2b319d6352c54f4bb58bfa3ada3a7c74f1ea1287e50f8bb49823294c28d8a34981f37cc7954bf3a1123e7a5dfc17f1aed2ed651d851b14b12eb614a8d348adf0fa42e58699132a185c70d87ca87ef19e42c183f70add2cf633c85e4967714745394a1f8a3a287a2f2c5eb0bc92cce5df817d02f22cca593ce95138920d608582b9106926964d28bad02f22ed2349c6770d25225e0bf8bac831b06340c5817f03262cea0c6c897031a2fca44bc17302fa2cf2373c897164d18f619f86e68beb17d431e4b4d80862d32605c521217516ee29085ba864b197c192481d8d4a20724d2c17313492e060488b808b4f195c2d349478a6e3bd230ac3d90c292076280881c89d313a44a347e98ba61fa20d0c6d903411e460f9879096fb0d045be4c0980720d8c3f54c0580ca017c2364bf58296021a5e0cd310ebe0be43458e589723045408f8bcc895f2e442574b7b96f605d45924bb381a60a824bec2f91dd607924bdccc9198a1a3c64e417192f605c44be8bc082e305dc0b88bb28c6b175c31a4bef87761b125f6c68d05fd1a5633b8e710d2919360f7864c964f1a345934beb95b22e045814ae992220a044af472d95d22502390c7210e59097e2fa825e8aef15dc71242e18d1a0b825d8cbb119612f9e6088c1b03d2304a5efc029100a4172406c4ab009220325eac68f1ea52e7e612868f18512e4e1f0824e8837106c5c982c3173d2f2610381cc976f030c1444bb18a5614a461b4b5b83f23c5a5a7c04300922d6a240c581090127f6332866d13211b0e22b89fc89031a2c2408089076a2d3a323c755134d08e62e78281042208e231ec21506921b0a26cc63d09b1164e6ce856e875f164c1d745ad8cca1a4226cc6470c8619242d684d8915726247cb890087ef1e0c7f942df87ee0b7a351caff138916b634f85ac8c73160c35143f38cda22aa1d7c3af090100ee01d83f28c5f17ec2c785bd138e18e22dec5b70b7a18ba5d6c9a517e606445d84ba7912e2c9a5c8c1ed03ea31d25c0cad901662d42577c02d00562bba5b8c20503992a3627989e1896e12f44fb479f8f3e0084546487f96e221fc4f04b7190fe3162246c48d1819165e2cb859500f52db61ed8e00963b01fc0408ae68c3b10d4312861d1ee112366478cb719422c745d687b91cc612323fcc7f91e952d360418eff03ba00a2579c43b1f1210f2553c6570cbe2bca54ec3df111d18ae14a8f7c89cf035c31584e6951716e42df863293c314a462a49a5830a062c5e147bf8c3a1efa4bdcc3517aa05b45ff48e591ca27841a18da891cb26944bd834111c9278648c833d13c11b9e33682a50dcd252e5d38cbc810f021c005486da10a2712404c1f91d2d137e26f83768ec31d845b8465d99aa2fb424e8ccc8cab195432e82fc8f7f189414d8b808ec32db429a8b4c8c331b6c1be45bb9c962a9c47e4087810e220227dc3db0861137e18a8104810f021c29243d583c60be2131ca9d151504363278f56810f043404382630db62dfa086c3f909be021c1ea810c89c313d479444dd824616ea042c0d1010904360a084dd101204341fc82ab062a1d7c26d87610cae0bfa26ec8091722041427d816a87ab021c1fc8b7f09b61b6c3288e0887230f6c1ea8390810f149422a80870a490ff61608eb30cbe0ff4270408789ba059c06886a507f217ec270847d0f7e021c30c862512960e023dfc5fb07f217743df44dd8a4a21b40a084dd1297116422f8801025e34b418f810489bb3b8c1aa845f08b20fe45db86a51bd23edc5bf84dd16b6136c4a581af0cae3d2a5dbc6271bf521c618e831b00f521b65c1821909b91886310834b10da0d0c4384621869618825d0c3c11e2d18861a6893e8a4b14943104b9180e601dc0828800970b2e1468a4b7f96fe2e4210fc21f20c51886310852b0a5a333a310cc570a52314a30cc6190c412e6e0d682031c692e6610c8028972331742958cd4970b33ec62c852f18a92e0e3528d728a4b148c293852518a118863108b8181a2021a5bfc5230a4e31624a5c61912952a761a58a9c9297) (ReplayFast.packedGroup 6 0x1cec12d46f595fa02ae0a88b11109e2e74036815316ba32446418f490df21cdc0558c7f04b7046c12d40ab80da2d740a88b1102a632447a486f50e0201f405e82eb0156344a12dc305058a0de441a830a815731d412d80aa911709cc51888b4909f2acc07281271076213c7698d33092a05746478c910a47148c005485d816600ac6d28f48909f0de4072812705d20bac699892b1ddd21364c5851f133d21061f1888e9077067c61585af8b5e05e45e945af82fa05cc0bf8b5d17f6321c0ca82e90b5d20d617984ae901b08343fa42bb857604fc6f147f19c820aac44547cd867e0d0446a473f90fe002a367c3e10a82135211ac5d30d22355411a42a78cea0a9c72b45c1808a36fa208c40107263cdc20883e7088a170421d46879f5e081c0ad82468c7317ac31c42df8a2e019a10dc51f00cf1cfc03389f90dae0b7c6b3821a85bf0b7c4fd806713f21cfc4dc89f71b7a14244c089cf11f20d2c16f89fb00ce27e439f86311b1627d210dc9430d0e27d43e6898100ce27e44fb86cf043626e2367c2df13f6019c4fc873f069218c436747cd80ce27e46de873e8d9f20ec47c468780ce27e46c5873e85bf019c4fc873f0a12270a033c79713f61b3c39f86d30f461a1c1ab806712560aac18a8efd05bd1b3e36789f50b961f344dc89810f2e27ec39f9085209a250a367c79713f61cfc3678e3c8f9b1e5c4fd8a410e7d169633286770b491e5e3cb89f50bda172c3f887cd13720d2c3f4880311f2250c75189f313ee19f459b47f18fe21f344dc47f18f2e27d42f6834b0fd20cfc47c8f9713011e5e3cb8e070e7d1fae36c8c208f9b1cfc42787cd0f2f14744f7473f93e2423428c89fa8d670c545e0469d86e20dbc3f546918ba61ab2044c68b01111a0610e8b988887116c24084430a9e16f626384c90ffd110e22184808b6f0f942de89c6890312040508a5d00f216dc1a78f631ace2b6a2dbc48101421a0429b84ff0a0e1a447908a5d076a00845e589a300f229741aa8e2f06f635b40e68f3b0e362bcc2db85668d23120405086810a6e141c52e869d0d661a443f746b39dfe02bc59581628d3b0d54717818d03a23a0477e81628d2329744088fd3116210f2340c3150f32394c7e9815715b9120622d854f0a6e1a0452e84811e420ed2240c5370a0e120456e812b1fa6134400e869116a9120609884808d230a6c6a681628d032eb414a8f3b0c6d18be2f084028b5f0dec7a08380890313441f2862e87e718dc79d8380876b30a456e42a99822147428f8a1a83a3225c4d241cb8ffa428c01441a988b637c2050c0a10da638f4050c4ff0a0e14240d480a1055214f452c8a510bda280c6e08a550cce287c0e587d90fae1e2c3c9876f076a275c34681d112c20d5434b8d2f14950746346876f0cee17342f68891111a1a5c5258583167a15c47f9902103a23b3473c86910786030c23788410cdd0ed652a866714a2280c2e6868d1cae0d3c112822714fe20144068a4b106a12a20e5ca590cee356c0e5834b13ad0aa628484ff0352028452885071406173452c8a550552275c1a588cd0fb21e4c50f854f088e2abc73c42a98a1213fc52c86670a0e280c2e681cb0fb21f5c3c9876f1cae3d8c1a78d671a9612c4107891306fa0dec53f89611efa0a04525834d0fd60bb458041cb94b219dc09d8d6712c102860d484ff0a0e139405081cb0a7a0aa44ff85d11f8219ac3e18ce308ce19dc09d851f12ba286c6b389d306961a5c6bc8a468553072c05081a90a7a13fc272866b132a1f243b787cb0f1617b428f83b505520d141a589d513821a3434b89c50b061a0432f8ecc876b139433589950f86338c28f87c90ede359c72b84b1044a089c09f802905520d344a7868d0fe220147ec42a9932a1f0c671851f119a351450e86971491072e0d484ff039619ac28389ff0ba2028427282a913a60d2c2338fc11af219dc28f87c3148e286c671813b1cc90aa60d484ff0396141c4ff80a108ce3f0433b87c319c604ec6b3895c839702840d484ff09ca072c33589950f961e4c2e585ed0a3e153c223860f0b020aa41a2818b02fe06442e48bf720722f32154c9950f86338c4668d452121072e050866b09ca26543e587930b9617b42a784470c2609f41a7837c814306a427f850709ca281444a889914a6072c4ec80a10a7a295c1548a210d1a0ed434b8a4c876b3f043e4876f0f961e2c33585d10aa617ac33c85830f8e29bc57f90211d9a07b426084c3089a11bc1f98f1685533f043e18d090f921dbc3aa83ed134e3f7c2c085870b06293474a8963068e2d4c1548ea0814313fc0d481cb13b2294c2838a0509ca295c2a7844701422bfc4cf8a4d00d6258c1aa8cdb086e17220e5c1a909fe141c5028fc10f921dbc3e587930cd617445298a571ace395c7b1834f0962258c113891514fe04fc2328481149906a628e85af0a7a13fc2838509076a06a45388a1513da173409e905116761df43bd86670ede1acc50f81cb0d2e29b20e5c79314fd06a61da85af0a7a13fc2848dc10a0e139433581a910ba28444df8a130b96265409e80370f961f243e187930eee304c23f851b141e0f9c70189fa835313943358b7903960fa4239813d0a3621344f389eb139a06a44e286978c02380c76183b90e7e11e43fe41a99b6a1f243b787550f961e4c3e185d10b061f1c5378e4d2042))))) (q (q (q (ReplayFast.packedGroup 6 0x104669d84110d5201240218683110621ac54284b6882334ec53384f50822335225bc049008a1972023c8af1a1e234c2658047096e21ea023c8af0992226c68788d309d6132c023806109b63e4466a44db915e12f446740478092011c2be8b431181132e45784c91136343c469858f088e132c46084db118e172c3b688ce89b713246878d970b1d132e45780471ae2143c43d44b7896e13d45338cd489930fe4457858f00be01945a7846d100e145c43d44b380860114571449589f21f1a22bc33f029110fe024804508ea1a342594411a14a12dc43943b787f2136c0a98e0e870b059c2bc816a86b32d1c0be817916610bd633b8ec111990b666228173180d003672a8d7104021a24300902b1cd6003404c847909921b0a164ce551ae208042e0810908ae1a5a127ce830015088e02180490b1e29a46024149849e0524164899b044626d20a4c14905a238f44da42d18a320b72164c51d136a093e71e81498292266c6c3814913361b4c28982dc8293052416e8d7502920b74111c4ff0a3e088a0a4c1490a3226d20a4c24f13660b244c385d109ee14843528149105a3f043e587630f26145c4c886850da20d64233892d089617bc74283f90c0a33e420882810b8e050415b868111d10b26280909d0a2e2642127c5030d9a1b5c4da82dd0a2a088e67e899083bf02842a441cd85ea125477e4195823e02fc1ff4107986605cc5fe40fd83ea07e4308409b8b1e10fa04cc4cf0995018e3468d8903c6336c30181df04460edc2bf88430216397200ccb6101362d4400c8151020e2d7c02283650301006600c896515ce026c5a8801902ba2dd40318b67081e053c59f8b1d020e2d7c0238b59057a0b5416c8b5680c7026c5a88019029e2cfc58e8ae7020e2d7c0238b590036019403182bd05aa2d5c1ce823308020262031c96500332b9c04d8b51020e2d7c0238b59008a2ce400c8063164a04441278b57032a03f40e6822905a202ec16440fd964a011459c82bd01fa1c140238b59049e2d5c0838b5f0222026c5a8804916d20e342af8b7703de0f143b982c986de0042127c23310ad06565b3809b16a20194244848716ea093c5b9409b80922da40238b59008a2ce400c8063032a044c04d82c916ae0734114850b15ce2b644b28b2502d60b445b383850b5e07bc0f58e9d16ee0044200840b16de1bd4273853716e516be0248b6916ce0efc11480451672044c0308065071a1f04205848716de2dcc29b84d485a301245b4804716b20e342af8b7703de0f143e0840105a1142e04d82c916ae018c00c81cd014a1c2c022819505a22d9c464848902b22dd2168c01b00ca0e72164c09b008a2ce4089804916d2011c5ac806100c600bc0f482d116ce142c4b28b2510ae0b2411487050cb617645b7450b808e2d6404d804516722b9c11988570e150b460238b5903d200bc0228b39022601245b4838d077e0b445738ad904661f043748857081e1bdc5928b751dee055c59f42d185a22c9404d896485a3011c5ac81e9005e011459c811300922da4030805f00c6019442b82c904521c1446585d90b5e2dba04dc04716b2011459c806100be018c032809b164a0b4456c80bf117200442858b5710ae08a432d864d119516be21085ae8a17018400a80630482142c32d864d88422d9c2d7c48916e90b4615e80451672026c59280fd0e0a1d440168113020e2d7c0248b69008e2d64030805f00c601943268b770e022d5c16887070abe2d9c1c28e39072a16bc2008b6f1196102c573470780922da41df88348e030af40228b3901362c9407e87050e32011c7878b5881370af40228b390226041c5af804916d2011c5ac801b00ca0b545ab87010e0e2b9c1198ef10fce1c5c1df86f916ce3cf404d4707808a06545754701832a2b640aa80451191041e0228b391076216408387011649041e0228b39020e056c0aa8b5102da2cfa083cae7005620ec0248b69020e2e0438683c5077e2ddc5b3855f0e0e2d5a386c859008e01145ac81ed167204541c68f16820f216441d8045167204540a78b3f01c6041c386873b1a42213a42cc859164a0b145b04859857a2592427c18300220da45b2483b808a2ce40248b69093a2dcc24b89dc906b157c5b3470b92ca2c92383c04716b207a40228b39022a1c1c5928965057a3c147874707858e1c063858f268deb079c37a81eb16be00441f180d718111bd61e18b5102322e04015838d03da1ba438a848716ce157c5ab82c71e1d16be243848916e62dd409a85371f210b2616480fc84b70b5477640118b5e30ac0088bd304b606145fd425b8b5e30ac0cc883b0dea323c12d814f20c22a8a37ac5af1856053c5ce825b090a324212dc5af10b102ae0988efd01ca3bbc699849f1c8100460558c8d01aa213c5ce81270dea03b40a8806d02a62c445ae8c9101661c046418b11008a01ec43881e718fe0de408d825b058a0bcc39987351d4231d437980050012121400881d7191e081c7468ab08deb213c0558c8d0dea31fc383870187c21c02383c0ab191a035402288708e030f6c80346f597f602ac64686f50e0e1cec38083e107c6323c7438c928e03049c02280ab191a035403d8bfb0dea1c1c39d884f173a1c0464787911d0e31a41038c928e03049c41d84d48deb213c5ce87b9190502ae37a884f173a06543c28c7f190602ac5fd87b90e0e) (q (ReplayFast.packedGroup 6 0x2b4202bc5550aa6125c2508ac1078a0e92028c1eb03de2ab41058acc809b29d4055404b8aae154c02b804b152e046408f811314fa2ad454182eb1dde2aac38985570101012e02880570aae154c0258ac5023a045c0918a7d15062ad40a780e505d60bb45448aab03ae1c7c37b804c81030af416a80da809b29d40ae815b159229dc03f8095084a10042068abf15862db4169404b809a012c02b85570aaa154c0408a83022229f427e8aab03ae1c7c0a781d489fb02045418115156a044453e82e71576053c0c18a8883ab2a2407186df00fe043e0ad8a7681b706ec5544081809a012c02b85570aaa154c0ea8a79021e036c07680e5151229f4040811b0dbe2ad438f82eb03ae2aaa087c05900ae043c53a85570aaa154c7698e8d1a66125c24f8ac11c820e943ad871d03ae14220eac05900ae043c53a85550aa6031c0ea8ed31d1a34cc24b849f158239041d2875b0e3a13f4284caab05d62ad4777811b14f9075602c8057021e155c2aa8553004a042c45880e504a229f408d8ab505d60bb455581d50e4a1d741d18ac107ae20343fc44fd8aae154c0eb403789de00da1fec5131419011e0238b6b0a662d2a1f9c2f91be60bea1c2c51d10990cde28e8519147d06861138143066d05be27e908d128101e61c28603127e068449a893d00f224cc27c8fc10f921d544d380f91ca501e603c893b070a180c49f86750a0e05bc277893707e60ff43d0842887fb19d418f81c907fa3b9c1608145055d10a628384610852410c1cd80a300910fce301893f070a19d403c893b02de13bc49b8507034224d428f89410da63eca0b7c93d034224d433289950f921d543b7862e80f30e140cf8603127e19d40d086d90a1224cc2838cf308c6176c32e8a5d00f233b41f983f5126e012425980af09de040c28a816e8a1324f40d08509126919761c286d909fe067c0d08cf314ba01e4676864d8f420122301cdd90709142627c8fc11f3a1f221c2c3850da6250427ec1a10a3e24d21c2c1a1126a0e1428d8936870b0e140d0819f20f6132c27f854b15ae008c7ee812b02ca41dc57b4385834213f41c2893e89fb13e44e88932870b14241808d8b033e152c5e2838500f20cac1c041a189fa25040d086c7127d13f630181a1127e13f428e89368c07146449c41a1927a068449d8603127213d41b080991389180e0d0893b0c0617b449e86650a3a24dc6b4847512663f043e587c90f161dbc34688b710f9180e76b89408343180c0d089388c0714644f1894083b31734225876c838307043ee8fb903b233a22f3c0990661122e10c8bc686030c042f386030d8e19343388e2b1ece1d9450284e50a121734522844b14ae1db45268ea312c617bc201860f0b02122a201c7a50eaa1dbc2018099144119362f385130951184666c8166897f12fc37646038bce146425443018bce0c04254c6bd00150ea6328864f075212a2180c3010c05181618b81c50ebd180e36385131f42146452945f9819621d22f2c31512560be43468efc8bb319f451e45c186961fa2236c19908d916f61a082130469122e2458dd289571b640ef43b99ace19d43538e5709620d3c15387a1044a303c35942c98772003416484aa8b5f19a433b8708801b0ee4006453f8b7e16e406587ba8a7b04ac27641df8a7a14fc29c8015802a077a031c01500c50a9e00a82a6888700542214597802a1a020e5c0150395163e00a8c168afb00542de40a1802a0282240c015090115e600a8bf48ad700545ef452f802a165a28ac0150f3d143e00a8950810f0054043450b802a21c21fec01507f90c9600a83248a0700547e541a1802a068227bc015208913b600a87ec841700541054433802a10ca275c015108d139e00a884289b700543314335802a0cd2265c015106d132600a883088c3005423044b7802a208a234c01508d10abe00a82ae8967005440f4499802a2072236c0151e3d10fe00a88168823005440943f1802a33821a9c015101d0a5e00a880a8447005440241d3802a0a5a0d3c0150ffd01ee00a87fc80cb00541f84061802a1eca02fc0151a5900a600a80288093005403d40478a6214bc5a440458a563302021c6650b961aac3e4876f0f961e4c3c585530bd6160c3e38a6f0cf23fcc810801b01fa183c09183e71f1a1e543798253034e074a00dc5eb0b061794765860e80333b1c6d0401782f22d1200ac0150a3a005428f801b033e0064021804510d213fc4438af70d7a005a00dc00b0a32005200cc0450b1e010c00d819f00322b8a00dc049008a289425540198a82170200bc58f08a6005c27784f9002a214421f8796802f139443b885b19fa13b444940158b1e010c0228015002e14f42a3801b00322bda00dc01708a6163a00cc58f002a005c2a085470036010c022806516660e742418358802f163c00b84550031005e00b88af002a163c0308c05169e0fe444d850f10f61b3c2e04019802e00542c7805f00ca11b471586da802f005436986d1044500560238019033e012400b8015008601142fc868306a605343f740198966011c2c785430b8221ec02480450032126424d8be28033010c00c80470b1e01142a1818f17d1011e023858f0446115402480430d063c642c7805f0092010c03284111a761a0c264846d1b5a229c43b8a850ad612da264c04900861a0c69d84111236229c43b850f1125) (ReplayFast.packedGroup 6 0xf2c1ca8097010100c60988051006215541f2805b072a01f45618411155a032c55a80bf019e2a5a05fc039150600f402580bf07fe13cc0b68ac9019b055c54440cb80fa2b0c2aa805100b60e540988433128e0344564840f14ed025e3678ad080fb1554028805b00fa0e52040cac300fb102c2048a7702c22b2202dc1310aae016c1e383bf15862b042088aad00ae2a5c06580d50e3e1f1438a8aa9037208bc0874057807205e4541405180a22a5c02b83c7077e2b0c5608039150605d4040405780a22a5c3a4803100722a0c01e804b02da05d40bb8a8914f22aec7a08aad017e01740fa81eb156a0b9c55540518e9a00c40288ac5090e02dc53e40518ea61c74065874b0df21d243a6803100722a0c01e804b0aae155406f8ac300ae02c406980c7019a01745568a7914ee01440fa81f1012e01f45558ab5155208a436e825b01ba29f202bc0df158604cc3a9871d01961d343ab80310aaa154c02b87490ea600e4541803d0096154c1eb885503ce01740618aad11ae080c5558f131551037e09983e1019f150c26a40cb8aa60f241e383cb077e2b145618acd158204cc06a88410f8a2aac5828aa8816f00e4541803d0aae15540ad814f14ee2a2403f80e30db9020621b8a7880a71a3c1e8874f0129013604187b48073014c55580cf02520ba455d80b7157e00e40f381ef03d62b3455683f101a6032407d8a968073037c53e802d016e2afc067812900a62aac01f804d158a012c2ab85550aa6075c392871d0eba020410280cb155a00e456183cd0dd602c41e9805680730f6c06b80388197033c04082050aae154c0298aab03ae1bcc06f8a7d005a02dc55f82e9157600fc0268ac500963e3456183db104200e454b80cb01f705ec53c40818aae154c0298aab03ae1c7c38a80b7157e033c094804d158a2aa42ff822901020f341e88ac3159a10441068aad0cb608bc53b40818aae154c0298aab03ae1c7c38a8aa90bfe033c06f87250f021c7453e802d016e2afc094803f00961bac05884f7159a1624143808081bf033c0298aab0aae154c0728eef1d3e0af455481e91d1502de06780531556037c53e80e5016e07a474f8aa881bf01342438ac4819f013456280cf14fa037c2438abe81bf2ad40298aab03da155c2a981d70e3e1c540678a7d01be2aa40268ac50e4a1e0404a80ef8abe2b3206fc557058e06ea067c04d158a2ad42ab855300a62aac0f681d70e4a1e0404a8acd016e2afc77780bd8abe1d7a05bc5570aa6014c55581d70de600fc0268ac5009600c41e486e309062b240ae8161152e02e453b40958aa61a3c0fc83d10b15015e1d18ac080a70bac55a804d158a012c2a98053159a1a3c0fc83d10b161e0439e831080a70bac55a82f705e229d42ab805301f60bdc1788a750ca202dc06f8095155a014c10082eb156a0134562804b00820f0c05e8ac30186015c55f855f0ebe2aa4777802f14fa0b1c2b040bd809a2b141e1804100960f8c4108a97017e015c55f838b0abe100420f8aa91c5229da05bc095155a014c10082eb156a0134562804b0aaa154c24b84a5158201041e183a50eb61d5c39d8d21057a3bbc53e802d0e523e3454b8ac307c6208204ac0cf021604242088ac301de129423b8ac1012a02dc05e8a79169a29da077c0cf00a60bac55a82f705e229d42ab88a901de1982067c05305d62ad417b82f114ea155c06780fb8cc23904077c55d1dde2aa453e82c717e606ea067c2f705e229d432880cf012a037e56083d90be5033e17b8a75019e2b0c06080ef152d033e10083e310422a5c05c80b514ee29e41338efe812b013456283c30082014c1758ab50096155c02b8abf0abe1d7c5548eef005e29f437482c711e5015e0268ac50786010402585550aa600c4785805d0e721d741d284b9090e0c3c8188a7c80a708041758ab505ee0bc40268ac514ea014c02d809503e607d40788aa9155a06ac2af82e3157e037c30a80cf0b3e049420880570b2a1ebc04d40df8ca201345628a750aaa154c24b84a702122b0420883a515861d5c24185290ece121c5648451001629f40ae80db8c160282067cabd09b60e3a02bc5550822012456180d3019e2a5c53b85350816113a026c12b009a015c55582eb156a02540fc849f1e722b3202bc04d14ea07b40f481ef00ae2ad45548acd0d1a127c172840680af07b40f78ab51e762b32026c0fb01b6155c2a980571556075c379871f007e013453e802d0aaa3c8454480df0dbe01fc53b8f21152e29f4016812b00963f4c012816505ae2afc0888ac301820f1c371411187c23a3a07dc5570aa6015c55581d70e4a1d742aa80fa81b7155c2a980571556075c392875d0aaa036c07dc49709420e9c56040db8aae154c02b8aab03ae1c7c01f804d14fa00b4095855511fe2a2406f86df00fe29dc0af8ac909123e9c55f4057809a29f406d8a9700ae03ec1ee84cd0a8a2b4207dcabf029614ec2448ac880af036c54b82eb156a0bdc178804d14fa00b40258a750aae15542a98497093e12843308ac10082015c55f83bf074a1d643ad873b09122b240a9815f06162a2453b80fb00fe1b7a02bc3dd00ae156c5664057805a04ac02b81110eb602c439d80491f3e07ec554411189422b04020804b00ae0f1479f40db85e605fc55d409594ea07b40fc81f315562b3455482f105ee101a040caad06e2))) (q (ReplayFast.packedGroup 6 0xda41b78013161a0be432a810d06ea053c08280eb00da3ad202ec36900260dbc17c83751ca634c413d814f0d1601b4282404f8572359c4be4013824e034c1b783690026013c3cc827b1ca23b4c10185e50092017415080658762141202ec12701a60dbc027827b040601241de819f0f323b4c4d083691ca217940ae815b057a004c03f837504ce0e3402e8f811b3e2c7c6518adf19ae2dd401581f9015602cc3378cd480bb0da4027836f1ca21794134826704f606ac09380d304061e6420887f50135013e05d8013824e074c147819f00fe0dbc1b4837500261e6413d82ab1ca2245c6998ed3048208f412182fb02ba01944d085051b3e2b7c1a94013824e074c14d828f00ba02dc1ba804100fe02041b7836904fa004c02784e501023bbc038404f809e02fc27a89b6817f02fc64f82c51dde2eaa05fc0c7017d013e27a89ec802708a402780cb017e098c063816f13da17bc2e580130f961e4c7428613137e111c2f480a507364152065c07d009f327c6658c0702ba057c5d58b1b0f720b1484787050df6013a038c28f06de0da41ba8169048201f403840b7833e049c1ba804100fe02041b78369029e054c72980b7051e074c06680c19996032c06040cd81da23fc0668491134503360a9815100ca12446cf40658bd2019427d8dfc81972ebc1628ca2818f0d1c19f8976818301f405fc86512fd02ee1ba804100fe02046d383750082067c28c88e4816f0dd4020807f0102067c0a78e53012f239428c8da6812b26a41c686211756327c02f8c711f8a2d9408d81f311aa02a478b4081824e034c1b78369057212c46b38fad056623fc6f982fb03fa235c84183b103c901fe1ba8d0e80fb0d2c1a6816e80e32eac64f8c710f22301a036c2670301017e20d885e80a3029412384131baa0f6c0e9404b887217e201dc1af0aed00460088bd9007601060208cb700a22e8c242804b19710106020819f00222f6401d813300a22e8c0258cb909124184656404b80222f640a9804a80bb067c0054051802201040288bd8808300445ec803b82f230ea008c011007630ec020852d0a4e14ac6598cb9196e04ac0884041808232dc008803b187605cc7908c02808300ec25a800b00da153a008c03b1876004465b852b00810046008812b007630ec020852d1e0e32ca020c00b0023125c01d8c3b0a42017c659854f018212846578041078201c45d1802d023200443b5805d08021d7403e4011807630ec02f854f098e04ac0f3906902fe2274654801105d207d464d407d9e8a3cbc6568383179501c602f803b00fa153a02fc03b00be01b62a5845b0141017e01d8ad30a6e02ac02f80ed20d210d483b8d011ace40d202fc1650077067c01d805f196e32cc294800a80bf01b40ae803b01aa017c03f850a80bf00ec65b806d02ba2e8c08e815f15de2c5c02f8c0319361e446378071104201fe1ed906680e3326c65b81fb0406081c63c8011197641e401f80bb07a234aa036c19f007632dc2918cb880bf017c01dc19f00e2128401d8151180601b421e8eff06aa062c654406d824e3c1a01dc03b197201b45c98cb280db01b46018b1700fe01c42508caf092e020465683a10dfe3cd2040c12720c101b601d8153197100ee58b807d09ca05a403e8ba3024e01b45b0819319520ba41798369193631e400884af0236095c01d83bd09a901f656980aa80e33b4c47f8c0301e201c406388b11b9a0edc198407183122d8202dc05b1df9017e0a78153196e2e8c2428cb880b722a47774057847e091478e405380ca40ca028c14f009706146014039863e3e9416040318dee1e3a007c00f14fa00c45628039090a2b2201cc057152e00c4562807d00722a0c0078a7d01ba017c01e85570aaa154c0af8a7700962b041d387590dbe01fc0a98a88809700e45418081086e063c53c403180622afc04083db00a1003e0078131012e0202007c03915062b140258a77001e2b240ae8a9702da0332025c0391506056c0aa805b152d003e272808100622afc04880711552012c102800e809701c45548031157e2ad4077807d00be012c02980950a621e3405b8a96801f04bc74f80e7001e059a038c031157e02041ed807103e207cc5568ab501ae143a038c0710a6202fc54b407180fa020401c8a83009601c456683d100a62ad40678775098a2b442a380ca819f017c0188abf01020f6c01c8a83007a012c37787730162143c556407180be02040188abf00722a0c01e85570aaa154c02b8a9701aa04b40a78a9d15122aac071807f0dc22c1202fc031157e02040168a7d005e2aa40158a77019e2b14068841f0aa60ab41ed803915063de40388b6d0abe2b0402f8221159a127455a868f10dd033e06883db026201c4024408180722a0c04080cb82f22a5a040c081151200e40c28a828103054c0188abf01022b141ee8039150629d40c7819114f22aec0638ee104e218246928f4f070e3c6a040c057152e020401c8a8303062aec1b68ad0817f00e4541814f030a2a22040ca8902a62b240a7848514f901f601c849b150500c60188ac5090e29f42418ac902ba015c54b403180622b0c1f0805180ae2a5c09980ce8063155402883c7072a102c53b803114fa1224564807d02be2a5a03ec55500a20f1c1ca840b14ee00c453e8489159200e4541815900b705b4544403180a215540988031159a) (q (ReplayFast.packedGroup 6 0x290a171c1171b810b8608b882e85b3045c41942d7822e1b6a16ac11711750b4e08b8890859f045c44642c7822e258215dc117125d0ad608b89228527045c51b4291822e27a213bc11714c509d608b89ca84e7045c4244271822e2112137c11714a909b608b89d684d3045c5254267822e29aa132c11712e5096e08b8a7284af045c505424b822e25a2122c11712ed090e08b8a3a847f045c4f6423d822e29b2118c117146508be08b8a14843b045c53841c5822e249a0dfc11714b1066e08b8a50831b045c4db4183822e26720bdc11711d505ce08b89aa8273045c286412d822e280a094c11711b9044e08b891281cb045c48c40c5822e247205ec0bd018a32fc2428ba4818b121c2418ba8817b252c662405d85b205fc0c58bf680af045c0658a87031a074425880c51a9e0df402080c9017a3bfc7088057025a044c0c1805c818b06340e880c502ce058c25580e5024a3bf404c80bd06ee0324094909b0bca07f4788412984ce179408240c5a1162a1c0c681d11dfe3844062812d1d0204a40b280e5024a3bf426f8139052622740bd83ad1e3504a608b83ef095610842138417087618641bb863302522032096c217051e038c1758376822738bc1be8e8104ca1072065c0cb02fe062c5f840cb986a05cc5ff40bd82520c54043cd3d02c5018672980610bfa16fc043829b1dfa08bc139408782b6004c6004061837e07144568e53062a3ac45e08061025a0db47e3819b1db5018614d83151ca641f41188c01146208f454580bd0196018408984d3010d018608b821d037e055c030850c847b071422f84590c9908c67588e53115a08be0aa8eff0fdd08b61748efd1ca1044e096811284430ad48134219819a05aa105c117041642bc535420b822e146413742098412082c587822d160d082e119823118cd08266368c81045e2c5201ec03d208d081e0cc86870335081610887270ee208e208bc2cf022d080628f851d013501e62c0858300f107ee2c085831d2a239a0fcc089138901e6593807883e33cdc1ce8b6d00e62bca0f4c64908c906ae0d58b8d189212145c441e780460074748806081bb359c72b84b11a960ae42e28227027e037401483b3088907961aa8e2e83ab0adc01441c1862a0aac3458355201d03ce32f82b501e60cd20ddc5e9014a059c0cc8013033a014430f8a3108620f6c0e380488373086415a81c083572e3424184891715066e1f180d500910616302819b0bd20294230848b0a0500662e58018804f009c01284ea82733bfc13282910271060e1b8854c82d31cd418940838482080c37e832b0f7e3b7c312841f1735015e041820902d205ec02b8d4c82f7108c20c80a504da0a820b4c4550f7d04ee6f4816682733dcc7404131893e22a200ad0b1002904be3058014822f002c28c83010d8e177c7d084a910a6177c25486c71f4204c408b8513133d045e19986c71f42177c25488c5054a177c35e8117025e1b1c25481391f420c040ec902d1ece1394098869f067a003c289868b0ce2177c20186010af616042b984651442133c4b141398d8e3e6c2ef8fa1027212a2098c6730d8e04c433a8a1714ca3e8409cc51314a504c608b812f0d8e37640058fa103b240b436385e6825f1b1c71582cf141a3e8408ec513140904661aa8962822f3e8468786d70d9a212a01cc4690db200e2089c131010d044618b83190091043e0ba8b5681f704dc1a2905e81e30ad43ed40ef8326064459a40eb831e2d8a071c2751c2209da06fc217049616d444540dd811641dc851802881a7138c15440cf964605f40bc8b20819b04bc80140cb8bb610b2063ce271b56375c50a40c182620a74276829f10aa10f2022c0450d9630fa050c0a10aa102fe36d80108137026c15480c10662116c0cf80c68137288419880cd0196067c50f80bf0902031c2a5845d019e03744e0833f0136163c3cc8fb501a5037671882bb01a73f4c1da40cf866203340658a1f033e02fc063845d08a6120451085ed017620041a185c11dfa026c4e08e21076903360658a1f017e0042065c2cf0661031e240854c81831b6419840bf94420cc436c82a903be28742f68677017e019c1f7845309ae0e7c0608d590fb21f543c586e5167a28643008e7f1fe23d7405d85e11dfe424c3f189c081830d341a5894f1ace270205fc6770d36218c43384f91f821f0c67188cd02760d2c4a789c10c120d6c0218a18817702ec28e851f120502ee48a851b1215011e0238760816f0cfc00840b38bf61eea055c3450081026e3608384812f178421440958d1a1fc2040c3630d3901fe2d584d880e3170c29f404180820de2036c12317a9019603d813880bb24a4472404180260dea01ac29500c9004e1ba8e3d00ba004c58680d3033201241b4836f009e04341ba8041033e01c40a986bb006a0a3c04b403586ea0dbc0098369021a2c34069819900920174036807102a61aec0a883bd009e0be40208ee1006a3bb404a8da6806b0dd41b4836f0082004c586804f01a60664024805d00da01c40a980c11dc2043435d815105f2067c01a81ab0a0a090c2c885631bd60e5c21f8d9e806b043435d804f006a40040288d9f028a050403f82e10296002c2708a8d00fa331a03fc2f90d16078417e8ba70cbe0e441d5809a80e30be432a80d30302099c78880af0c020ebc1fd808d11662eca036c05d0332) (ReplayFast.packedGroup 6 0x37e03e82f0813b08341b980130c6e0d9468883151ace02fc0ce850b0016027428c82f0813b0f7400980df042e056c0a8809d01c603dc0ee81d481cb0c6413f80e4841b08340ce833484371444207840915e907de37383d5077502de12d80b7124a0d040358010816f01ac37880b704b501ae12d829113d6067c03581f714263f043e4873104362494147835506ee0c1418a8149059606cc2f1824884370a444f5825b0682084c0fb8a131f821f2c393806b0db2119c2e5819f06aa086c0a4863d026e08ec09e8a5684771b64112901a83ef01ac12d86d908ce172c112829113d6387c492821303ee052431e81370476406c52b423b80d6387c492829113d6096c0fb81490db2119c2e58213027a18f20fbc29113d6096c0358e1f124a0d0433586910f961c9c10986d908ce172c0cf8225057a04dc0b3809103ee08ea15ec25b0682084c82f8345043501ae36c8467004e249403582b59f2e0522035c25b0db2119c148897500d627aa148c25b0db208947fd8a57096204dc09f8143056a0d447108dff0572194c0148f631fd60a4215ac6d908ce009c7b1892482773bfc09d41bb8a0e06ea153c60102e503ae0758bda835730fc5c38c40817b06ac05e4293998605fc629427f84fe0c02148cb79142509fe18c84f11219051e0a3813884cb2dcc29a8b6e82430484482424f8a0e0402030c06104f5006e33c801a8473269c2ea8fde846b009c11a8ae90a260b7428e9049124908d601382b511b6427c47a806b0292268406588ad0f46147c492422589560b5a01ec1ed007908167be85c8804f4234013824e80630d0c19e8290804f08442f782810b9e182c018825b0d3208140a48343144642143e589eb0e4e1e4c72b84b10472184c1138225001e02fc008813f0ee2111c01484ab004e284a102c25b077209ec4f5866b036616f2018c0310a3e032a018c5cf006208141488235029226840da4235867a146428e85f505ba09bc1f390ac840b427c0dac51d04dd00c61a682b1036a05241a18030836b2684153851d13a900c634d82110bde0a042e78cf70cda1f2c23582350e4e1cac3c986430cfa06d411c825f08ca184c1028030849f42344ba824f02de427c28e895e849f42344ba824f04c9086e18a8d0304f500c67a38031079d07de0d9827a81970a4c10d89c9211a28e406581f708ce093e2f685c083ef423451c81f70db20b420fbc2930196423451c821b13920ac44aa8295057e28bc2f885c0819724248468a3904fe086c4e48293049e04dc0fb832f08ce172c4018955057a0d5416b819f01950cbe149814913fa086c4e4908d14720a4c13f832f00ce17444018955205e28bc2f885d8865f423451c821b13920cbc1a48e1f12a90cbe10d89c9211a28e414982a504fe166c33e8a2f0bee40bc24c8955143a13bc33f424f921207dc13f821b13920a4c0a489fd054a0cbc31e832d0b9617444d7846700ce1f3c35784ef049e39f450e432f843627248468a390526052415289fd04fe168c1a58df484ff086c4e48293067e0d0413f42bd8436272414981f7016f02dc0a4427f83ee052212cc3410021086e10d835d1471086e28c82dd148228e4549820083ef3e5c4844185984e2f440bb8c84823304644df821b030a04644df851d14be26ea0c2c119137e14644de4119823241244de4119a0fe0b7a080c5e11ca61e8413d81010386072423080fb87ea13aa034c039037e267c0cc819d033e01a44ec833f0a5e02fa034c069037e267c1b9801106860da2034c19d133e004c258834f1ec60acc6ff82b90d9205440a7891512c62f24515805f04b2181a01cc3b913b20c543af81b31ca206fc33580691f2e24542e990930b7a0d0410987cb0f9209f43938755214e08ec048811901f6291427a8acb007103ee0cf872301f6059a01cc1bf0cd60c5472880f900720af444a889909ea39b464c8cab144207d4454846f04ba0f243374119837e424c3e4875504fa0d042e9866b01f2225444c84e502ba12ac1bb8a4502720d141aa81f708021afc4b18f330c9609fc37c825d09260f2425f4069862a276415581bf00220d046ee8914807304641dc89d9037e19ac18a875f0366394c07c803914a6172c1c982bd112a226435587cb0f921c9c3aa8f970abe01a4249891508de3e641a082131152429c56784dd156d04661dc89d9037e19ac18a875f03661e6401c8a5309ca40f427a8a45033e061448a85bd04fa0a0408c837680730e4c1558e530f420de4197819f0886428401c81a707ba1542197ca57037e2914852832f09ea0dd466a43799ca603e40df8a570cca1b6452290a509ea01a43aa87c91f2e38cc48a4375837e00441ba8379122a0d0425889d886f30dd41bc84e5096200440df89d9067e267c1bd8a530cd60e0c13e828f12c617bc6b0858110550e0e18a838086f700440df89d9067e267c18a8c2486eb00440ab837486f3057400883759ca60dbe0df899f067e0d0c4ec83699ec62452012c025003a042c5d3435b97ca1fcc5f04317862e283427c8266802f063c00b4099859202621a9c50f0536200219ac3e5026a01220d5c17f0355045e08b8a1e817f045c05f4333822e2a6218cc1170b750c5e08b84e08627045c30c4311822e2392187c11711b10c0608b88fc85f7045c27440c7822e031a17bc11714510bc608b8da685cf045c75342e5822e)))) (q (q (ReplayFast.packedGroup 6 0xac0008efd1dde049413d85e5006a069a015c295000e004c0158f7d1b7500ae7fe8162804703b407a865505f2043475a4009800a1b64005862d06e241f400385db052a0a7c00080130af20fd4057909d0a4a03040b2868d004a053415c84ea800b001c00980090016001401184551709008e0008009000e0a5414e829f08aa01041998d7d063a1fd427b8e9b1dfe3eea002c007000a35f2004c009000e0a7c00080130082008c23185070aa233b42594023a0fa001c00985790a020cc2003c0070046002c3528295053e000400985fb005618b431180b30d6100ae02080e50a15008e00987ea800f41f40008013000e008c36c804109022f12011c1390af1001e003829d00261b642be8015004611a2003c29b052a0a7c009800b0272001c413862d0c460c8c29280b30181001e000804100160a7c009813906a61164009829b104e2e140608e81000d008e0008d6c801315f40d440078c56059a002c29d053e000419a86290081000e018816c8003000c7a0836b00262a44009836b0002080c00480031e8201343da826b05de001404780c9000e19d411684a70046012c30e8f82804742a4050873e800f004c00481970005001600e80c90a7a04ac1c48fd30aea04c4043400380020024101836b0026000c00280230a7a073400380ed1d1a10f2003c0090002080c29e802b000e10f2015c001002609040b140238492004c1b5802318b2000400482f3183a07b4008838d00060d8c0c48bf700562e3c01682c5090a313462e815917d6157c085402b98b2048c1c68efd024a055424b815717d62c0c62e8b7f005621740368c550822317a011c17d000500160be8aa480070d54009836b00022d4453d80050046092400482f316b207b408f838d0406004400181cd0a7a001c5928b6f16d200b41628ba08007004c5a88a7b004607b408f838d04062dcc0ba8b25024a000c573802b008e035c7bb82a1009201545bb860b077a2da42b6802e808f2dcc5a8838d16de08941e68da28007004c53d800302c2011c2a8800a80472fac00188b8800f128474688ad00463e3a002c24906d6004c5a8811f071a00240008203002208a414c824117d62b9c1798b5903da001c5b4838916e6015459282c50ed20014260816880ab29ec77e84a500b5001e124836b000200241798b5903da0904573801317d608a45a8811f0022001c59282c5071a1da41e283bf106a2dda003c36b00020904573802b00262fac114824916a2047c53d838d0012073409282f316e62d641e181ed000e368c5bb84110449001e01588091e2a1be4003402f8d1e1632004c36b06aa004c57180c90769000e7bb8082800309241b580110026000c60c82c300022e3c017805903e60c2c7508735001223ca000c01300060dac124802f00aa01640008b03012605540268eef1191024e1b1875e800330640f9801105860004781402f86c61d7c017408d8c160caa017c24900260dac0018c1903e60044161802f011a0d5c1b18355069e0bc40498233160601341c68b51016a3c5c05482bb0f9a05ba05ac11b17223bbc5c74093802230640f982c3068a05ec3f280b5183a024c73787df0b021c5433e8d770e6a1f5c185830d0ede048c2d640b586aa07cc00882c3005e0bcc5c88f1701620ed2049cc5f183207cc00882c3183a093473787df0e2a15b439a8c4f06160c345c88ddf09423bf2001c249022a0dac008808d06ae004c1aa834f04f60bc404980b100aa02e405a83b5023e07cc161830b0e661bcc1a2827d05e6000c115810f034a1ea40eb825f1a7e2efa049c24903e60dac00882c30a3235fa000c7150dee0b0c1198001012504561b5811506d609ec009817d16ae065e7a0804d213505d608f802d058a3c5c25d8d7e806300c40a4416d85ee052208acbcf02ea05b45ab8f4117f1000e08f802f05860c2c39a8715036e39bc0018f17016a02e4087cb59009a2c2a046c22904920dac008801303a602345e68c19022a0b0c0f9830b0e6a1c540de408d811a3d04114824906d60044009811f021e039c13d81551fba2b640ab8b7f032e1c3c38886f70e6e08ec16181f3061508ee5ab8f931611043e0e9808d1e8208a4124836b0022004c08f810f058607cc18587350e2a06dc0048ea10475043e0878bce83a70dac0468f41071a08a4124801106c6004c13d82f31dde2b84126811f04ca2d5c5ca80b5005a0b1478b8d7f077a12ec0e9812b18e50996161830b0e6a1c0c38a827e849b306460e8b8f11a22fcc737408d84f60a64147822904920dac008801304ca232477f80af011a178c12642659dde0bcc132811f0c762b8418587350e061c5413f8b950f722fe213fc1b71cde00247848b9684cb2e3c5fb8791183109261b1836b002630cc083817d1e822d7a11dcb7b171d08961328b5084372bb45de420d8b2e2b520c0c60b05ad056e3058224826714bc22c8bb480df022c07682b90396396c0378d671bd1042e6198c5909ba317a072c5fb08b216dc43f40c785f60394063834d041103de19b882514a5035628c8310813b086c1ad4073a13e0cc2029c5191319007e0cf8133003e03541f08e190091007e0a5801f033a142a00fc315063602741b9820d06ca01cc1ee83d709221b1472b80f71dde042c21e8eff015e40dc00f8053027103de72a868d01ee0c0c32f872e81ef07fc78889a30301) (q (ReplayFast.packedGroup 6 0x359c0768f210566128c1dc82b9028603a4275806c811b0d142e4834520ee04ac7be8aa102ee2b1a003c345000d008e1a28007068a0ae40118d6706ba02341b983711ec6015c0a180d7002e228c07682eb1a9615fa06bc34500ae021483b817f0322014c30082c900de2ef414080ba811b359c1a2808d0d92068c444408d833e1722020c20506fd008e0cf834500460acc8204023868a01040578f631ace0ddc0a3814d0352076c46b84b1011a008c06b83b901de1522074cd9306ed038e4518e5b029a0dda067c2e5026502f60c38b65031e2f7204ec56902f20272042c3f92076038c27f84cb1aa242b432b8085033e033c77e88a31e4203c4097808716da02f2067c19f010a354427f8fb7207605041fc90ad002e195c32f85a705fa3d645a68218810b354432b865f0ca213fc81d83f9215a132c071819f000206941b38355010e06e40678efd1e4205ac097805b0109033e1fc8d5109fe3edc81d90ad010e07c432b865f09962a9c17f822103c203a40b58eff06b2033c2448af681d3354432b865109fe038c81d86a502aa03a4123812f141241dc083883f16662cb4547868f046906e61168221058106960cf83f9215a13fc5e2803083273df400b405580aa054c1924093800a024a095c12b1cb641dc7708f7d093e1284845819320720fe46a8816d0349064e09580dd1cb505f62df85c500e210ea00bc193002e2cbc0be8bc2803317ac2c1801881df3f740b540eb81de03aa0c9c01702fe064c594413384ce144c0df410382061182086c1c505020912085c0c10219034e2229077087502b608580ad01a600141bb81b9033204ca0dcc28f06ee11b472141b78c960a8c322848e82eb085c0ba41b199f205142b540e3815e06c2047c2170b66038c7214007811e001a029c60b00a503960728006826704cc00341b19bf2001a002c005000d01860308006817f182c05f405b8c16016a0d4c60b03bd069e31f8006834b42a4003419b8c6a001a0cbcedb000d062610f800682eb2e0c003416d8c160c4a0b4cb55000d058e5a0800682c312b4003414d8c1622920a3c60b110904c67398006824b416c003411f88d2001a08dcfc7000d04567b98006821f182c7d4410d8fa2001a085c279000d041e305859881f7165400340f78c4e001a07ac5fd000d03ce2fd800681a7177400340c98bb6001a060c5d7000d02e622f8006816b116400340b388aa001a057c6d9000d02863198006812718dc003406d819a01b40048a5c80db20040a3808f03be01b2047c0050db22bea029c00700a6023c28e8093058e146423a8d510495024e0498e050126199428e8d370592256c2c180a1068a0372050cd450f4e139427c839f09ae2512049c51d0126147469b895e812714648388958811f0d740298007011e34dc4b18521048a25d433285cb1032205427789950f961f243c9876f0126100471b896f0bd629bc3e385831fe6408426084c303da405c3074093800e0d741228053011e34dc4b188611299023e4ba824512d6144c4b18cfd0f5a13941b0896e80a70d7402989570a2e25ac0418a9312c5020e28e808280a701345498052810f0fbc22984d71eba3bfc220860119e23fb2041c51b12ad01b64ef837c80b7178c0dc40178322005a02cc6a503cd0096346802480ab03cc192404d8d820802023c4f10add00de2f081c301f500ce0cf8315006100be1a0825c800f00dc846802f0066001c290804712420d0405f40479f2e00dc8468007005e00cc4d8833f0a4202fa01bc519005d00ce0178521211a138c07b402f806e00bc1548037005e034c01b80330a3e011c017800b000e254c02a804d09f2019c005802f008e254c01b80330696001c70f824f120e20a44c74055800e0cfc1a0898f120e067c1aa831507d5013601b8033005e011c4a9834b0016001c33586af0f86338c6bb8a2d099612dc74a85590361012e1828030808f00dc019851f008e00dc019834d005e002c00384ff0996406c09b804b00ce0ca43c3898f122e241a025c0071cfe0ac44834047806e00bc0694037a092002a019c033005e0aa2019d09f005e28d40058033000e093c7298a1101f213e47e087c90c8e119a019c9e7005e28d423880070cd626c419f82a5008e00cc4b88e4f135e00dc3e7859d0d5900ce4f389b1008e002c27f803314220a940038e1f0d7e2482023c047005e002c1a282630b4e077426540479aa2002a01bc67b08cd00ce003901d065100be017800b0066297c1dc82ab006e00e44e980471f2a243a023c007056217044ae85f10382291a01bc00b033e0c5401881df0772001c28e89e7027a2de40808a10806700bc01980370a3a26c201bc007005e00d428e800913cd00d609e8037067e0a942d185a1065a1adc23f4033805e002c0198a5f14a500ce0048035008e0d2c01940478016297c4e940358016297c4cc40338016297c005803313fe00d473f890e806b0a9435f800680670a94003833f033e19ac27c85d106522df401981371fc2243c4ae81e506aa077c653403187020004020402f9dae002a016cadd05d2041a015d0090a9100261a780dc800f00240cd80070a3a144c10e8ed704ed0026003800914be09da004c0070a3241fc10e4007a11a087428f8230800b001436c800b0c3618b400385db052a00241918f6e801300b4004802b02ae000400988be805b) (ReplayFast.packedGroup 6 0x3c22584e50a3202fc018807319f241c43d68157009e034419f8e530199034635180dc819b052457f808080e7002c28b8519025601cc0758315067e038a016c1310016144c28c80cd017e00c4068815900590346018800b16fe00ac4948cfd01a20f84088812c819b002c28c85130012057c0a880bf2036033c0638341067e01c47cb80bc814b3f043e18ce30eee05bc828807d92be02ec03e88cc80eb0214136405189ca029403a81c700a1029605284e5019a03fc09a816b01ce059a09ac5e9014a04d207fc19901fe05aa066c0a509ca04fc009816702d6001473f8f97019a04ea09fc5e9014a1394518835f041904ee0988030826b067400980490c3e28c427d403ba11a00ea067d08d019d00568468014821b423408640bfa11a02fa041d08d010504ce846815a826342340c040dfa11a037a035d08d00d502de84680b680e74234039412da11a0dba034d08d00d100e6846803882574234105409ba11a026a093d08d0e59047e8468c0a823b42344404119a11a0bc208bd08d149d041e84690ba81f3423417140f5a11a1fda078d08d11ed03be846896e81db423440a40eba11a2732074d08d12ad038e846899281c342344ba40dda11a27aa06bd08d1261031e84689d8817b42344cf40bba11a258a058d08d144102ae8468a4c814f423412d40a1a11a091204ed08d0485024e846823e8123423411e408da11a0712045d08d037d021e846818c810342344d6407ba11a23b203bd08d11bd01c6846891480df42344854067a11a247a02ed08d0ff5015e35286510cae11d4795402ba11a15e2010c64b1c75007e03b8075020d005e00f814b0a8214e45728a5d0042005c043800f09f204ec0158af6802f0d5400b40218296007c369803a803f2b9400f8030802f052c52e801f15ca015c00b808500120744010808b1bd200c402e83d703ed017630485390a8210ec6e88a5b001e02741f580a680af2b947908056803f007c02e80af0295017600f81351e763e2c049401f803e2a14033814b02b61202016c305005a0172036c08513a9019e09a871b1f16019c26883dd1501019e09a8f3b003e2a140a58f8b00ce0dc41b3800f00ae3c8403684f9007501b64b682930d4218340c24067826a3e2c0a5801f0a99017e73f800e80b73f340488ff680a70014098404fa11a00bc02785210415013e0178521211a033c017908d001e1eb411e81d904b500be8468267003602140df85ef048a17ac11e84cf0a36090a00dd08d04ce003c0178085037e08fc828877d0b9a1dfc4d78415048a1dec3b787930f160fa404c8609047a154c6a081c5013208f434685cd04b6199c45b801b0ca211e402d807a8077021408b402f810a4234121851b037d003e007802f211a08ba017c009005e412408c803b001e26245098665033e0c5413d8031036602bc45585bd04fa0a041bb8355129900ee08c800f010a00d4502402f80120464007908d141a00bc01d804f13120cfc05f404f93420b7a01dc00f023a2832017c00f062e003c01d8a050232003c509802f13122d4c4a6804f02ea2402027c665067e1abc3e18d09054a382c0c58b7c805f003c50689a11ca6019c03089e101f2240460d8471005d00ee1fe800f8012013c08c8053033e003c18a8031015e17b42e0851d1f2e021447d400f80a60214007851d1305003e029808500760464027833f054a004400780af0b963d5440187c9128a252433b86408077013c08c803b067e0d0402980850a3a23ec7cb89828077014c01d80850232013c28e834b0b4a280201dc355033e02bc07a80050076038418d811f0335014e08c834b0a32147c0338119009e02645038d770faa0c9c4c289a110f1013e027851904ad013e042851d0259010601881691bc9008e00280a0802b14642898374801312c435380091cae352c2dc85c5002a3dc40408040802b00241a7801505720ee47b1819f004604fc0d080291cae0acc6ff909f000e0d7400b817d1dfe0ecc10480ba802b04fc1ae804f03320054039404f86ba002409f834f03420ae472b8d4b056637fc00b8071039601ca020c34f05f207f4027403b800a02bc1bf400981da002409388ff002b053c0a88013069e067c84f81a1033a395c0a982b90052088c2e2834f05720acc6ff83b91ec6001c00a83910a16012426a83f303b63bb4712820900be0b9c4bd8148802b0ecc36240099ace0d3c7b180090075001e1a28015000e005c02983450572395c11384b101da00a41c3804080a70d146b380151ec612c401d82b901da395c11381d48077038c451803a8083395c0038f7a807700141bb40079a9612c41a28d6720ee01bc72b85b91a96359c3538f6f002a001c1a2835d02da12c483b80a11bd202c415c8f630772008c77f834502fa05fc0c8803b1186086c5dc8bbb17ce0a34390842a80472dc47c78376802b0ee47b18015096205446b38ee105660dcc0098007068a0d7484f8199027e054c0c083f31dda069c06e80c71da603aa00acd67068a02ac00f82b9034206744f280bd056612c4176850b027e23fc14b83a90051001e0cf80071ace0d1402b8023002a41dc00b8f630012038a011c34500ae001c0118d6700a60234087804080a70d1402b8d6700da064c1bb83451ace015c0c9800700460ae40ff817f0322014c5dd8255118501b67b18541000e06a41a280570046))) (q (ReplayFast.packedGroup 6 0x23841878d53039e022200ec581003a0054006851d010a238a00ec001002a0d3400b87d50dca265427287d90f26172c006819f0cea009c0078037005a37ac190831f003a044404b80a30c21009e00a834d002e1f543728fc1000100864ca84e5069a172c6168e790cb20bd4142828302460f3401080259f82013a010c7e50fc23c5a009c027002a000400480130a3a006200dcfc1001d006648889d51f2e115a00bc0150bda00346ac88cd0a3e1474065808505920b6a00ac0010b9600340048015002e0374070806b210a00cc0a44017802a000400680171f2e006400d80850071006e09e8b79049e003a00cc0330352013c004816f0bde049c155866509f23f046b087c90b061d543b789c504720b2407540178002199400a8009001a005c08c8b190f961f0c3c98ce30032003c04280250a36006c078816f03d203aa00dc3e909e22c643e18d090f9604f4672807f004201dc2d48d40803300043328009002e046458c87c31a12338c3e58727002a003404285e10032006c012c015001200042e580bd00fa4214063401b8a0e046400d80f102de084402d40198012046400a8001024e006400dc03519ca035a00cc071050201f200bc00d00be005400480010b96003400c8017004a006c04282c9010602ea017c001001a0214052401b8cca172c2f7801a804b002404282c9009500661148015001200042e58699001a154c2f58583003200940b7802f0f7a1edc3c986e51fe6183c754825312cd00be2c18679033e16b425a84f915fe111c0974025807e160c2f58665004a03b406b833f1446289c31c87c9089a11240f582890ede0c2481040258bd619942e5801ba10a085400d80850179006e09e80468033160c2f58553002a002400085cb0d3200342b887c70f1213c43d2860f080a02142d880c7042a02ea00bc0ef10da020200ac0090002172c006819f06aa005c33280151d46387c14781e5011e003c1bb81a9039e0c1418a82eb1bda02044e2833f02e204dc6fb8085015613c40c88bd6802b00040068009002e19941288015001e006c08c8b190f961f243e1878b0ede3424017802501ea017403d803b00ce19e42c180190c7240842d6844d0892048c1838288807702146b880710a3601ba012c00f00361994004811916321f2c3c587c31a1200bc01d802500c6084c01080851d2a16046b883ed0161008609e80210c2d018e0428d710097031c28d80ea80771994004811916321f243b7819f0cf2160c00c85ad088e12d4097402f801204640e781e30ae2019c012c081138a382c09e80850155006e33283550012394c18a827b0382179439181b3039e09f400d85bd092a271200dc49500cd005e05b80dc802b00342f083550a0e067c2298d6b1d260fd41cc839b0146142c00a8017025d00562838d470dce128426b4001801a148400080a7002a002401780931c3e1a7c0468213049e021c08c8669054a02140458e3b08e61d0c726851b0122133c04e40158002029c006803b014217bc2908009003602642838e7f09ae0244046810d073e173c1fb4001800206d4009c085001900060068085002a0d2c46687d50ef20004009800d00963e5c012404f8202003a025c51d0096160c00a834b119a1f543a08001002600340cf8113030609a475182c7182a04dc0b381651dfe3bbc0cf88bc809700541a588cd0faa1d043eb876f0fb21e4c0008677002617b4006819f0096013c04286670cb20bd4091806303060b3c1698307098201d409b81bb001e173421740759b8630542d18c2d176e39e2031c00d002a0d2c02788cd0faa1de4828805e809f012c00a8001001a067c0bd8669054a013c0428112809f0d2c46687d50e821f5c3b787d90f2617b472387b10252083c2d183551b1229fc062404b802a0d2c46687d50ef20004009800d1f2e0214012c101022641440074015801a002400a401f839e07e2000c009001a00041a580158a3a01d2000c5cf0cee002400985ed001a23343ec87d70faa1e4c3b787410cce000400a889f1cf21a4c17a84650fa607d414383cd096a00941828eb9003d009616c82e10cdd007e0cf852104e209cc0b78275032a0d5462181ab00c6009400f8104802b0004004800d0b06160400a80790c620aec74a8172802b160c2c088cd0fb21cac2e7821105021e6c0e781f90c6205cc153868b1601000633388cd0fae1dbc3ec87930e561c9c2e786770bda00340cf8521002a0ce414084650f36184c13085810b0e073c2238121062a394c2f280010e8a2a545cf8095002d00560048013002a003201bc7990cea067c2f0802d0b0239e4223803707ea0b0477382ae805b178433a84c90aca027c1fa81c9020605aa00ac667002a147404282c6802b173c13d81b3062a23343eb876f0fb21e4c39386770bda1a6c0cf852106aa07043918a7f055a0b5413e89c50202184c44f8213001e161c090823715361dc2009c009001a067c06d84b5026613fc009834b0a3a09bc2f6866700961a52009c51d04d900360168131001614640068013009e054c0ae801519f202fc00b810700e61232027c00d00161464098804f0922005c09581071c89013e00585170a32144c098809b022e033c0348e550156160c27a8cd6801b002c28c85130262013c5bf84b5002e003467e80ab0062045c067858314de043c2938c5e809f002c09880150a02) (q (ReplayFast.packedGroup 5 0x3042e3907119f2000c04981371b0a06b405080d30ace0d1c60a839f0b02164a00dc0010026005404280190c9e007406080f3003e3cdc00d855b15e2008c76281091e0d007e0098085056e04aa00ec001018203cc05a80fb0045006600980150032006e009808502550066000808507f203cc352868d08ea33e47308a6100b20a2c21f80650362072c1cb81091e0e3aea00bc013010a1eb4095401580261e7400080130a020324352847d08f611d407980b3024a04540b0802307ea028c1ef802900a606245f74013819e0004002800d815e042a003c1190a2601c405e80c7000e062c7054007818e3ae40384003887e33e2000c00d002a002428e800300da000c009801500020d2c00b87d5064e0ad2001c0150002000c009851d000e17b42e5800d0cee00641a58a3d002e1f643eb87930ede3e5c0cf83551d4629fc04289968033387c00d85cb0f961f243c9876f0039004e00180150002172c00680130032007c004825100f2394c18a83550382179439189c5039e09f43d587831859007e00c8015000200341a580170faa093c372801a803300540098677000e000c2f680010b96003400c87d90fae1e4c3b7801f0b820d2c51e802d0fc21f940fd860f185a1a4c2d680c30d71007e0038001001a0054001801300321f5c3b787d90f26172c00ec00904a2067c03c8355185a0cec34940198cee00242f685cb0d32067c466834b0a3a0074042883d11e225e402684cf0c12192467b89c50f961f2402187930ede13942174013802a00042f680130b82002400a800d0a3a01b2009c00700120054000800d11ea0d2c00b87d50dca2c6428e80850031001e3358000800700043358001002a001c1a680170faa1b944ca802100020054003834d002e1f54372800d0006093c00d40038002172c003801304fa00541a680170fb21e4c3ea86e51632003400480031fe626542728c2d0b0217b43958025004e1fa400f879a804b0d3484285af11dd001e00a8001000e005c3ea86e5163226540048015000e005c3ea86e50049001e003834b02dd009627280150bda0004006816f0b820cfc017802511a900be028802f001d00b62f680fd0b0e196200ec0851071004e0008015069a005c3ea86e5132a004c00e802180a2006a009c01500020d3400b87d50dca2c6400986770fae1dbc3ec87930e561c9c2f685cb001a067c2908cf706720a043cd8f6b08ca098430981ef015216042c2812118462a543c28c1f1e2e2e7c01e86b5039a2ef200ec001002a0d3400b87d50dca265427285cb001a002400e908511dd00760048001002a0d3400b87d50dca2c6400987d90f26003400e8020804f) (ReplayFast.packedGroup 4 0x1000a000400680030022002c08e800703320db41b983b700aa015c7ad400780021d1c009866b0016000c28b84f5001203ac065811d023e00ac0038501068a0d5400780e91b6a2d4c3e480e30eaa1dbc03081b70d7e01ba003c0010016000c3a3811f029600141bb8073194a05fc61c40038002001c67c8141028a12441fc880720e203cc00a86a50022002c00b836706aa034c1d98f370006139c06085c7035e165c0d68bed0ace204407b8bb101aa046200bc0010d1a001c67c814101e6201c36a849107f241c400a86a5000a002c1bb831d0636030400e85c709aa012475d80b9056e03640228bb10b2e037a00ac9a1000f002c28c800b002613d400a881b002600e405e8009018e2d4c05d84cf015619e42a983550002004c06380bd067e22843e18d090f921dbc5a980bb054a03e4002800b097a0b3468b83050b02001c0b180ad0272386465a4015822e002a008c0150016005c00d80010012001407985130a2e146400c8011067e007c0cb811b00d2081c24880e2803f01c4248806e8037005c00480150016096400cc5130a2e1464063849101d5005e000800b01ca000401880170172142a00bc73f00020014020401580161464009c013010a00540538017012219e400e80190cea021c00d839d0256000435280f307f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23762 : (runProg 6 (evenMask 217) (s23762,get4 s23762 0) p23762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h47 h64 h78 h91 h94 h96 h103 h106 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s23762 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4206,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R Z5684 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R Z7357 u94 94),Z1924,Z1924⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u1 Z186 1),Z4623,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1186,Z6176,Z1186,Z1186⟩,⟨(R u42 Z2140 42),(R Z7643 u94 94),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z472 78),Z5137,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1392 91),Z6789,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u78 Z2383 78),Z3382⟩,⟨⟨(R u15 Z716 15),Z5354,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z7070,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,Z2666,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4282,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),Z5795,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R Z7424 u94 94),Z1965,Z1965⟩,Z2899⟩,⟨⟨(R u78 Z268 78),(R Z4662 u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1231,Z6332,Z1231,Z1231⟩,⟨Z2224,(R Z7726 u64 64),Z2224,Z2224⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z564 4),Z5189,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1432 96),Z6884,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2454,Z3501⟩,⟨⟨(R u96 Z803 96),Z5398,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1787 u39 39),(R Z7128 u94 94),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2724 53),Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4395,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,(R Z5820 u124 124),Z1114,Z1114⟩,⟨(R (R u103 Z2027 103) u111 111),Z7457,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z352 4),Z4708,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1294,(R Z6541 u94 94),Z1294,Z1294⟩,⟨(R u42 Z2256 42),Z7782,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3211⟩,⟨⟨(R u78 Z632 78),Z5234,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1509,Z6934,Z1509,Z1509⟩,Z2497,Z3591⟩,⟨⟨(R u114 Z897 114),Z5551,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1825 4),(R Z7192 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2749 117),Z3868⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4511,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1154,(R Z5847 u124 124),Z1154,Z1154⟩,⟨Z2067,(R Z7500 u64 64),Z2067,Z2067⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u1 Z395 1),Z5074,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1339 u94 94),Z6717,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2346,Z3325⟩,⟨⟨(R u78 Z696 78),Z5290,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u91 Z1597 91),(R (R Z7000 u64 64) u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u114 Z2606 114),Z3674⟩,⟨⟨(R u91 Z958 91),Z5570,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1862 68),Z7268,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 (R u114 Z2785 114) 117),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4233,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R Z5690 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1935,Z7373,Z1935,Z1935⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R u65 Z208 65),Z4634,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R Z6253 u94 94),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2154 42),(R Z7666 u64 64),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u91 Z529 91),(R Z5162 u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1410,(R Z6805 u64 64),Z1410,Z1410⟩,(R u78 Z2390 78),Z3422⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5362,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u65 Z1692 65),Z7074,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2689 u50 50),Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4302 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,Z5800,Z1076,Z1076⟩,⟨Z1971,Z7432,Z1971,Z1971⟩,Z2903⟩,⟨⟨(R u15 Z289 15),Z4669,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u57 Z1254 57),(R Z6361 u94 94),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2236 u111 111),(R (R Z7740 u64 64) u94 94),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3158⟩,⟨⟨(R u68 Z580 68),Z5194,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,Z6902,Z1470,Z1470⟩,(R u47 Z2459 47),Z3534⟩,⟨⟨(R u1 Z825 1),(R Z5409 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1793,Z7141,Z1793,Z1793⟩,(R u53 Z2729 53),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4415,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1124 u94 94),(R Z5829 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2042,Z7463,Z2042,Z2042⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z366 68),(R Z4722 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,(R Z6553 u94 94),Z1305,Z1305⟩,⟨Z2275,Z7792,Z2275,Z2275⟩,(R Z3261 u111 111)⟩,⟨⟨Z644,(R Z5255 u124 124),Z644,Z644⟩,⟨Z1568,Z6940,Z1568,Z1568⟩,(R Z2502 u111 111),Z3613⟩,⟨⟨(R u114 Z905 114),(R Z5556 u124 124),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u4 Z1833 4),Z7198,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2753,Z3876⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4592,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1162,(R Z5851 u124 124),Z1162,Z1162⟩,⟨Z2073,(R Z7511 u64 64),Z2073,Z2073⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z421 65),(R Z5085 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1373 91),Z6734,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2350,Z3351⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5296,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1640 96),(R Z7021 u64 64),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u114 (R Z2610 u113 113) 114),Z3691⟩,⟨⟨(R u4 Z973 4),(R Z5584 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),(R Z7286 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2789 117),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4243 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),Z5704,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1945,Z7398,Z1945,Z1945⟩,(R Z2881 u64 64)⟩,⟨⟨Z228,Z4643,Z228,Z228⟩,⟨Z1212,(R Z6292 u64 64),Z1212,Z1212⟩,⟨(R u42 Z2160 42),(R Z7684 u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z5169 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6828 u64 64),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u47 Z2404 47),Z3471⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z5387 u124 124),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R Z1706 u113 113),Z7083,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u114 Z2695 114),Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4306,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,(R Z5811 u124 124),Z1090,Z1090⟩,⟨Z1975,Z7442,Z1975,Z1975⟩,Z2907⟩,⟨⟨Z334,Z4693,Z334,Z334⟩,⟨(R u121 Z1271 121),Z6461,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u111 111),(R Z7754 u94 94),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u68 Z587 68),Z5207,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1487,Z6909,Z1487,Z1487⟩,Z2467,Z3566⟩,⟨⟨(R Z859 u113 113),Z5414,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1799,Z7173,Z1799,Z1799⟩,(R u53 Z2736 53),Z3841⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4484,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,Z5833,Z1129,Z1129⟩,⟨(R Z2055 u39 39),Z7474,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z373 68),Z4730,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R (R Z6565 u64 64) u94 94),Z1316,Z1316⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7836 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u78 Z680 78),Z5278,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1581 96),(R Z6945 u64 64),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2506,Z3637⟩,⟨⟨Z924,Z5561,Z924,Z924⟩,⟨(R u4 Z1838 4),Z7234,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2761 53),Z3880⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4610 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1169,Z5871,Z1169,Z1169⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7538 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u65 Z428 65),Z5107,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1381 91),Z6749,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2356,Z3357⟩,⟨⟨(R u15 Z708 15),Z5309,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1650 96),Z7027,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2635,Z3712⟩,⟨⟨(R u4 Z982 4),Z5673,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z7297 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2817 53),Z4169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4251,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z5791,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,(R Z7410 u64 64),Z1954,Z1954⟩,Z2893⟩,⟨⟨(R Z253 u14 14),Z4647,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u96 Z1222 96),(R Z6312 u94 94),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 Z2194 47),(R Z7693 u94 94),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z557 4),Z5176,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1423 91),Z6852,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u47 (R u15 Z2411 15) 47),Z3493⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5393,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u114 Z1744 114),Z7107,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R Z2717 u124 124),Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4389,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,(R Z5815 u124 124),Z1100,Z1100⟩,⟨(R u103 Z2013 103),(R Z7448 u94 94),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2911⟩,⟨⟨(R u4 Z345 4),Z4702,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),Z6497,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2245 42),(R (R Z7765 u64 64) u94 94),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u15 Z611 15),Z5228,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1498 u94 94),(R Z6916 u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2492,Z3585⟩,⟨⟨(R Z887 u50 50),Z5523,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u103 Z1808 103),Z7188,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2741 117),Z3860⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4506,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1137,Z5837,Z1137,Z1137⟩,⟨(R u103 Z2062 103),(R Z7482 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z2938 121)⟩,⟨⟨Z384,Z5068,Z384,Z384⟩,⟨(R Z1335 u94 94),Z6584,(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2320,(R u96 Z3310 96)⟩,⟨⟨(R u78 Z687 78),Z5285,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1588 96),(R Z6970 u64 64),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u114 Z2599 114),Z3644⟩,⟨⟨(R u91 Z945 91),Z5565,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1854 68),(R (R Z7256 u64 64) u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2781 117),Z3884⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4618,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R Z6061 u94 94),Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R (R Z7596 u64 64) u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3001 57)⟩,⟨⟨Z440,Z5129,Z440,Z440⟩,⟨(R u91 Z1388 91),(R Z6778 u64 64),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u42 Z2365 42),Z3375⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5332,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z7038,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,(R Z2660 u113 113),Z3735⟩,⟨⟨(R u4 Z990 4),Z5678,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7319 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2834 117),Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4218,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1008 68),Z5685,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1925,(R (R Z7361 u64 64) u94 94),Z1925,Z1925⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z202 65),Z4624,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1189,(R Z6193 u94 94),Z1189,Z1189⟩,⟨(R u42 Z2147 42),(R (R Z7651 u64 64) u94 94),(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z478 78),Z5157,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1393 91),(R Z6792 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u78 Z2384 78),Z3413⟩,⟨⟨(R u15 Z717 15),Z5355,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1659,Z7071,Z1659,Z1659⟩,Z2671,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),Z5797,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,Z7425,Z1966,Z1966⟩,Z2900⟩,⟨⟨(R u78 Z269 78),(R Z4664 u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1235,Z6336,Z1235,Z1235⟩,⟨Z2225,(R Z7729 u64 64),Z2225,Z2225⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z566 4),(R Z5190 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,Z6886,Z1450,Z1450⟩,(R u47 Z2455 47),Z3505⟩,⟨⟨(R u96 Z804 96),(R Z5400 u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1788 u39 39),(R (R Z7136 u64 64) u94 94),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u53 Z2725 53),Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4406,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1115,Z5821,Z1115,Z1115⟩,⟨(R (R u103 Z2028 103) u111 111),Z7459,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z353 4),Z4714,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,(R Z6545 u94 94),Z1299,Z1299⟩,⟨(R u42 Z2258 42),Z7783,(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z633 78),Z5249,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1518,Z6935,Z1518,Z1518⟩,Z2498,Z3593⟩,⟨⟨(R u114 Z899 114),Z5552,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1827 4),Z7193,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2750 117),Z3873⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4589,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1155,Z5848,Z1155,Z1155⟩,⟨Z2070,Z7501,Z2070,Z2070⟩,Z2946⟩,⟨⟨(R u1 Z398 1),Z5080,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1340 u94 94),Z6719,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2347 u111 111),Z3327⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5291,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1637 96),Z7005,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u114 (R Z2607 u113 113) 114),Z3675⟩,⟨⟨(R u91 Z961 91),Z5571,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1863 68),(R Z7277 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 (R u114 Z2786 114) 117),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4234,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),Z5691,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z7388,Z1937,Z1937⟩,Z2859⟩,⟨⟨(R u65 Z212 65),(R Z4638 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1207 u32 32),Z6260,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2157 42),(R Z7672 u64 64),(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z535 91),Z5164,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6817 u64 64),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u78 Z2394 78),Z3424⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z5382,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u65 Z1694 65),Z7077,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2690 u50 50),Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4303 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1081,Z5801,Z1081,Z1081⟩,⟨Z1972,(R Z7433 u64 64),Z1972,Z1972⟩,Z2904⟩,⟨⟨(R Z304 u39 39),Z4670,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6409 u94 94),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2237 u111 111),(R Z7744 u94 94),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z581 68),Z5201,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,Z6905,Z1471,Z1471⟩,(R u47 Z2461 47),Z3540⟩,⟨⟨(R u65 Z840 65),Z5410,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z7144 u64 64),Z1794,Z1794⟩,(R u53 Z2731 53),Z3833⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4418,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1126 u94 94),Z5830,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,Z7464,Z2044,Z2044⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z367 68),(R Z4726 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1310,(R Z6556 u94 94),Z1310,Z1310⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7793 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R Z3263 u111 111)⟩,⟨⟨Z645,Z5256,Z645,Z645⟩,⟨(R u15 Z1569 15),Z6941,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R Z2503 u111 111),Z3620⟩,⟨⟨(R u114 Z908 114),Z5557,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1834 4),Z7200,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2755 53),Z3877⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4596,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1163,Z5852,Z1163,Z1163⟩,⟨Z2076,Z7513,Z2076,Z2076⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u65 Z422 65),Z5086,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1375 91),Z6736,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2351,Z3352⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5297,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1641 96),Z7022,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u114 (R Z2611 u113 113) 114),Z3696⟩,⟨⟨(R u4 Z976 4),(R Z5585 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),Z7288,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2807 53),Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1032 53),(R Z5706 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1946,Z7399,Z1946,Z1946⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z249 u14 14),Z4644,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1213 96),Z6301,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u42 Z2161 42),(R Z7687 u64 64),(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z551 4),Z5170,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1420 u32 32),(R Z6829 u94 94),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u47 (R u15 Z2405 15) 47),Z3488⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z5389,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1712,Z7086,Z1712,Z1712⟩,Z2698,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4307,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,Z5812,Z1093,Z1093⟩,⟨Z1976,(R Z7443 u64 64),Z1976,Z1976⟩,Z2908⟩,⟨⟨(R u4 Z335 4),(R Z4697 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6492 u64 64),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2241 u111 111),(R (R Z7758 u64 64) u94 94),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3183⟩,⟨⟨(R u68 Z590 68),Z5223,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1495 u94 94),Z6912,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2469,Z3581⟩,⟨⟨Z864,(R Z5415 u124 124),Z864,Z864⟩,⟨(R u103 Z1802 103),(R Z7178 u94 94),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u117 Z2737 117),Z3854⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4493,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1130,Z5834,Z1130,Z1130⟩,⟨(R u103 Z2058 103),Z7475,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z377 68),Z4732,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R (R Z6568 u64 64) u94 94),Z1317,Z1317⟩,⟨(R Z2293 u124 124),(R Z7839 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u96 Z3300 96)⟩,⟨⟨(R u78 Z682 78),Z5281,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1583 96),Z6947,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3639⟩,⟨⟨(R Z938 u27 27),Z5562,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),(R Z7237 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2762 53),Z3881⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4612 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1172,(R Z5872 u124 124),Z1172,Z1172⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7560 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z430 65),Z5108,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1384 91),Z6756,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u42 Z2359 42),Z3359⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5310 u124 124),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u96 Z1651 96),(R Z7030 u64 64),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2639,Z3713⟩,⟨⟨(R u4 Z984 4),Z5675,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),Z7298,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2819 53),Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4258,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),Z5792,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1955,Z7411,Z1955,Z1955⟩,Z2894⟩,⟨⟨(R Z254 u14 14),Z4648,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1223 96),Z6313,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u47 Z2196 47),(R (R Z7696 u64 64) u94 94),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z560 4),Z5177,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z6855 u64 64),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,(R u47 (R u15 Z2414 15) 47),Z3495⟩,⟨⟨(R u78 Z797 78),(R Z5394 u124 124),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u114 Z1750 114),(R Z7108 u94 94),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u53 Z2721 53),Z3805⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4390,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,Z5816,Z1101,Z1101⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z7452 u64 64) u94 94),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z346 4),Z4703,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R Z6533 u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2253 42),(R (R Z7768 u64 64) u94 94),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u15 Z613 15),Z5231,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1499,Z6917,Z1499,Z1499⟩,Z2493,Z3586⟩,⟨⟨(R Z888 u50 50),Z5524,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1815,Z7189,Z1815,Z1815⟩,(R u117 Z2743 117),Z3861⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4508,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R Z5844 u124 124),Z1146,Z1146⟩,⟨(R u103 Z2064 103),Z7484,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u121 Z2940 121)⟩,⟨⟨Z387,(R Z5070 u124 124),Z387,Z387⟩,⟨(R Z1336 u94 94),Z6656,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R Z2342 u111 111),(R Z3311 u124 124)⟩,⟨⟨(R u78 Z689 78),Z5287,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1590 91),(R Z6972 u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u114 Z2600 114),Z3649⟩,⟨⟨(R u91 Z952 91),Z5567,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1857 68),Z7261,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2782 117),Z3886⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4620,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R Z6100 u64 64),Z1180,Z1180⟩,⟨(R u121 Z2126 121),(R Z7629 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u42 Z450 42),Z5130,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u91 Z1389 91),(R Z6783 u94 94),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2376,Z3376⟩,⟨⟨(R u15 Z713 15),Z5333,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z7052 u64 64),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,(R Z2661 u113 113),Z3737⟩,⟨⟨(R u68 Z999 68),Z5679,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7342 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 (R u103 Z2835 103) 117),Z4187⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4222,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),Z5686,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1926,Z7366,Z1926,Z1926⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u65 Z206 65),Z4629,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1192,Z6212,Z1192,Z1192⟩,⟨(R u42 Z2149 42),Z7656,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z490 u106 106),Z5158,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1394,Z6794,Z1394,Z1394⟩,Z2388,Z3417⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5356,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u1 Z1663 1),(R Z7072 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2683,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4293,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z5798,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,Z7429,Z1968,Z1968⟩,Z2901⟩,⟨⟨(R u78 Z274 78),Z4666,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1242 57),(R Z6348 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R Z7736 u94 94),Z2230,Z2230⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z574 68),(R Z5191 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1459,(R Z6900 u64 64),Z1459,Z1459⟩,(R u47 Z2456 47),Z3506⟩,⟨⟨(R u1 Z814 1),Z5401,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z7137,Z1789,Z1789⟩,(R u53 Z2726 53),Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4413,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,Z5822,Z1118,Z1118⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7460 u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z361 68),Z4718,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,(R Z6549 u94 94),Z1300,Z1300⟩,⟨Z2267,Z7787,Z2267,Z2267⟩,(R Z3258 u111 111)⟩,⟨⟨(R u78 Z634 78),Z5250,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1553,Z6937,Z1553,Z1553⟩,Z2499,Z3594⟩,⟨⟨Z901,Z5554,Z901,Z901⟩,⟨(R u4 Z1828 4),Z7194,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2751 117),Z3874⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4590,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,Z5849,Z1158,Z1158⟩,⟨Z2071,(R Z7502 u94 94),Z2071,Z2071⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z415 65),Z5081,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1370 91),(R Z6721 u94 94),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2348,Z3331⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5293,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1638 96),(R Z7008 u64 64),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u114 (R Z2608 u113 113) 114),Z3679⟩,⟨⟨Z966,Z5580,Z966,Z966⟩,⟨(R u68 Z1864 68),Z7279,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2787 117),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4238,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),Z5692,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1939,(R Z7391 u64 64),Z1939,Z1939⟩,Z2878⟩,⟨⟨(R u65 Z213 65),Z4641,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1208 u32 32),Z6272,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2158 42),(R Z7677 u64 64),(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z541 u79 79),Z5165,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z6819 u94 94),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,(R Z2395 u106 106),Z3428⟩,⟨⟨(R u15 Z722 15),Z5383,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1700 65),Z7078,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2691,Z3793⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4304 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,Z5807,Z1087,Z1087⟩,⟨Z1973,(R Z7434 u94 94),Z1973,Z1973⟩,Z2905⟩,⟨⟨(R u103 Z317 103),Z4671,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1268 121),(R Z6453 u94 94),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u111 111),(R (R Z7747 u64 64) u94 94),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z583 68),(R Z5205 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,Z6906,Z1472,Z1472⟩,(R u47 Z2463 47),Z3547⟩,⟨⟨(R u65 Z843 65),Z5411,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1796 103),(R Z7166 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u53 Z2732 53),Z3835⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4419,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1127 u94 94),Z5831,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2046,(R Z7467 u64 64),Z2046,Z2046⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z371 68),(R Z4727 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1311,(R Z6561 u94 94),Z1311,Z1311⟩,⟨(R Z2290 u106 106),(R Z7829 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u96 Z3294 96)⟩,⟨⟨(R Z651 u79 79),Z5257,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u15 Z1573 15),Z6942,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R Z2504 u111 111),Z3632⟩,⟨⟨Z911,Z5558,Z911,Z911⟩,⟨(R u4 Z1836 4),(R Z7201 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2756 53),Z3878⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4601,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,Z5868,Z1165,Z1165⟩,⟨Z2082,(R Z7522 u94 94),Z2082,Z2082⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z424 65),Z5087,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1377 91),Z6737,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u42 Z2353 42),Z3353⟩,⟨⟨(R u15 Z706 15),Z5303,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1642 96),Z7023,(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2623,Z3707⟩,⟨⟨(R u4 Z978 4),Z5586,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),(R Z7289 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2808 53),Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4249,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),Z5707,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1949,Z7400,Z1949,Z1949⟩,(R Z2884 u64 64)⟩,⟨⟨(R Z250 u14 14),Z4645,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1217 96),Z6304,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u42 Z2162 42),(R Z7688 u94 94),(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z554 4),Z5171,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6839 u94 94),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R u47 Z2407 47),Z3489⟩,⟨⟨Z758,Z5390,Z758,Z758⟩,⟨(R Z1735 u50 50),(R Z7094 u64 64),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u114 Z2704 114),Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4310,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,Z5813,Z1098,Z1098⟩,⟨(R u103 Z2007 103),(R Z7444 u94 94),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2909⟩,⟨⟨(R u4 Z339 4),(R Z4698 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6493 u94 94),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2242,(R Z7759 u94 94),Z2242,Z2242⟩,(R Z3184 u64 64)⟩,⟨⟨(R u68 Z592 68),Z5226,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1496 u94 94),Z6913,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2472,Z3582⟩,⟨⟨Z875,(R Z5416 u124 124),Z875,Z875⟩,⟨(R u103 Z1803 103),Z7179,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 Z2739 117),Z3858⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4498,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,(R Z5835 u124 124),Z1134,Z1134⟩,⟨(R u103 Z2059 103),(R Z7478 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z378 68),Z5057,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,Z6580,Z1328,Z1328⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7845 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u78 Z683 78),(R Z5282 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z6949 u94 94),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R u57 (R u53 Z2524 53) 57),Z3641⟩,⟨⟨Z940,(R Z5563 u124 124),Z940,Z940⟩,⟨(R u68 Z1851 68),(R Z7248 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2763 53),Z3882⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4614,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1176,(R Z5914 u94 94),Z1176,Z1176⟩,⟨(R u121 Z2121 121),(R Z7577 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u65 Z431 65),(R Z5112 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1386 91),Z6758,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u42 Z2360 42),Z3372⟩,⟨⟨(R u15 Z710 15),(R Z5311 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1652 96),(R Z7033 u64 64),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2646,Z3729⟩,⟨⟨(R u4 Z987 4),Z5676,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z7303,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2821 53),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4266,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R Z5793 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,(R Z7422 u64 64),Z1959,Z1959⟩,Z2895⟩,⟨⟨(R u78 Z262 78),Z4653,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1226 96),Z6316,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2198,Z7701,Z2198,Z2198⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z561 4),Z5185,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6877 u64 64),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,(R u47 (R u15 Z2417 15) 47),Z3498⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5395,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1760 u106 106),(R Z7117 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2722 53),Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4391,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,Z5818,Z1103,Z1103⟩,⟨(R (R u103 Z2025 103) u111 111),Z7455,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z347 4),Z4705,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R Z6536 u94 94),Z1288,Z1288⟩,⟨(R u42 Z2254 42),Z7771,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u15 Z615 15),(R Z5232 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1505,Z6923,Z1505,Z1505⟩,Z2494,Z3587⟩,⟨⟨(R Z890 u50 50),Z5525,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1818,Z7190,Z1818,Z1818⟩,(R u117 Z2744 117),Z3862⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4509,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,Z5845,Z1151,Z1151⟩,⟨(R u103 Z2065 103),(R Z7485 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z389 1),Z5071,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u94 94),(R Z6672 u64 64),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R Z2344 u111 111),Z3317⟩,⟨⟨(R u78 Z691 78),Z5288,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u91 Z1592 91),(R Z6981 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u114 Z2601 114),Z3651⟩,⟨⟨(R u91 Z954 91),Z5568,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1859 68),(R Z7264 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2783 117),Z3954⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4621,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R Z6129 u94 94),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z7633 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z461 u14 14),Z5131,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1390 91),Z6785,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2377,Z3378⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z5337 u124 124),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z7064,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R Z2663 u113 113),Z3738⟩,⟨⟨(R u68 Z1002 68),Z5680,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),(R Z7352 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2836 117),Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4228,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),Z5688,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,(R Z7369 u64 64),Z1928,Z1928⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z207 65),Z4630,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1198,Z6236,Z1198,Z1198⟩,⟨(R u42 Z2151 42),(R Z7659 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z517 u27 27),Z5161,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1409,Z6797,Z1409,Z1409⟩,(R u78 Z2389 78),Z3418⟩,⟨⟨(R u15 Z719 15),(R Z5360 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1689 65),Z7073,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2684,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4298,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R Z5799 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,Z7430,Z1970,Z1970⟩,Z2902⟩,⟨⟨Z277,Z4668,Z277,Z277⟩,⟨(R u57 Z1253 57),Z6353,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2235,(R Z7737 u94 94),Z2235,Z2235⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z577 68),Z5192,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,Z6901,Z1469,Z1469⟩,(R u47 Z2458 47),Z3531⟩,⟨⟨(R u1 Z823 1),Z5402,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u39 39),Z7140,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u53 Z2728 53),Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4414,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1123 u94 94),Z5828,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z7462,Z2030,Z2030⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z365 68),Z4720,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R Z6552 u94 94),Z1302,Z1302⟩,⟨Z2273,(R Z7790 u64 64),Z2273,Z2273⟩,Z3259⟩,⟨⟨(R u78 Z635 78),Z5251,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u15 Z1567 15),Z6938,(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2500,Z3596⟩,⟨⟨(R u114 Z903 114),Z5555,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1831 4),Z7197,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 (R Z2752 u113 113) 117),Z3875⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4591,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,(R Z5850 u124 124),Z1161,Z1161⟩,⟨Z2072,Z7503,Z2072,Z2072⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u65 Z418 65),Z5083,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1372 91),(R Z6730 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u42 Z2349 42),Z3341⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5295 u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1639 96),(R Z7015 u64 64),(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R u114 (R Z2609 u113 113) 114),Z3689⟩,⟨⟨Z970,Z5583,Z970,Z970⟩,⟨Z1871,(R Z7282 u64 64),Z1871,Z1871⟩,(R u117 Z2788 117),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4242 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5701,Z1023,Z1023⟩,⟨Z1942,(R Z7394 u64 64),Z1942,Z1942⟩,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z214 65),Z4642,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1210 96),Z6276,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u42 Z2159 42),(R Z7681 u64 64),(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3072⟩,⟨⟨Z546,Z5168,Z546,Z546⟩,⟨(R Z1418 u27 27),Z6820,(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u47 Z2402 47),Z3470⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5386,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u65 Z1703 65),(R Z7081 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u114 Z2693 114),Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4305,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R Z5808 u124 124),Z1088,Z1088⟩,⟨Z1974,Z7438,Z1974,Z1974⟩,Z2906⟩,⟨⟨(R Z328 u79 79),Z4672,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1270 121),Z6457,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,(R (R Z7753 u64 64) u94 94),Z2239,Z2239⟩,(R Z3181 u64 64)⟩,⟨⟨(R u68 Z586 68),Z5206,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z6908,Z1473,Z1473⟩,Z2465,Z3550⟩,⟨⟨(R u65 Z849 65),(R Z5412 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1797 103),(R Z7169 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u53 Z2735 53),Z3837⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4480,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1128 u94 94),(R Z5832 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2052 u39 39),(R Z7473 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z372 68),(R Z4728 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,(R Z6564 u94 94),Z1313,Z1313⟩,⟨(R (R Z2291 u106 106) u124 124),Z7833,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3298⟩,⟨⟨(R u78 Z679 78),Z5277,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6944,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R Z2505 u111 111),Z3635⟩,⟨⟨Z917,Z5559,Z917,Z917⟩,⟨(R u4 Z1837 4),(R Z7214 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2757 53),Z3879⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4609 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1167,(R Z5870 u124 124),Z1167,Z1167⟩,⟨Z2083,(R (R Z7530 u64 64) u94 94),Z2083,Z2083⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u65 Z427 65),Z5106,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1379 91),(R Z6738 u94 94),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u42 Z2354 42),Z3355⟩,⟨⟨(R u15 Z707 15),Z5306,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1649 96),(R Z7026 u64 64),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2634,Z3710⟩,⟨⟨(R u4 Z980 4),Z5672,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7292 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u53 Z2810 53),Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4250,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),Z5789,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1950,(R Z7401 u94 94),Z1950,Z1950⟩,Z2891⟩,⟨⟨Z251,Z4646,Z251,Z251⟩,⟨(R u96 Z1219 96),(R Z6309 u94 94),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2189,(R Z7692 u94 94),Z2189,Z2189⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z555 4),(R Z5175 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1422 91),(R (R Z6847 u64 64) u94 94),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u47 (R u15 Z2408 15) 47),Z3491⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5392,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u114 Z1741 114),(R Z7106 u64 64),(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u114 Z2705 114),Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4374,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,(R Z5814 u124 124),Z1099,Z1099⟩,⟨(R u103 Z2010 103),(R Z7447 u94 94),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2910⟩,⟨⟨(R u4 Z341 4),Z4701,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6496 u94 94),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u42 Z2243 42),(R (R Z7762 u64 64) u94 94),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3198⟩,⟨⟨Z599,Z5227,Z599,Z599⟩,⟨(R Z1497 u94 94),Z6915,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2491,Z3583⟩,⟨⟨Z885,Z5417,Z885,Z885⟩,⟨Z1805,(R Z7187 u64 64),Z1805,Z1805⟩,(R u117 Z2740 117),Z3859⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4502 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,(R Z5836 u124 124),Z1135,Z1135⟩,⟨(R u103 Z2061 103),Z7479,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z379 68),Z5059,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,Z6581,Z1330,Z1330⟩,⟨(R u47 Z2306 47),(R Z7851 u64 64),(R u47 Z2306 47),(R u47 Z2306 47)⟩,(R u96 Z3306 96)⟩,⟨⟨(R u78 Z685 78),Z5284,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6958 u64 64),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,(R u57 (R u53 Z2525 53) 57),Z3642⟩,⟨⟨(R Z941 u27 27),Z5564,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1853 68),(R Z7253 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 (R u114 Z2780 114) 117),Z3883⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4616,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1177,(R Z5989 u94 94),Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R Z7587 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3000 57)⟩,⟨⟨Z436,Z5114,Z436,Z436⟩,⟨(R u91 Z1387 91),Z6760,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2362,Z3373⟩,⟨⟨(R u15 Z711 15),Z5312,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z7036 u64 64),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,Z2649,Z3733⟩,⟨⟨(R u4 Z989 4),(R Z5677 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7306 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 Z2833 117),Z4185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4278,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),Z5794,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z7423,Z1963,Z1963⟩,Z2897⟩,⟨⟨(R u78 Z263 78),Z4658,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1228 96),Z6328,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2219,(R Z7704 u64 64),Z2219,Z2219⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z563 4),Z5186,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1431 96),(R Z6880 u64 64),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u47 (R u15 Z2420 15) 47),Z3500⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5396,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1765,Z7119,Z1765,Z1765⟩,(R u53 Z2723 53),Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4393,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,Z5819,Z1105,Z1105⟩,⟨(R u103 Z2026 103),Z7456,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z351 4),Z4706,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1291,(R Z6537 u94 94),Z1291,Z1291⟩,⟨(R u42 Z2255 42),Z7772,(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u78 Z631 78),Z5233,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1507,(R Z6931 u64 64),Z1507,Z1507⟩,Z2496,Z3589⟩,⟨⟨Z895,Z5531,Z895,Z895⟩,⟨(R u4 Z1822 4),Z7191,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2745 117),Z3866⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4510,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,Z5846,Z1153,Z1153⟩,⟨(R u103 Z2066 103),(R Z7488 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z392 1),Z5072,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,(R Z6700 u64 64),Z1338,Z1338⟩,(R Z2345 u111 111),Z3319⟩,⟨⟨(R u78 Z693 78),(R Z5289 u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1594,(R Z6991 u64 64),Z1594,Z1594⟩,(R u114 Z2602 114),Z3671⟩,⟨⟨Z956,(R Z5569 u124 124),Z956,Z956⟩,⟨(R u68 Z1860 68),Z7266,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 (R u114 Z2784 114) 117),Z4122⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4622,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1183,Z6133,Z1183,Z1183⟩,⟨(R Z2131 u106 106),(R Z7642 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z467 78),Z5136,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1391 91),Z6787,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u78 Z2378 78),Z3380⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z5339,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u96 Z1657 96),Z7068,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2665 u113 113),Z3741⟩,⟨⟨(R u68 Z1004 68),Z5683,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),(R Z7353 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2843 117),Z4198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23762 ok23762)
