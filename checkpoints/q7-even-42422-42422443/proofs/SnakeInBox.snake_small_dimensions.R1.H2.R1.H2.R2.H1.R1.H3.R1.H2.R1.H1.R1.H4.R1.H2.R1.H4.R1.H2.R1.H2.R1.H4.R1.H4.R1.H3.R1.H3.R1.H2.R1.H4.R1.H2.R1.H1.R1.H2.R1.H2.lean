import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s36765 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 140203773386943) (lf 7969876246530466807864) (lf 90117)) (node (lf 88859811120685952419553286) (lf 139646903238710) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736550504384708614) (lf 9150611980239078457396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 12986944728738600517712) (lf 8191147079233580695564) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5033287691) (lf 3473717) (lf 5033287691) (lf 5033287691)) (node (lf 130303739076749) (lf 1117015860944044039) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 8265123232001670463546) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642341) (lf 8560289127390813863950) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3556974613) (lf 3514795) (lf 3556974613) (lf 3556974613)) (node (lf 1482805) (lf 8412634126500250615852) (lf 1482805) (lf 1482805)) (node (lf 5973368853) (lf 8412724223781565628506) (lf 5973368853) (lf 5973368853)) (node (lf 1941677) (lf 101165136543766) (lf 1941677) (lf 1941677))) (node (node (lf 4228128795) (lf 1144008872412823596) (lf 4228128795) (lf 4228128795)) (node (lf 94905178115550791936065562) (lf 8265105211006091182126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52233044189259) (lf 1022425978204897318) (lf 52233044189259) (lf 52233044189259)) (node (lf 958517) (lf 96768029491236) (lf 958517) (lf 958517)))) (node (node (node (lf 1597579) (lf 3211529) (lf 13153894460) (lf 1597579)) (node (lf 7046766629) (lf 1144016568860000314) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 981896874993221686) (lf 5436416069) (lf 5436416069)) (node (lf 1013430876934635680) (lf 114358605185036) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 112711552835723) (lf 3522875) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510375) (lf 1117019160485757030) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730767) (lf 9150620990736868098106) (lf 16040730767) (lf 16040730767)) (node (lf 136905372803301) (lf 7969732111551181389844) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214797335) (lf 3506539) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 8412724198492798189612) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 8855464099248444571744) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089199) (lf 122055857782806) (lf 2089199) (lf 2089199))) (node (node (lf 6375858199) (lf 1026916381478387758) (lf 6375858199) (lf 6375858199)) (node (lf 4228341807) (lf 8855473078959908634670) (lf 4228341807) (lf 4228341807)) (node (lf 999919527894007962) (lf 118753900298300) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 7986798647) (lf 7231979450987862016036) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 319495) (lf 3326229) (lf 127556100358206) (lf 319495)) (node (lf 3959791659) (lf 1008923973335646294) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1080983764853276726) (lf 1663051) (lf 1663051)) (node (lf 134705812644005) (lf 82472901722126) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5435957261) (lf 3490125) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 8264925065921484406828) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 9150566957436944203852) (lf 62128917192777) (lf 62128917192777)) (node (lf 909355) (lf 7969849205141493235732) (lf 909355) (lf 909355))) (node (node (lf 12416458905) (lf 3408249) (lf 12416458905) (lf 12416458905)) (node (lf 31339772698647) (lf 7527082325669036064814) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 9372063008604333998182) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587536) (lf 120956614574106) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476967587) (lf 1026919680013271092) (lf 11476967587) (lf 11476967587)) (node (lf 104465954111648) (lf 7896044232040197341236) (lf 104465954111648) (lf 104465954111648)) (node (lf 1826911) (lf 1022439175700070488) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466033208) (lf 972868784883204134) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1646727) (lf 3309861) (lf 120960775323736) (lf 1646727)) (node (lf 33538124898341) (lf 1080983764853276677) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132727140421) (lf 1144046255204073526) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407277777063) (lf 7305658328797149446158) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1543675923) (lf 3211609) (lf 1543675923) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 1008900880973873196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855446076609772716176) (lf 9372062994310682837068) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1071986468854513834) (lf 6125039690877872898070) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10805797005) (lf 139647037456389) (lf 10805797005) (lf 10805797005)) (node (lf 11511025036863824265240) (lf 7527109347266800336942) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288921) (lf 1044959918052671508) (lf 6510288921) (lf 6510288921)) (node (lf 2007267) (lf 10737909792) (lf 2007267) (lf 2007267))) (node (node (lf 8412490009117514285188) (lf 117656670355510) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6778560579) (lf 8412679166894570913844) (lf 6778560579) (lf 6778560579)) (node (lf 17114603743) (lf 7231790286609372577804) (lf 17114603743) (lf 17114603743)) (node (lf 1040507) (lf 11811651632) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 286731) (lf 140203706269886) (lf 8117540271112959230008) (lf 286731)) (node (lf 783718705347707014) (lf 918836587625283642) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15503794375) (lf 9150666023434607001652) (lf 15503794375) (lf 15503794375)) (node (lf 123710025212121) (lf 101164465455116) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 13624254603) (lf 3424567) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 1144037459715145824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 9150566947541339553850) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66527500738601) (lf 8191029990041315360788) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 810731505810817156) (lf 3457381) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661834773) (lf 9371864818334892130348) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241853461) (lf 9371954915616207143002) (lf 6241853461) (lf 6241853461)) (node (lf 8523751535) (lf 7969849206241004863510) (lf 8523751535) (lf 8523751535))) (node (node (lf 6375612439) (lf 95661135872007) (lf 6375612439) (lf 6375612439)) (node (lf 104466155454618) (lf 8855419035764380090414) (lf 104466155454618) (lf 104466155454618)) (node (lf 104576584825608357357961242) (lf 1044959919260631078) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007269) (lf 7674674287159932289060) (lf 2007269) (lf 2007269)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 14764703804) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1008918475777507404) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1080976068271767606) (lf 7047094345) (lf 7047094345)) (node (lf 811043) (lf 127552744914956) (lf 811043) (lf 811043))) (node (node (lf 3154255887) (lf 3350935) (lf 3154255887) (lf 3154255887)) (node (lf 97318524477583) (lf 1117024657909678192) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845455) (lf 9372062984415078187066) (lf 16040845455) (lf 16040845455)) (node (lf 9150666052579048063144) (lf 96766955749396) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3825410069) (lf 3441009) (lf 3825410069) (lf 3825410069)) (node (lf 828761849185206420) (lf 8486529189186280128556) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215151126) (lf 9150621011627589025888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856913489) (lf 8191075029336124031002) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1318945) (lf 1116988374025961518) (lf 1318945) (lf 1318945)) (node (lf 69823216672815) (lf 9372062977818008420398) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241869901) (lf 891817186468347966) (lf 6241869901) (lf 6241869901)) (node (lf 16712130791) (lf 7674728330355460833316) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1368199) (lf 3277079) (lf 120959433146436) (lf 1368199)) (node (lf 11745468587) (lf 1080981567373705302) (lf 11745468587) (lf 11745468587)) (node (lf 6107521091) (lf 1035951066443415606) (lf 6107521091) (lf 6107521091)) (node (lf 9003074085041039229124) (lf 7969687072256372719630) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9731956877) (lf 3342673) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 6862999537914772619308) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716473473078722576) (lf 8855446073854818779212) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 614443) (lf 118757188632596) (lf 614443) (lf 614443))) (node (node (lf 3959644179) (lf 3506553) (lf 3959644179) (lf 3959644179)) (node (lf 93694038668630720082395158) (lf 8855247898978539700270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 1022408384273760268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085497268139327664) (lf 6789140497428692369440) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8338730055520019054755) (lf 1080962874132037639) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12349472928) (lf 8486340042399976734772) (lf 12349472928) (lf 12349472928)) (node (lf 69825498701911) (lf 1022439175968505948) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905775456473) (lf 107763280150566) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1646725) (lf 3375405) (lf 127558247841886) (lf 1646725)) (node (lf 26941055082509) (lf 1117012562409111557) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 8265060181606887161914) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266394310) (lf 101164599672846) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10134659219) (lf 3342681) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 1144008871808253996) (lf 3557187619) (lf 3557187619)) (node (lf 680003) (lf 9150566962934502342742) (lf 680003) (lf 680003)) (node (lf 7584194605) (lf 7969714098252183502870) (lf 7584194605) (lf 7584194605))) (node (node (lf 14832328845) (lf 837764097616855084) (lf 14832328845) (lf 14832328845)) (node (lf 12416622761) (lf 8412553062806469427246) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509721) (lf 10067140630) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023635) (lf 114359947362336) (lf 2023635) (lf 2023635))) (node (node (lf 1368103) (lf 123151745204231) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 8265123228703135580212) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587351) (lf 82472767504396) (lf 17114587351) (lf 17114587351)) (node (lf 16376496348) (lf 114361021104176) (lf 16376496348) (lf 16376496348))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 127555697705016) (lf 1204357)) (node (lf 1035923583015338118) (lf 1008908577555300359) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 963872580610506806) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025113761) (lf 999876089398919180) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11476885643) (lf 3227961) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 1117018060839911524) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 8855446063959214129210) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108807751488355205353373736) (lf 6051252713483388846100) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5838921751) (lf 3408231) (lf 5838921751) (lf 5838921751)) (node (lf 31339638464533) (lf 9150548925446248644652) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262711205956) (lf 9371972930014716657754) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8523735087) (lf 108861718052886) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127759) (lf 837765192095219719) (lf 1812127759) (lf 1812127759)) (node (lf 33539064504365) (lf 8486511175887282241582) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350227) (lf 1022431476971077688) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523817079) (lf 855774093315112996) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 565253) (lf 3293453) (lf 107764890763326) (lf 565253)) (node (lf 11879653541) (lf 1080976069815566412) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 1008923970718318646) (lf 14564270279) (lf 14564270279)) (node (lf 1859747) (lf 5682272792713718054926) (lf 1859747) (lf 1859747))) (node (node (lf 11745222795) (lf 3342661) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221903) (lf 1144046255808168048) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159822) (lf 8486466156383682871372) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9150666052578913616040) (lf 7969822183543728963604) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5973155865) (lf 3391859) (lf 5973155865) (lf 5973155865)) (node (lf 1098977826827436180) (lf 8855473077860397006892) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748167) (lf 9372063005305799114848) (lf 119311441748167) (lf 119311441748167)) (node (lf 111225344864161882050265136) (lf 91269800181786) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 15100813465) (lf 837768495663366196) (lf 15100813465) (lf 15100813465)) (node (lf 17114325179) (lf 981883680853508148) (lf 17114325179) (lf 17114325179)) (node (lf 15101305051) (lf 1022435875957178438) (lf 15101305051) (lf 15101305051)) (node (lf 16577781975) (lf 108862657576996) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598033) (lf 3211553) (lf 118760544075846) (lf 598033)) (node (lf 12550791339) (lf 1144031962157006934) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 1035953265466703926) (lf 14698520779) (lf 14698520779)) (node (lf 9003074083391570215076) (lf 6789122473134578204686) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10805715085) (lf 3473749) (lf 10805715085) (lf 10805715085)) (node (lf 11879702697) (lf 8264952087519248678956) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 8855464088253328293964) (lf 14027432081) (lf 14027432081)) (node (lf 1941707) (lf 127553281785876) (lf 1941707) (lf 1941707))) (node (node (lf 50031738707979) (lf 3359103) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730988573316399126) (lf 918829986595913774) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 1044959917515800588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974947) (lf 8191102054232423186464) (lf 974947) (lf 974947))) (node (node (lf 88255274414891845003001860) (lf 1144013269854748677) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97322144410151951708749891) (lf 7896125296833490157620) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6376087639) (lf 15235530846) (lf 6376087639) (lf 6376087639)) (node (lf 136905641107641) (lf 127554489745446) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1384601) (lf 3359023) (lf 1384601) (lf 1384601)) (node (lf 90673421184014633310388236) (lf 1144034161046044762) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114897932) (lf 9150503897146556252218) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870067985174806694) (lf 104463134605326) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3473755) (lf 10403111059) (lf 10403111059)) (node (lf 3691405331) (lf 8412553061706957799468) (lf 3691405331) (lf 3691405331)) (node (lf 14698602707) (lf 9150593984532266614870) (lf 14698602707) (lf 14698602707)) (node (lf 16175177957) (lf 7231862349700968775702) (lf 16175177957) (lf 16175177957))) (node (node (lf 14832279693) (lf 1026915279751708677) (lf 14832279693) (lf 14832279693)) (node (lf 1116994424494424216) (lf 9371783754641110941742) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 87967574491168) (lf 136904298930329) (lf 136904298930329)) (node (lf 1728691) (lf 8560289137286418513952) (lf 1728691) (lf 1728691))) (node (node (lf 56628540153895) (lf 126452897726518) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026932878448541828) (lf 9150566944242804670516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332690051105) (lf 87970325725196) (lf 53332690051105) (lf 53332690051105)) (node (lf 16376496348) (lf 127555160834096) (lf 16376496348) (lf 16376496348))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1044939574134423612) (lf 1335431)) (node (lf 3825541159) (lf 1080966174076698682) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1080966172666970166) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976714764496) (lf 104463000387596) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9887652990688889487364) (lf 3391803) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957880799342247591950) (lf 1144039658738401380) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040730823) (lf 8855464078357723643962) (lf 16040730823) (lf 16040730823)) (node (lf 136905372803303) (lf 738671706776043540) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117657945956486) (lf 3309929) (lf 117657945956486) (lf 117657945956486)) (node (lf 93091568007182266614972436) (lf 8486484153190006341676) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308438262308438036) (lf 9150666044325327929434) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 16175194287) (lf 8191327228716233981974) (lf 16175194287) (lf 16175194287))) (node (node (lf 6375563279) (lf 963865986829303854) (lf 6375563279) (lf 6375563279)) (node (lf 1564735) (lf 8486529190285791756334) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 12348842040) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 8523800679) (lf 990882084149493796) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1613957) (lf 3195157) (lf 8560262132181328658494) (lf 1613957)) (node (lf 15637815465) (lf 1144026464464650316) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 1117010363385823286) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280612) (lf 7674521152677973508110) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214731791) (lf 3342663) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 6641611587432091074604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 8265123241897275113548) (lf 62127843418185) (lf 62127843418185)) (node (lf 892971) (lf 855765297222090772) (lf 892971) (lf 892971))) (node (node (lf 14563877015) (lf 3539315) (lf 14563877015) (lf 14563877015)) (node (lf 31339772796951) (lf 9372026947921477763116) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881943) (lf 9372026978707803340900) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 7969849208440028119066) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2617548835) (lf 981883683739484212) (lf 2617548835) (lf 2617548835)) (node (lf 12819308721) (lf 1080962874132054068) (lf 12819308721) (lf 12819308721)) (node (lf 15101305037) (lf 1022438075651555408) (lf 15101305037) (lf 15101305037)) (node (lf 66528305946681) (lf 122056797306916) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 79791760605869320014184452) (lf 3391779) (lf 118761215164496) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 1008926172358901850) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663115) (lf 1080990361923141686) (lf 1663115) (lf 1663115)) (node (lf 108203214782563847118798918) (lf 8191075022739054264334) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14027071633) (lf 3424599) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833321) (lf 9371756731943835041836) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101206673) (lf 9150621000632472748108) (lf 15101206673) (lf 15101206673)) (node (lf 1958059) (lf 7969687076654419230742) (lf 1958059) (lf 1958059))) (node (node (lf 14698111115) (lf 3473791) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136309) (lf 1026916379263418414) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901719) (lf 15234875406) (lf 8120901719) (lf 8120901719)) (node (lf 811059) (lf 7969822190140798730272) (lf 811059) (lf 811059))) (node (node (lf 125905692565667) (lf 102263507337270) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 8855355988668131672116) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 8190993956846249820172) (lf 15101321435) (lf 15101321435)) (node (lf 1121531563521802424) (lf 882802288551755824) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1006739467) (lf 3244337) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 1035951068658057312) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 8412679170193105797178) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731273498697) (lf 114358739402766) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161240211) (lf 3375457) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 9371783753541599313964) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 9150621006130030886998) (lf 14698569875) (lf 14698569875)) (node (lf 1941733) (lf 91269531746326) (lf 1941733) (lf 1941733))) (node (node (lf 120956615032972) (lf 1080958477495304236) (lf 120956615032972) (lf 120956615032972)) (node (lf 32439015923739) (lf 8486421103894734667822) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117012018962432152) (lf 1022431475628900388) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 991349) (lf 6789194542823244169252) (lf 991349) (lf 991349))) (node (node (lf 56628540203047) (lf 131950455947318) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687883331) (lf 9150593965840568942644) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332555800657) (lf 90169349013516) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902398014) (lf 972878680487854136) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 548869) (lf 140204243271902) (lf 8117450199120411656248) (lf 548869)) (node (lf 96218610196643) (lf 139646432886791) (lf 96218610196643) (lf 96218610196643)) (node (lf 13490512067) (lf 9371972909123995729972) (lf 13490512067) (lf 13490512067)) (node (lf 12986944728738600517664) (lf 8560081960708442816524) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 9597722763) (lf 3522869) (lf 9597722763) (lf 9597722763)) (node (lf 792728653582860428) (lf 1117015861950873696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886822541) (lf 8412697184591615311930) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454227529) (lf 122055320911886) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182836929063844724740) (lf 3375461) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286643) (lf 8486421102795223040044) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241804357) (lf 8486511200076538052698) (lf 6241804357) (lf 6241804357)) (node (lf 15906480301) (lf 972859988790181910) (lf 15906480301) (lf 15906480301))) (node (node (lf 6375612443) (lf 810743599364210734) (lf 6375612443) (lf 6375612443)) (node (lf 94905178124557991190806554) (lf 9150548926545760272430) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398278219) (lf 1022431475763118118) (lf 51133398278219) (lf 51133398278219)) (node (lf 2040053) (lf 828752495416639524) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1335443) (lf 3227913) (lf 13288128572) (lf 1335443)) (node (lf 3825606697) (lf 963882479503720524) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1008918473160097846) (lf 5973286981) (lf 5973286981)) (node (lf 827491) (lf 118756651761676) (lf 827491) (lf 827491))) (node (node (lf 13758734477) (lf 3244349) (lf 13758734477) (lf 13758734477)) (node (lf 105015240155307) (lf 1144040758115811430) (lf 105015240155307) (lf 105015240155307)) (node (lf 14966939847) (lf 9371981919621785370682) (lf 14966939847) (lf 14966939847)) (node (lf 136904835899593) (lf 8560027921910960783380) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3825410071) (lf 3285391) (lf 3825410071) (lf 3825410071)) (node (lf 101716973625493) (lf 8855446056262632734764) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 9150612004428334268512) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718383) (lf 127553416003606) (lf 17114718383) (lf 17114718383))) (node (node (lf 10551960982613844508694) (lf 1035923580867362862) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 69823216705583) (lf 9150620984139798331438) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810525) (lf 120952923586620) (lf 1810525) (lf 1810525)) (node (lf 7986667575) (lf 8117423166527531106340) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 581639) (lf 3162391) (lf 108864805060676) (lf 581639)) (node (lf 3959808043) (lf 1026938369496236039) (lf 3959808043) (lf 3959808043)) (node (lf 5167996995) (lf 1117012562409111606) (lf 5167996995) (lf 5167996995)) (node (lf 128108474179749) (lf 5903651735997144842254) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288604689) (lf 3211601) (lf 3288604689) (lf 3288604689)) (node (lf 26941189365801) (lf 8412499018511429255212) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192721) (lf 9371927886321861476428) (lf 62128917192721) (lf 62128917192721)) (node (lf 811083) (lf 104463537258516) (lf 811083) (lf 811083))) (node (node (lf 14563942553) (lf 3424633) (lf 14563942553) (lf 14563942553)) (node (lf 34638307680295) (lf 8043591159733843034158) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976533143) (lf 9372063014101892137072) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587504) (lf 8560289133987883630618) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013838499) (lf 1026919677798285319) (lf 12013838499) (lf 12013838499)) (node (lf 12752191664) (lf 8043618184630142189620) (lf 12752191664) (lf 12752191664)) (node (lf 53332690034775) (lf 1044959922616074328) (lf 53332690034775) (lf 53332690034775)) (node (lf 113643491687329514818043960) (lf 11140562982) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1187973) (lf 3227943) (lf 122060286967896) (lf 1187973)) (node (lf 24741897609229) (lf 1080983766262743130) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1144050653250650166) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608413863) (lf 91268994875406) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 3227993) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 1026915279751790636) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8265123247394833252438) (lf 1728595) (lf 1728595)) (node (lf 1941613) (lf 6789122477532624715798) (lf 1941613) (lf 1941613))) (node (node (lf 14832378011) (lf 783720902088310828) (lf 14832378011) (lf 14832378011)) (node (lf 94300641405253634983526424) (lf 7896044228741662457902) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048137830297584074776) (lf 15234924564) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007251) (lf 104464342564896) (lf 2007251) (lf 2007251))) (node (node (lf 8412526037914533249156) (lf 119855693643830) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6778593349) (lf 8855401024664405458996) (lf 6778593349) (lf 6778593349)) (node (lf 14967070935) (lf 8191020978444014092300) (lf 14967070935) (lf 14967070935)) (node (lf 1007707) (lf 104465416306736) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 548875) (lf 1148553160883421374) (lf 118759604551736) (lf 548875)) (node (lf 8486285992611741450374) (lf 963872583764852794) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 9372026952319524274228) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025212065) (lf 855760899175579660) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10403045515) (lf 3473719) (lf 10403045515) (lf 10403045515)) (node (lf 1062946280693858444) (lf 1035953267681312868) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707800064226900869260) (lf 9371927876426256826426) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642281) (lf 82473304375316) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1237015) (lf 3506533) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 8043744281021662281772) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973254165) (lf 8486529214475047567450) (lf 5973254165) (lf 5973254165)) (node (lf 7584210991) (lf 104463671476246) (lf 7584210991) (lf 7584210991))) (node (node (lf 4228128783) (lf 95666571755566) (lf 4228128783) (lf 4228128783)) (node (lf 104466155389082) (lf 9150566940944269787182) (lf 104466155389082) (lf 104466155389082)) (node (lf 104576584825608357357895706) (lf 990888681689284656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007221) (lf 7969822192339821985828) (lf 2007221) (lf 2007221)))) (node (node (node (lf 106501) (lf 3195149) (lf 14898937916) (lf 106501)) (node (lf 11879653543) (lf 1026932874152804428) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1117004865827602486) (lf 7047159881) (lf 7047159881)) (node (lf 1876195) (lf 7969660050658608447502) (lf 1876195) (lf 1876195))) (node (node (lf 3154239499) (lf 3547567) (lf 3154239499) (lf 3154239499)) (node (lf 131403519221927) (lf 1117024657037197319) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159878) (lf 8043744298613848326220) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8855486620552901755048) (lf 7010591491709087449108) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5972893717) (lf 3457393) (lf 5972893717) (lf 5972893717)) (node (lf 1098979476296319140) (lf 8855464070661142249516) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511432038939215052822) (lf 9371981940512506298464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129454063665) (lf 8560009910810986151962) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6509830161) (lf 1116988374160179246) (lf 6509830161) (lf 6509830161)) (node (lf 8523341879) (lf 837768490630168628) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 972881979761164350) (lf 6510321741) (lf 6510321741)) (node (lf 16712130775) (lf 8117450188125295378468) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1630343) (lf 3293463) (lf 122058944790596) (lf 1630343)) (node (lf 11611234467) (lf 1117010364258517078) (lf 11611234467) (lf 11611234467)) (node (lf 6107521035) (lf 1080987063388209206) (lf 6107521035) (lf 6107521035)) (node (lf 9003074085041039229092) (lf 8191048001141289992206) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10805715087) (lf 3375445) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 7527082324569524437036) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14027432137) (lf 9150593979034708475980) (lf 14027432137) (lf 14027432137)) (node (lf 109412288176133264657432618) (lf 120956211920916) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3959644171) (lf 3187075) (lf 3959644171) (lf 3959644171)) (node (lf 93696104730989123407855654) (lf 9150395804158429397038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 1022418279878557708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974965) (lf 738678303845810208) (lf 974965) (lf 974965))) (node (node (lf 1351717) (lf 1116991672560844852) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 8855274923874838855732) (lf 1597507) (lf 1597507)) (node (lf 6510338135) (lf 14764761180) (lf 6510338135) (lf 6510338135)) (node (lf 136905775325369) (lf 8117504232420335550502) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1253521) (lf 3440941) (lf 1253521) (lf 1253521)) (node (lf 33538393350157) (lf 1117012563281772634) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344237589254090412032012) (lf 8412634134196832010298) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266394278) (lf 999877188910546958) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403094675) (lf 3359067) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 7527109346167288709164) (lf 3557187603) (lf 3557187603)) (node (lf 679955) (lf 9371927891819419615318) (lf 679955) (lf 679955)) (node (lf 7315693645) (lf 8191075027137100775446) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805747853) (lf 918828890909671468) (lf 10805747853) (lf 10805747853)) (node (lf 16711622837) (lf 8486340039101441851438) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043081) (lf 1022431474957811738) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023603) (lf 8191327234213792120864) (lf 2023603) (lf 2023603))) (node (node (lf 30239321546787) (lf 123154362794038) (lf 30239321546787) (lf 30239321546787)) (node (lf 918844288368394372) (lf 8412697181293080428596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1144037465621479638) (lf 84671790792716) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1999084) (lf 118759067680816) (lf 1999084) (lf 1999084))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 882809985133166652) (lf 1335429)) (node (lf 1384489) (lf 1026922978548154426) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 981886979388424246) (lf 15503909063) (lf 15503909063)) (node (lf 123709890961617) (lf 1044912086343712780) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624369291) (lf 3277113) (lf 13624369291) (lf 13624369291)) (node (lf 25841409253391) (lf 1117018059967332359) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966989003) (lf 9150593969139103825978) (lf 14966989003) (lf 14966989003)) (node (lf 132506789404901) (lf 6789122476433113088020) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 84023517546404981246148614) (lf 3424615) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 9371909854331165917228) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544200349672228290580) (lf 8855473103149164445786) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16175194343) (lf 8117504223624242528278) (lf 16175194343) (lf 16175194343))) (node (node (lf 4228079639) (lf 837765197262700590) (lf 4228079639) (lf 4228079639)) (node (lf 1423171021246464044) (lf 8855446057362144362542) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122610379350171) (lf 1022435875017654328) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147495) (lf 882795691481989156) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1155205) (lf 3326221) (lf 108864402407486) (lf 1155205)) (node (lf 12416524453) (lf 1117004866700378188) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 1026938369496236086) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 5903633721598635327502) (lf 1876069) (lf 1876069))) (node (node (lf 783705509597364358) (lf 3162439) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 96218744414351) (lf 1144050653250650117) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065127054) (lf 8855401037858544992332) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 909421) (lf 8117396136133673811988) (lf 909421) (lf 909421))) (node (node (lf 10268893333) (lf 3424627) (lf 10268893333) (lf 10268893333)) (node (lf 1098979476296204436) (lf 9150620983040286703660) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311441748119) (lf 8855473108646722584676) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510795824) (lf 96767358402586) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1319057) (lf 918833288956182580) (lf 1319057) (lf 1319057)) (node (lf 17114325167) (lf 1008905279020384308) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1044959921408114758) (lf 14832853197) (lf 14832853197)) (node (lf 1144050661371723990) (lf 114360215797796) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 335897) (lf 3244321) (lf 122059079008326) (lf 335897)) (node (lf 11745452171) (lf 1008926169741606917) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1080989262411497526) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 720654009731645454) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 3490133) (lf 11879456909) (lf 11879456909)) (node (lf 11879702673) (lf 8412526040109193527340) (lf 11879702673) (lf 11879702673)) (node (lf 15101206729) (lf 9150611993433217990732) (lf 15101206729) (lf 15101206729)) (node (lf 1941675) (lf 5903651740395191353366) (lf 1941675) (lf 1941675))) (node (node (lf 12550627475) (lf 3383707) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 963865983540707374) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 15234859020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974931) (lf 91270202834976) (lf 974931) (lf 974931))) (node (node (lf 88255274414894044026257412) (lf 1144013270325116980) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13356277955) (lf 8043699249423435006004) (lf 13356277955) (lf 13356277955)) (node (lf 8523604059) (lf 15571116136) (lf 8523604059) (lf 8523604059)) (node (lf 136904835801273) (lf 828759092486406192) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1646745) (lf 3408175) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 1144034161180262490) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793849541) (lf 9371864826031473524794) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908841) (lf 107761669537806) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3490139) (lf 12013723795) (lf 12013723795)) (node (lf 3959840787) (lf 8486340038001930223660) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 9371954913417183887446) (lf 14430134467) (lf 14430134467)) (node (lf 1974509) (lf 90170020102166) (lf 1974509) (lf 1974509))) (node (node (lf 87971266199692) (lf 1026915281966759980) (lf 87971266199692) (lf 87971266199692)) (node (lf 1531963) (lf 8043699246124900122670) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 15235022880) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1108019663920054450) (lf 122056528871456) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 30239724199971) (lf 131948911968261) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878649892996) (lf 9371927873127721943092) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332690018385) (lf 6789140486433576091660) (lf 53332690018385) (lf 53332690018385)) (node (lf 2089087) (lf 855785088431390776) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 12751192124) (lf 1597575)) (node (lf 7046766631) (lf 1080966174210916410) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1116994970222805046) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976714764448) (lf 7674728317161321299980) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 9887797105876965343236) (lf 3440955) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 1080990363332509798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027382927) (lf 9150611983537613340730) (lf 14027382927) (lf 14027382927)) (node (lf 132506789404873) (lf 7010501419716539875348) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117657878806662) (lf 3359083) (lf 117657878806662) (lf 117657878806662)) (node (lf 93091568025196665124454420) (lf 8855419034664868462636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262711091220) (lf 9372026973210245202010) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 17114718439) (lf 118757322850326) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375858203) (lf 981880385338818606) (lf 6375858203) (lf 6375858203)) (node (lf 34638576148527) (lf 8855464071760653877294) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253867162) (lf 15235219512) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 8523800663) (lf 999889283538452516) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1105927) (lf 3227925) (lf 118760007204926) (lf 1105927)) (node (lf 15637881001) (lf 1144026463994478599) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 1144031961552699446) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076771388835266596) (lf 7969669057857863204878) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5435957263) (lf 3375437) (lf 5435957263) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 783720896786710572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 8412697194487219961932) (lf 62128917192781) (lf 62128917192781)) (node (lf 909411) (lf 936830091722719252) (lf 909411) (lf 909411))) (node (node (lf 10805780629) (lf 3252619) (lf 10805780629) (lf 10805780629)) (node (lf 34638441930791) (lf 9372062976718496792620) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 9372063007504822370404) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 104463939911706) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2885984291) (lf 981883683873701940) (lf 2885984291) (lf 2885984291)) (node (lf 12819308705) (lf 1116991671687888948) (lf 12819308705) (lf 12819308705)) (node (lf 15101305037) (lf 1044959922079203408) (lf 15101305037) (lf 15101305037)) (node (lf 66527500640313) (lf 127554355527716) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1187975) (lf 3195173) (lf 120960238452816) (lf 1187975)) (node (lf 1417261) (lf 1026940570734198874) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 1117019159478976566) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 8560009904213916385294) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027202705) (lf 3473751) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 837764092583657516) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 9371981929517390020684) (lf 16174948497) (lf 16174948497)) (node (lf 1859787) (lf 8191048005539336503318) (lf 1859787) (lf 1859787))) (node (node (lf 14698373275) (lf 3506559) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136297) (lf 1080959575597170734) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 1022408384810631188) (lf 66526963769431) (lf 66526963769431)) (node (lf 679987) (lf 8191183119025716002848) (lf 679987) (lf 679987))) (node (node (lf 125906229436579) (lf 102263641554998) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 9150503893848021368884) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862875) (lf 78074720927756) (lf 140202833862875) (lf 140202833862875)) (node (lf 9187586568371679461560) (lf 972874282441343024) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1812045835) (lf 3309873) (lf 1812045835) (lf 1812045835)) (node (lf 97318390243469) (lf 1080987064931844192) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 8486466146488078221370) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642343) (lf 8191327224318187470862) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 7896125292435443646508) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 9150666042126304673878) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 15906676941) (lf 96767089967126) (lf 15906676941) (lf 15906676941))) (node (node (lf 120957017686156) (lf 1080958476085460999) (lf 120957017686156) (lf 120957017686156)) (node (lf 94905178124558541550665770) (lf 8855355985369596788782) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843141784) (lf 1022435873675477028) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121131061) (lf 7969786163542802956324) (lf 8121131061) (lf 8121131061))) (node (node (lf 88858040197222780681601030) (lf 136348368306230) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664485213765386246) (lf 9371954894725486215220) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332555800609) (lf 91268860657676) (lf 53332555800609) (lf 53332555800609)) (node (lf 14093884496544365527102) (lf 1044936275599523896) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 90119) (lf 140204243271870) (lf 107764488110136) (lf 90119)) (node (lf 127004935774371) (lf 139647037456438) (lf 127004935774371) (lf 127004935774371)) (node (lf 127007083520195) (lf 8855473082258443518004) (lf 127007083520195) (lf 127007083520195)) (node (lf 12986944728738600452128) (lf 96766418878476) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10403029131) (lf 3359031) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693907620) (lf 1144037459580928096) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306960629901) (lf 8486484160886587736122) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454227497) (lf 127552879132686) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12147925139) (lf 3391845) (lf 12147925139) (lf 12147925139)) (node (lf 31339638579237) (lf 8855355984270085161004) (lf 31339638579237) (lf 31339638579237)) (node (lf 5570600981) (lf 8855446081551400173658) (lf 5570600981) (lf 5570600981)) (node (lf 1957999) (lf 999881586957058070) (lf 1957999) (lf 1957999))) (node (node (lf 2214780943) (lf 95661135872005) (lf 2214780943) (lf 2214780943)) (node (lf 105015911276699) (lf 8265123225404600696878) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 972868785621631014) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712114405) (lf 7010591500505180471332) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597587) (lf 3260681) (lf 13959299132) (lf 1597587)) (node (lf 7046832169) (lf 981896877879017548) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1026932871938015286) (lf 7047028805) (lf 7047028805)) (node (lf 843875) (lf 120955675049996) (lf 843875) (lf 843875))) (node (node (lf 7527046280383705464964) (lf 3277117) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 1144040758250029158) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966939791) (lf 9150666026733141884986) (lf 14966939791) (lf 14966939791)) (node (lf 136904835899561) (lf 90169885884436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5972893719) (lf 3375473) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025301) (lf 9150593961442522431532) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 9371972933313251541088) (lf 52232641372183) (lf 52232641372183)) (node (lf 1958063) (lf 6789122479731647971354) (lf 1958063) (lf 1958063))) (node (node (lf 10551960982613844508686) (lf 1080959577006932014) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8523341883) (lf 9150666020136072118318) (lf 8523341883) (lf 8523341883)) (node (lf 6510321755) (lf 811068) (lf 6510321755) (lf 6510321755)) (node (lf 113039213253971785714155574) (lf 8191210142822503530532) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 1171591) (lf 3211543) (lf 114362363281476) (lf 1171591)) (node (lf 3959775267) (lf 1026938371845161046) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 1144034160575987766) (lf 6107537483) (lf 6107537483)) (node (lf 130307497435301) (lf 6789095451536813932558) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436088337) (lf 3244369) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 8855220876281263800364) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396644407632368042000) (lf 8412724216084984234060) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811051) (lf 8191237155624174780436) (lf 811051) (lf 811051))) (node (node (lf 14564139161) (lf 3449251) (lf 14564139161) (lf 14564139161)) (node (lf 34638307581975) (lf 8264952088618760306734) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 1022398488668962828) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919390896) (lf 122056126218266) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11476983971) (lf 1035926879268028468) (lf 11476983971) (lf 11476983971)) (node (lf 12752191648) (lf 8264979113515059462196) (lf 12752191648) (lf 12752191648)) (node (lf 69825498701915) (lf 14496325720) (lf 69825498701915) (lf 69825498701915)) (node (lf 13872496543862660726840) (lf 7969849215037097885734) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1253509) (lf 3260711) (lf 127557845188696) (lf 1253509)) (node (lf 33538124898317) (lf 1080983764853276679) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132727140365) (lf 7896125300132025040954) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407143297191) (lf 96766553096206) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570207763) (lf 3277145) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 1080958476085542956) (lf 3691421747) (lf 3691421747)) (node (lf 712787) (lf 8412697199984778100822) (lf 712787) (lf 712787)) (node (lf 7584194661) (lf 720658407778156566) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094669) (lf 810742499852582956) (lf 10403094669) (lf 10403094669)) (node (lf 11511308765289750265880) (lf 8043618181331607306286) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509769) (lf 1022431474689376278) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007219) (lf 8191237162221244547104) (lf 2007219) (lf 2007219))) (node (node (lf 8412526040113556504708) (lf 123151745204229) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6778626117) (lf 9150548929844295155764) (lf 6778626117) (lf 6778626117)) (node (lf 140202699612375) (lf 81373255860236) (lf 140202699612375) (lf 140202699612375)) (node (lf 1007675) (lf 107763951239216) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 120958627840056) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 981886982274367546) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430036163) (lf 9372062981116543303732) (lf 14430036163) (lf 14430036163)) (node (lf 123710025179345) (lf 882782497342455820) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11476787339) (lf 3522871) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 1080989263820882020) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 8412724206189379584058) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807751456828358694338600) (lf 7969687075554907602964) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5838675991) (lf 3539301) (lf 5838675991) (lf 5838675991)) (node (lf 33538930286629) (lf 8412679162496524402732) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241689621) (lf 8855464095949909688410) (lf 6241689621) (lf 6241689621)) (node (lf 8523735143) (lf 7969876227838769135638) (lf 8523735143) (lf 8523735143))) (node (node (lf 6375612431) (lf 837765192095219717) (lf 6375612431) (lf 6375612431)) (node (lf 102816283967642) (lf 9371927869829187059758) (lf 102816283967642) (lf 102816283967642)) (node (lf 104576584816600607743361050) (lf 15235153968) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443547829) (lf 8560118002699601379364) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 172037) (lf 3244301) (lf 15570108476) (lf 172037)) (node (lf 12416524455) (lf 1035940073541779532) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1144026463994478646) (lf 13490512069) (lf 13490512069)) (node (lf 1892579) (lf 8191020979543525720078) (lf 1892579) (lf 1892579))) (node (node (lf 9961448974183116652550) (lf 3490115) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155279) (lf 1117024658043895920) (lf 105015240155279) (lf 105015240155279)) (node (lf 999913480043151502) (lf 8265105227498765598796) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9150634525732254580904) (lf 7231952420594004721684) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3825475609) (lf 3482023) (lf 3825475609) (lf 3825475609)) (node (lf 1098979476296319124) (lf 9150611975841031946284) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038389123694614) (lf 9150666047623862812768) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510992464) (lf 87971265249306) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1297089471455625232) (lf 1144009971924451374) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8523341871) (lf 918833285130797108) (lf 8523341871) (lf 8523341871)) (node (lf 123709890977997) (lf 15235317828) (lf 123709890977997) (lf 123709890977997)) (node (lf 17114783975) (lf 8560172045895129923620) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 335877) (lf 3490079) (lf 127556503011396) (lf 335877)) (node (lf 12550774955) (lf 1117010364392734806) (lf 12550774955) (lf 12550774955)) (node (lf 1679563) (lf 1117015860944044086) (lf 1679563) (lf 1679563)) (node (lf 8707908163813707907236) (lf 84671925010446) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11879456911) (lf 3391829) (lf 11879456911) (lf 11879456911)) (node (lf 11879702701) (lf 7896017206044386557996) (lf 11879702701) (lf 11879702701)) (node (lf 15101206733) (lf 9371954907919625748556) (lf 15101206733) (lf 15101206733)) (node (lf 1958125) (lf 8560289130689348747284) (lf 1958125) (lf 1958125))) (node (node (lf 6107389979) (lf 3219847) (lf 6107389979) (lf 6107389979)) (node (lf 93696104730989123407855638) (lf 9371756733043346669614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1022431474018287628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958547) (lf 7231862355198526914592) (lf 958547) (lf 958547))) (node (node (lf 55528894341157) (lf 1116991671687872519) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 9150422829054728552500) (lf 4765294659) (lf 4765294659)) (node (lf 8523620447) (lf 15235514460) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238745) (lf 118758396592166) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1384593) (lf 3457325) (lf 1384593) (lf 1384593)) (node (lf 33538124849165) (lf 1117012562409111559) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 8486421110491804434490) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8781695141208057757862) (lf 9529950222) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013707411) (lf 3391835) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 8043618180232095678508) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 8412724221582542372950) (lf 6107619411) (lf 6107619411)) (node (lf 7315693613) (lf 8560009908611962896406) (lf 7315693613) (lf 7315693613))) (node (node (lf 14832378005) (lf 981879285692973100) (lf 14832378005) (lf 14832378005)) (node (lf 16711622825) (lf 8855274920576303972398) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 1022435873004388378) (lf 136903762043033) (lf 136903762043033)) (node (lf 1859795) (lf 118757993938976) (lf 1859795) (lf 1859795))) (node (node (lf 30239724216359) (lf 125353251864630) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 8486484157588052852788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 7674566187574735667212) (lf 1843297) (lf 1843297)) (node (lf 1999068) (lf 120958090969136) (lf 1999068) (lf 1999068))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 936853181466918972) (lf 1138823)) (node (lf 2751782949) (lf 1035930177802911802) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 1008908577555300406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961569) (lf 9395732492) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7453250302387237781643) (lf 3309881) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 1117018060974129252) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415695) (lf 9371954898024021098554) (lf 14027415695) (lf 14027415695)) (node (lf 136904835916005) (lf 720657308266528788) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83573018345606) (lf 3457383) (lf 83573018345606) (lf 83573018345606)) (node (lf 93091568025198314593337380) (lf 8265123224305089069100) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262711205908) (lf 9150621008329054142554) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 17114734831) (lf 114359276273686) (lf 17114734831) (lf 17114734831))) (node (node (lf 6375563287) (lf 918829990421299246) (lf 6375563287) (lf 6375563287)) (node (lf 173726931304500) (lf 9150593962542034059310) (lf 173726931304500) (lf 173726931304500)) (node (lf 122610245066907) (lf 990893079735795768) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147479) (lf 936838887815741476) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1220741) (lf 3162383) (lf 114361960628286) (lf 1220741)) (node (lf 15637749925) (lf 1117004866834595916) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 1035945568885194806) (lf 14027399365) (lf 14027399365)) (node (lf 57731139018789) (lf 6789077437138304417806) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 105015105904783) (lf 1144050653720461432) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071978770662473870) (lf 9150548943038434689100) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 893027) (lf 8191183112428646236180) (lf 893027) (lf 893027))) (node (node (lf 10805780631) (lf 3473779) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930803) (lf 9371981911925203976236) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610110881991) (lf 9371981942711529554020) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312604388730732592) (lf 101165404979226) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1843361) (lf 918833289090400308) (lf 1843361) (lf 1843361)) (node (lf 140200551866543) (lf 1026919677798301748) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853197) (lf 15235334214) (lf 14832853197) (lf 14832853197)) (node (lf 2039929) (lf 118758262374436) (lf 2039929) (lf 2039929)))) (node (node (node (lf 598041) (lf 3277089) (lf 127556637229126) (lf 598041)) (node (lf 12550758563) (lf 1008926172224684122) (lf 12550758563) (lf 12550758563)) (node (lf 1663171) (lf 1117018059967332406) (lf 1663171) (lf 1663171)) (node (lf 65427989127207) (lf 7674566188674247294990) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14026940557) (lf 3359063) (lf 14026940557) (lf 14026940557)) (node (lf 16174686383) (lf 8855247897879028072492) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 9371972922318135263308) (lf 16174948553) (lf 16174948553)) (node (lf 1958115) (lf 6789095455934860443670) (lf 1958115) (lf 1958115))) (node (node (lf 14698111123) (lf 3408255) (lf 14698111123) (lf 14698111123)) (node (lf 31339772813353) (lf 981880382318624814) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 1022431474152505358) (lf 1777753) (lf 1777753)) (node (lf 974899) (lf 96767761055776) (lf 974899) (lf 974899))) (node (node (lf 88255274414894044227608580) (lf 1144013269854748679) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13624713411) (lf 8265060178308352278580) (lf 13624713411) (lf 13624713411)) (node (lf 8523604055) (lf 5903597691702104670220) (lf 8523604055) (lf 8523604055)) (node (lf 1121531563521933528) (lf 7231952435987167510576) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1646761) (lf 3440943) (lf 1646761) (lf 1646761)) (node (lf 97318390292645) (lf 1026943867054456839) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 8043744288718243676218) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454243941) (lf 108861181181966) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161207443) (lf 3539291) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 8855274919476792344620) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 9371972927815693402198) (lf 14430134419) (lf 14430134419)) (node (lf 16175177933) (lf 7305658333195195957270) (lf 16175177933) (lf 16175177933))) (node (node (lf 120957017735316) (lf 1026915282100977708) (lf 120957017735316) (lf 120957017735316)) (node (lf 34638710399003) (lf 8265060175009817395246) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 1022408385884373028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007157) (lf 127554087092256) (lf 2007157) (lf 2007157))) (node (node (lf 56628003266595) (lf 131950321729590) (lf 56628003266595) (lf 56628003266595)) (node (lf 1630279) (lf 8412724202890844700724) (lf 1630279) (lf 1630279)) (node (lf 53332690018337) (lf 7969732107153134878732) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902529118) (lf 882806686598266936) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 990899676335603772) (lf 1204363)) (node (lf 3288670245) (lf 1116994971095728186) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1144016568389681206) (lf 5973286983) (lf 5973286983)) (node (lf 1013431976714698912) (lf 8560172032700990390284) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9887797121270128132100) (lf 3473723) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91277957943850287122137102) (lf 1080990363466727526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845521) (lf 9371972912422530613306) (lf 16040845521) (lf 16040845521)) (node (lf 136904835915977) (lf 7231862348601457147924) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1253401) (lf 3391851) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 9150566939844758159404) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 9372063002007264231514) (lf 1761367) (lf 1761367)) (node (lf 1958119) (lf 120956346138646) (lf 1958119) (lf 1958119))) (node (node (lf 4228046863) (lf 1008901982968873006) (lf 4228046863) (lf 4228046863)) (node (lf 4228341815) (lf 9150611976940543574062) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253801626) (lf 104460248924220) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 8523800631) (lf 1044925280483246116) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 122887) (lf 3277077) (lf 120959030493246) (lf 122887)) (node (lf 1400875) (lf 1144026464598868044) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 1008926169741606966) (lf 15638077641) (lf 15638077641)) (node (lf 130307766132901) (lf 8191029986742780477454) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 2214731789) (lf 3440973) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 6862972516317008347180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 8486484170782192386124) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007727) (lf 1044916484390223892) (lf 1007727) (lf 1007727))) (node (node (lf 12416393365) (lf 3309943) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930775) (lf 810743594062610478) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 9150666050922397696102) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057660081) (lf 114359544709146) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87650737709102135901454371) (lf 1008905281503756340) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819243169) (lf 1144013269854765108) (lf 12819243169) (lf 12819243169)) (node (lf 1843421) (lf 15235416144) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466164312) (lf 96768163708966) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1253511) (lf 3227941) (lf 127557308317776) (lf 1253511)) (node (lf 26941055131685) (lf 1026940570868416602) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504331) (lf 1144040757645852726) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563297027211302) (lf 87970459942926) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7674638256168252850316) (lf 3490135) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686377) (lf 918828887084285996) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556937) (lf 9150666036628746534988) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859755) (lf 8559982887014198624278) (lf 1859755) (lf 1859755))) (node (node (lf 981886983751221386) (lf 3539327) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279136281) (lf 1116988373153005614) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 1022431474555158548) (lf 6510288969) (lf 6510288969)) (node (lf 111830139851395718072385586) (lf 101165807632416) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 125906229502117) (lf 112159112134710) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 9371864822732938641460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321431) (lf 6493920523659648335884) (lf 15101321431) (lf 15101321431)) (node (lf 1121531562716496056) (lf 999895880608219184) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 2885787659) (lf 3375413) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 1117015860944044037) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 8855401027962940342330) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454243881) (lf 118756785979406) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1220629) (lf 3473761) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 8043699245025388494892) (lf 12550824083) (lf 12550824083)) (node (lf 6241853523) (lf 9372026971011221946454) (lf 6241853523) (lf 6241853523)) (node (lf 15906676909) (lf 7969822184643240591382) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214813719) (lf 1116987274514333740) (lf 2214813719) (lf 2214813719)) (node (lf 94905178124558541550665754) (lf 9150503890549486485550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454455960) (lf 1044959919126413348) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 958565) (lf 8191147092427720228900) (lf 958565) (lf 958565))) (node (node (lf 88859811084653856798556166) (lf 136347495350279) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 8486529193584326639668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332555735073) (lf 6789194529629104635916) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457101795695841518534718) (lf 12348522552) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 155659) (lf 140204243140798) (lf 114361557975096) (lf 155659)) (node (lf 127005338427555) (lf 918836587491065914) (lf 127005338427555) (lf 127005338427555)) (node (lf 14430052551) (lf 9150620987438333214772) (lf 14430052551) (lf 14430052551)) (node (lf 12986944728738332016672) (lf 7231952416195958210572) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11476770955) (lf 3408183) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280693907596) (lf 1144037459110920199) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132676) (lf 8855419042361449857082) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500738633) (lf 7969669061156398088212) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12147957909) (lf 3424613) (lf 12147957909) (lf 12147957909)) (node (lf 31339638579221) (lf 9150503889449974857772) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241853509) (lf 9150593986731289870426) (lf 6241853509) (lf 6241853509)) (node (lf 7584211047) (lf 10066821142) (lf 7584211047) (lf 7584211047))) (node (node (lf 4228128791) (lf 95666437537838) (lf 4228128791) (lf 4228128791)) (node (lf 104466155454634) (lf 8412697177994545545262) (lf 104466155454634) (lf 104466155454634)) (node (lf 104576584825608357357961290) (lf 1022435873809694758) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712114357) (lf 7231952429390097743908) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597603) (lf 3293449) (lf 14496235580) (lf 1597603)) (node (lf 7046897705) (lf 1008918475643289676) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1035940071326974006) (lf 5973352521) (lf 5973352521)) (node (lf 811075) (lf 122055186694156) (lf 811075) (lf 811075))) (node (node (lf 1171471) (lf 3309885) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 1117024657037197317) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966907023) (lf 9372026955618059157562) (lf 14966907023) (lf 14966907023)) (node (lf 9150666052579048063176) (lf 91269397528596) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2214797333) (lf 3408241) (lf 2214797333) (lf 2214797333)) (node (lf 134702322458773) (lf 9371954890327439704108) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 8855473106447699329120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 7674566195271317061658) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613441822734) (lf 1080959577141149742) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 4228309039) (lf 9372026949020989390894) (lf 4228309039) (lf 4228309039)) (node (lf 53332555817037) (lf 1007676) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114800375) (lf 104464611000356) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1237127) (lf 3227927) (lf 118760409858116) (lf 1237127)) (node (lf 3959775243) (lf 1035945571099918422) (lf 3959775243) (lf 3959775243)) (node (lf 5167996939) (lf 1026943867054456886) (lf 5167996939) (lf 5167996939)) (node (lf 134705543946405) (lf 7674539167076483022862) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5436219409) (lf 3260753) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 810742494550982700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396716465226405969936) (lf 8486511192379956658252) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1007659) (lf 107762072190996) (lf 1007659) (lf 1007659))) (node (node (lf 1269787) (lf 3473785) (lf 1269787) (lf 1269787)) (node (lf 65425170161703) (lf 8412526041208705155118) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116066455) (lf 1022407284762116108) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367650955440) (lf 127553684439066) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013854883) (lf 1080962875541815348) (lf 12013854883) (lf 12013854883)) (node (lf 12752126112) (lf 8412553066105004310580) (lf 12752126112) (lf 12752126112)) (node (lf 6510338139) (lf 15235481688) (lf 6510338139) (lf 6510338139)) (node (lf 13872496542763149099064) (lf 104464745218086) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1384581) (lf 3309863) (lf 122060555403356) (lf 1384581)) (node (lf 33538393350181) (lf 1080983766396960858) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 8043699252721969889338) (lf 51132458639373) (lf 51132458639373)) (node (lf 135805189808295) (lf 8191183109130111352846) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 3293529) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 1116987273641377836) (lf 3959857203) (lf 3959857203)) (node (lf 745555) (lf 8855419057754612645974) (lf 745555) (lf 745555)) (node (lf 7584194637) (lf 7674566193072293806102) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832328853) (lf 94566925910060) (lf 14832328853) (lf 14832328853)) (node (lf 11511308765289616048152) (lf 8264979110216524578862) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 972859989528608790) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023651) (lf 8191246169420499304480) (lf 2023651) (lf 2023651))) (node (node (lf 8412526040113757855876) (lf 123154228576310) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681079912863791333380) (lf 9371909858729212428340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587355) (lf 8191029985643268849676) (lf 17114587355) (lf 17114587355)) (node (lf 16443613405) (lf 108863462883376) (lf 16443613405) (lf 16443613405))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 122058139484216) (lf 1138821)) (node (lf 1035923583082487942) (lf 1008908577555300357) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15503777987) (lf 918836583665713206) (lf 15503777987) (lf 15503777987)) (node (lf 123710025179297) (lf 972854491232043020) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 13624270987) (lf 3211577) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 1080989263955099748) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 8486511182484352008250) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807751488355205487591464) (lf 84672327663636) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5838659603) (lf 3359079) (lf 5838659603) (lf 5838659603)) (node (lf 33538930286613) (lf 8855401020266358947884) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852302357) (lf 9150612001129799385178) (lf 7852302357) (lf 7852302357)) (node (lf 7449927727) (lf 107762206408726) (lf 7449927727) (lf 7449927727))) (node (node (lf 6375858209) (lf 837765197128482862) (lf 6375858209) (lf 6375858209)) (node (lf 855786745484361882) (lf 8412724199592309817390) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825607806998102042) (lf 1022425979412856888) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023543) (lf 101166076067876) (lf 2023543) (lf 2023543)))) (node (node (node (lf 303109) (lf 3260685) (lf 8117450202418946539582) (lf 303109)) (node (lf 15637749927) (lf 1080976069681348684) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 981902372551442486) (lf 14027399367) (lf 14027399367)) (node (lf 1859779) (lf 81373390077966) (lf 1859779) (lf 1859779))) (node (node (lf 11745239183) (lf 3260741) (lf 11745239183) (lf 11745239183)) (node (lf 131404458762415) (lf 1144046255673950320) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074081079438) (lf 8412679180088710447180) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9150666052579047833768) (lf 7674674278363839266836) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5972959257) (lf 3359091) (lf 5972959257) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 9371972904725949218860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110882003) (lf 9372026976508780085344) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488510992432) (lf 90170288537626) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1319065) (lf 98964972421172) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 963869282075590708) (lf 12819325103) (lf 12819325103)) (node (lf 15101305051) (lf 1022431477910601798) (lf 15101305051) (lf 15101305051)) (node (lf 17114783959) (lf 107763145932836) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335889) (lf 3522847) (lf 8117504250012521594950) (lf 335889)) (node (lf 11611234443) (lf 1144031962022789206) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 1144037459110920246) (lf 13758980291) (lf 13758980291)) (node (lf 9003056068993060733092) (lf 6125039686479826386958) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14026940559) (lf 3424597) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849709) (lf 8043591158634331406380) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948557) (lf 8486529206778466173004) (lf 16174948557) (lf 16174948557)) (node (lf 1941731) (lf 122055723565076) (lf 1941731) (lf 1941731))) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123407757334) (lf 837765192095285294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 1022435872064864268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958515) (lf 90170691190816) (lf 958515) (lf 958515))) (node (node (lf 88253503491431971867082756) (lf 1116991672695062580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5570617411) (lf 9371783757939645825076) (lf 5570617411) (lf 5570617411)) (node (lf 69825364451415) (lf 14898978910) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238713) (lf 122056931524646) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1646737) (lf 3522861) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 1117012563415990362) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939107644646129676) (lf 8855355991966666555450) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076843046387410583718) (lf 7969849201842958352398) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161191059) (lf 3440987) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 8264979109117012951084) (lf 3691405347) (lf 3691405347)) (node (lf 5839151171) (lf 8855446079352376918102) (lf 5839151171) (lf 5839151171)) (node (lf 7315497005) (lf 87970996813846) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832377997) (lf 1008900883457245228) (lf 14832377997) (lf 14832377997)) (node (lf 16711622809) (lf 9150422825756193669166) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 15234973722) (lf 136904298930377) (lf 136904298930377)) (node (lf 1859763) (lf 120957017227296) (lf 1859763) (lf 1859763))) (node (node (lf 56628003282983) (lf 125353386082358) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026930679425286276) (lf 8855419039062914973748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332690051161) (lf 8191075021639542636556) (lf 53332690051161) (lf 53332690051161)) (node (lf 1933532) (lf 122057602613296) (lf 1933532) (lf 1933532))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 999903577189630012) (lf 1204359)) (node (lf 3288670247) (lf 1035930177937129530) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1026922976333217846) (lf 1646665) (lf 1646665)) (node (lf 123709622460577) (lf 8191210129628363997196) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 1144039658604183652) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966988999) (lf 8486529196882861523002) (lf 14966988999) (lf 14966988999)) (node (lf 128108608659657) (lf 7969714097152671875092) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 963853893275631750) (lf 3506535) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593337364) (lf 8412697176895033917484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063285182484) (lf 9371981937213971415130) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 1974511) (lf 8117540252421261557782) (lf 1974511) (lf 1974511))) (node (node (lf 4228079631) (lf 918829990555516974) (lf 4228079631) (lf 4228079631)) (node (lf 173726931255340) (lf 9371954891426951331886) (lf 173726931255340) (lf 173726931255340)) (node (lf 122610245001371) (lf 1044959920468590648) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147447) (lf 972867685371576356) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1351813) (lf 3178773) (lf 8191327250706466537534) (lf 1351813)) (node (lf 12416589993) (lf 1144026463994478597) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1080981565829988406) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280644) (lf 675618013457858574) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1140973581) (lf 3260743) (lf 1140973581) (lf 1140973581)) (node (lf 105015105872015) (lf 1144050653854679160) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 9371909871923351961676) (lf 1712209) (lf 1712209)) (node (lf 893003) (lf 101165002326036) (lf 893003) (lf 893003))) (node (node (lf 12416393367) (lf 3506547) (lf 12416393367) (lf 12416393367)) (node (lf 31339772796967) (lf 9150666019036560490540) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653084887) (lf 9150666049822886068324) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074417) (lf 10335256602) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1335331) (lf 963869285229969460) (lf 1335331) (lf 1335331)) (node (lf 139650796044462) (lf 1035926877187260468) (lf 139650796044462) (lf 139650796044462)) (node (lf 1810651) (lf 1022435876628267088) (lf 1810651) (lf 1810651)) (node (lf 66528440295481) (lf 120957285662756) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 598057) (lf 3359011) (lf 8560262142076933308496) (lf 598057)) (node (lf 12550758539) (lf 1008926169741606919) (lf 12550758539) (lf 12550758539)) (node (lf 1794251) (lf 1144039658134208566) (lf 1794251) (lf 1794251)) (node (lf 57731273252903) (lf 7969714093854136991758) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879587985) (lf 3408215) (lf 11879587985) (lf 11879587985)) (node (lf 11879686313) (lf 9150395803058917769260) (lf 11879686313) (lf 11879686313)) (node (lf 16175079633) (lf 8855473095452583051340) (lf 16175079633) (lf 16175079633)) (node (lf 1958091) (lf 7674539171474529533974) (lf 1958091) (lf 1958091))) (node (node (lf 12550627467) (lf 3441023) (lf 12550627467) (lf 12550627467)) (node (lf 31339772813337) (lf 1008901980485500974) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288983) (lf 1022435872199081998) (lf 6510288983) (lf 6510288983)) (node (lf 811091) (lf 828750296393383968) (lf 811091) (lf 811091))) (node (node (lf 99517413499043) (lf 1144013270459334708) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 8412634130898297126964) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 7674485122781442850828) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121531563521933496) (lf 101166881374256) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 7379454317793767374980) (lf 3457327) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 1026943869403299936) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 8265105217603160948794) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500755045) (lf 8117504219226196017166) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 9150422824656682041388) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 8855473100950141190230) (lf 14698569923) (lf 14698569923)) (node (lf 16175177901) (lf 7969741119849947774998) (lf 16175177901) (lf 16175177901))) (node (node (lf 120957017735308) (lf 1080958476085460997) (lf 120957017735308) (lf 120957017735308)) (node (lf 33539064487963) (lf 8412634127599762243630) (lf 33539064487963) (lf 33539064487963)) (node (lf 1117015867454570648) (lf 1022418281489170468) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121131109) (lf 91270471270436) (lf 8121131109) (lf 8121131109))) (node (node (lf 56628540137507) (lf 131948911968263) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687899719) (lf 8855446060660679245876) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332689952801) (lf 8191093036038052151308) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544902529086) (lf 936849882932019256) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1335435) (lf 3178761) (lf 1044942872669356092) (lf 1335435)) (node (lf 3825541157) (lf 1116994971229945914) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 963882476215304246) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976446263456) (lf 107761535320076) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9887797121270329483268) (lf 3506491) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943849737030778894) (lf 1117019160351539302) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966988943) (lf 8855473085556978401338) (lf 14966988943) (lf 14966988943)) (node (lf 136904835915945) (lf 7674584206371291693076) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1677910037) (lf 3457387) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 9371927868729675431980) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 8486529217773582450784) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040911023) (lf 8560289131788860375062) (lf 16040911023) (lf 16040911023))) (node (node (lf 6375530511) (lf 1008901983103090734) (lf 6375530511) (lf 6375530511)) (node (lf 69823216705591) (lf 9371972905825460846638) (lf 69823216705591) (lf 69823216705591)) (node (lf 990912328639266970) (lf 114355853721660) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 7986798679) (lf 11006345252) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 188423) (lf 3293461) (lf 122058542137406) (lf 188423)) (node (lf 3154485291) (lf 981902375571374166) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 1026940568519524406) (lf 15638143177) (lf 15638143177)) (node (lf 134705812644037) (lf 8559964868217642598414) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3288473613) (lf 3457357) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 7527055302971760164908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 8855419052257054507084) (lf 62127843418129) (lf 62127843418129)) (node (lf 909387) (lf 9932603412) (lf 909387) (lf 909387))) (node (node (lf 14563877013) (lf 3375481) (lf 14563877013) (lf 14563877013)) (node (lf 65425170178103) (lf 6862999539014284247086) (lf 65425170178103) (lf 65425170178103)) (node (lf 122609976631447) (lf 9372026979807314968678) (lf 122609976631447) (lf 122609976631447)) (node (lf 132506789224625) (lf 118757591285786) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11208532131) (lf 1026919677798285317) (lf 11208532131) (lf 11208532131)) (node (lf 12416589985) (lf 7527109350565335220276) (lf 12416589985) (lf 12416589985)) (node (lf 1810637) (lf 1022438076188426328) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164280) (lf 101166210285606) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1384583) (lf 3260709) (lf 8560280160873489334360) (lf 1384583)) (node (lf 26941055131661) (lf 1035947770123173978) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1117024657037197366) (lf 1679437) (lf 1679437)) (node (lf 131407277777095) (lf 90169483231246) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 3178841) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 981879282806997036) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556881) (lf 9372026965513663807564) (lf 123709085556881) (lf 123709085556881)) (node (lf 1663147) (lf 84672461881366) (lf 1663147) (lf 1663147))) (node (node (lf 10805797013) (lf 9060139013) (lf 10805797013) (lf 10805797013)) (node (lf 66524279119897) (lf 1144009971319881774) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120967257) (lf 1022435872601735188) (lf 8120967257) (lf 8120967257)) (node (lf 2023669) (lf 999887084515196960) (lf 2023669) (lf 2023669))) (node (node (lf 6641602578041397330052) (lf 112159246352438) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 8043744285419708792884) (lf 1613893) (lf 1613893)) (node (lf 140202833862871) (lf 666609714691473420) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121530463204868280) (lf 1044931877553012784) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1812062219) (lf 3424565) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 1117015861816655968) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 9150548933142830039098) (lf 130306960629957) (lf 130306960629957)) (node (lf 66527500755017) (lf 120955809267726) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3556941843) (lf 3490145) (lf 3556941843) (lf 3556941843)) (node (lf 837768498751226002) (lf 8265060173910305767468) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973368901) (lf 9372062999808240975958) (lf 5973368901) (lf 5973368901)) (node (lf 1941709) (lf 8191183113528157863958) (lf 1941709) (lf 1941709))) (node (node (lf 2214813711) (lf 1144008872278605868) (lf 2214813711) (lf 2214813711)) (node (lf 94905178124558541550600218) (lf 9371864819434403758126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 1022418281623388198) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 8560081973902582349860) (lf 7852564533) (lf 7852564533))) (node (node (lf 88859811120682653817520134) (lf 136348502523958) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504451858438) (lf 8855464075059188760628) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332287299617) (lf 7969786150348663422988) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204310257855) (lf 104465953177656) (lf 140204310257855) (lf 140204310257855)))))))
set_option maxRecDepth 524288 in
private def p36765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ec17e807100ea2eec08a83ab226a205c4ab87f6a26b1894444891306a2197408883f517ca154c2a785dd0af944a63cc81e9070e447638487e1047a09341288ad716960b141d691290fed446631587890df2192a1c7c58f028e0e3a14cc20303d2445c56b823f058a1ccc14c84b7014e12ba88bc62b0dfa43c2102c2c50e65080e10189cf0e3a1c941084203a22e071c88e820316962eec89b8205180e1e84114822f22323004311870503d244d489d91418cb644fe43a913d928a244a89bc399073644da89dd11d0e0a1b6436681e9225e43cc56b512f847e0b1414b511da25e447289cc9570fe944de8998bcca26b19cc33a9119180144ce36c8386a0fb41f43655131922a24b446d512f851a273c38e820ea25b1e745dd512b8ffa44a68848296a24f1b2c4789125925a247a891c0a305114486176837aa23f090c1768382a23b1c945a5511b8e42303288cc6d50d9a444a88bc7171811445627885988feb1f843fa51138f12192a888c58708da443e4758953117544363f087fd22120a72885c92d10ed442643b892d12b1441e0748108a20b0d9402c91039126209649188248cc3012433082ab04150cce01b8229037e078a194c3290eca0cca077c04904560a9c10440ed81de03b43b9404d809e013403d8098a2030bd41c350ff8ed61dc42a450fd8a5e14dc3b950fb81f2165427d50f9806a04f403b50e78cc610cc87346658c5a199437050f7837e07840ef878d065943d60df81e0a1e708ac1148284a1e3093437050ef8e3a43b622686e0a1cf012487350eb809208b403b50e984460d82873c20d004e1052872c04b086601da871cf750e563da2870c3b91ea9437e1dd83bf1fc5216e4a6885aa1b3012486c50dd845201240df820ca1b70a9c00250d9841a004c03b4005809208ac10740018016001400090d780b20fec40f88b3929622ca86ac7a721a1434e26e8076a1a31c8c1d98804a19f093414481690719433637c90cb8f121faa864c5bd2145431e1b6836f00ed43163f0879d07561ff2861c43d00ed43064998945113542fe0358574912f254c44b50bd8fc20bb43ce8383212a1fda85dd0a90c0142e64a988f8a02b20544aa46a98d521682705d0131c16118c80a50b78e020a1a1bfc6230efe1bb41bf50b58da60e1a859c2f5066142b647584e707ca20744658510a14f18ac324509387120e2c3b290758da61fc269fc6ff08a21fc43b1859e95370dac196437786ee34f469f85cd0bda424c856907511e6206c54d50759a7e0ddc69e90b11a261e0c2e687e1214e41d43f850a789ce429a83ac3771a7a42c468986ff20ea335a858c7831a652a6e3c18a9b1a6716dc3f64a9b92161e0c54d87ed0fd640ac6d285bf0dc61be42f58cd71a661eac1f290210c6e0fcc33990af886e1f52856c7830b9a1f8485185a30b6e16fc6898cd709ce111485388eb103a22ec48187eb0dc61be43808d331662188c1f2846f04da18ea855c14d070542a683b88f8a1270ddc69e8d3f0b9a1f843a590930ff2255440a88ed0e9a428c853c5a30b6e16fc6898cd7088a161a852c1110345428e3c187eca14313c42f1909f88ae166284ec4f10bc6426622b85a0a12b255444cc94f1131421e2f185b70b3133de173837a86ef1de469f909306ee327c84a8c0505ea1e2c3f586d3070e0e3467b9086a12b34fc2e687910fc21fe44a8881d127e157c3e0835918b1421e0ad8d1286ff073431d43779a7e17343c887e1074a1fe44aa881511320ddc84a814706fe0df412082e716623014380878b0fe2168c84350959a7e17343c887e1074a1fe44aa88151132425484c837ca12b2a6c0a68d130b6e426c3f886d10df21bfc2cf8d3319ae13dc1f885ab07ca40721bbcd3f0b9a1e443f083a50ff2255440a8931212a051c1bb814d1a2616dc84d87f10da21be42cf8d3309c6188c3ae509b8ec6425e22b859ea12b34fc2e687910fc20e943fc8955102a22644a8881d12064254843909b180a0b9c1c88383166208f435c86c504861c045d087f1059a1e2414382851a66028c0e5909719ad421e4aa881511da16fc2db8cd7210e344a84dc78b1a7e1f843f88701166209041c1909985da316284bc3e50c75425669f85cd0f221f841d287f912aa2054498889912a2207449f89030b4642543f886ff0b56335a84ac78b0f12301469982e70c46157c3ae83830f82140c35c830d0c75424e1d58c58a12310e4357508f849a0e2a844c14d048642242c44cf799ee335c37f8d3f0b9a1e443f083990ff2254440e893f0fd631643ba878b180a42362af908b86b21f02844c75b070533de69f85cd0f221f841cc87f912aa205447685a7088a162c0a68c9f075e34fc3f0879107321fe44aa881511da11142c5814d193e161c2768cf7028e1d6c3a684e312ae205c4448951103a24fc5d09085166209341c6876b05ea316460283590f820d342aa810b032205f42a6854f094e39a41dd8e5ca10f11142c550858fc21fe44aa881511da111437790810eae161a841c45709e21682840c7e10e2208fc3fb907f8d96255483ec94f123941ee17d820ca0f30f4c216878507dd41de4a98950a0eb1f8c69f85c50b4e111483a8955102a23b42738586a0eb31643ce83ab0ff141ce3ce88f30ff241c640d895aa0df167c3b8838ca0db16ac288506b8b3e1aa627b84f900511a9e35380750d51) (ReplayFast.packedGroup 6 0x1b3c36687b12235247e37f8bdb088a1c0456b82410df2300431186f318121f9437186cd234e2f948c08c0d0e121b2c48f892d12b2466a8d3c6ff17b611143808ad704821be460086230de630243f286e32292469c60651498e12173c3cd9148a34f1bcc37c86cd10061eb435385d120d146960a282372343036c03b519f915622828cec2cd0571466e2e988bea2f30b3415e488b911624564968914a24b1b2c892889ca2d7155c83151218fca0e7c89051658fca0bb41ce837aa277188c48188bb0c7609b4238511b882619a2839c4ed0b86161a4a8c7e5029a171c2c5491d84d61cca476c7eb0eca0e1a40ec15b22f920561d58bba8fe31e6438687f48aa31b6c3b6859e84bb04441a8410b8aa22d2c12887e12236042c12e838b071a1d943f885bf0b6e2f6c5f8844522d641ea12ec5511696094489d815b17e2042c3f0911b0eca1fc45dd85a3075641cc8ce410b8aa22d2c128916522361b3436786d10dc61bfc37987010df22f6c6048ad718021c24085891d17e211148cd825d070e0afc15c876b05822eec86284a712a219c440e8c07124a19d4397425d828e188c08587090aa22d2c12887e122360e145dd90c512aa097440a86730cea23b48bc519b8aa245f45a5491d82b616dc83747fb8de61faa2a8d19b0aa2466c0a387e1223624743fd881511da139c2c447fb875a1c443f0911b0ff524768cf83ad0e221f8488d91a1123a20543fdc9550ff5467e2d187eea337467c2d1919aa34710e403b475791da24743ab519fa33e466e88d83ad0e221f843fd8955102a24748cd8bf10fde468637186ff0e021be45ed8ad71802111411f86230d95467e88d83ad0e221f843fd8955102a23b48cd8bf1233b139c2c384450b7e2f6a8cdc9cb139e16dc835513d896e19cc3a0506ba0d60e3483782fb05fa44f285ac7ed0fde1d9485a4825904a0162835c6df04aa095c835519990a6224649d8890912b23dc44a519789da14a28cac1b50c35464e33186aca3231bd43a0518f8ed60e1a8c6c7090fe945fe0a08370a2cb45942de917ea3171c643a25189923e1b2a8c3c715100545fe8bf8bf122ca446c14c8bdb0b52419a8c2c5af0fda460e3b18598a2ff056c8b2917f08ba16c42ce51818f5e200a8bfc9cb139e080c1c686df04aa1aa2101c77105f60bf410185a0a2fb09441d7838aa2f70944370515ba2b623628bac70322e945e62c78c0709da19ac3d88be4a2ef09348bac0a3050d45ce4a988eaa2e31f843fd5165a2ca2fc42db815b0b3616743b1916f8da21fc28b2d16517f245a45ed84450fc6446c8668c010c461bac83d83e50efa23ac40e88bb120611a431b84b7097619cc604916d8de61c5c3a0516b91da20544aa839922360ec460688ff177545a637f91678b7e1fba8b2cbf922ce056c8b251678b462fe48b3838d0eca1dc43f8859b0dfe2fc42d38bdaa2cf168c36f859d22cb16945f851638e2a202247fc79d0ff1206e40d88fea20701648818366a2c303c408d515f8e1243128aec5570a5115de1a982c1078115ce2b980730aed446e88d915d08ae2fc28aed15f0ba22f9288dd15f17ca446c2e88bf0a23717048b0911b22ae30342e0876922b9446e8ab911aa2c3056c2d0515fa2ae30343d785c10e4245761d8880a8aa3056c5f8454b8aa21da42a547f78e221f843ce83a90fed456e4a28956a2b3116422a8028a2af17545f285c10ba617345f88bf922ab115c27891538b5e16628a8c7e10f321c343fb465d8c4a19728a7c62d0e3a104c3d88670a29b113443b514b845e08a43255149a0fe1fd2838d1490d951d5e2c387570d95246e40e891b0d9523ce4799071218945264908587228f206c4795145929e23b289ec45d0407116c014410b82160ccc0df89cb0452077c1019117049a273c89e8208a287114c2278028a27b116422a802905fa44ee1d78386a25b1fd480a88ec871f1c04142425d92aa205448e86e90d9608fc5a588ed12a2207449289030e5e097431c83af0e9a0e3a88ec6750cb5244e89e8956917f43145dd48198c5e18c40144817925a22fa14cc5b9034b1bfc3f7410b90320a64603862d0406042c126825115ae069440b878f0f3619a42098be4902f07a488e41a596960b1438481e90ce60eb4489410b8c5a1c243f0820303d244ec085838705c61dac5dd879d07561fdc4a88957103a205c49288890e5e0d44339914282171c241608bbb07560e1c5dd879d0716051c0e387710ed60b8c31687e1040607a44e787f712ae256c40b881b111221341a8834b021644b41a98669078208bc0d48209057a029c08881a517ca17042a95143a25a19a289dc6e30dce1b842268bdaa25b104c0888be4903344b440c5129a0ee2492489c6e9225e1cbc43889531249206614c8c072252206243bc70321e120661cc913512b2206443b862d0406244c56b824d0e021b82489c3990e12244a89bc4ed022214b2894c399226a255440a88ed0882113422b8bdb17e21f842e9907b89ce16a42c3491383d244bc89442998e1207a4312879920f60e6489a8957102e244c32d82990cea18ac60051358e12444e3f087f6853341ec3cc86250e1207a432d865d0ce619d41fa8c0105321b4488942998406445c56b86e907321c243f087f712a2256440e8819124a21dc14c9129875e2d2a83dc7990ca61c243f081e9139e44a4171876b0ee2)) (q (ReplayFast.packedGroup 6 0x253c0de48cd929e2332480c94f120920a64a98828904f254c41348d592a6243a463c95311a922164a98884915f248c45748659246219242fc92310bd20be491882e916f248c46348b5924622da407c93b101d218e49d8862908f24ec423483b927620ea455c93b11692236455888c910722ac441486f915621ba427c8ab109d0f4648083d091bb240446e48d39202234a460c90111812136480884c923324b48c44907925a24aa47bc945128521fe4a2887e919f251446748b1928a241a454c8a9116123a645488e8919322a446448b9915222e23d2c8f70f4922b647b8918914f23dc453487b91ee21ea433c8f710cd218647b8860901b252c40647a5927a1e923aec9390eb9216649b875c90af24d43ae4829925e1d72365c9210d950f4645683d0837b21640de482790ae06f202cc82900b120864138058903f208402c4813903e0162006c81300192046408800c901f203c006523987ca1bac3be846f012e0a240e5863aa23b1c1c312911c86f71f941bd43838fca0e0a1bec7e506f90e063f283808ffb1f843fe458b8fc6162a2c7c7e30b1d161e3f185868b131f8c2c4458d8fc6163231cc6230c7118ee311863a9123011c44851cd8c5a4732908c4cf2421482e37a920aa2ef1c0c8bb4661845619828a5c62b2295441e01a9106871f09341c75161808e458287ac22921e9439e11790e684130124104420b8092082a106c049041908460248210882b012c20a420f8092083a0f0c03703c134fe2d98d3e839318c40e443dd8c5e0f72338c62d0ce1045e02381168237011c08d4119808e0462059c0450165029601980a4821300d40844115808e0452325c62b0c95193e315864e8cdf18b4337466d8c5a19b2335c62d0cd519a6316866883bf00dc0ef41e7806e079a0f1c03703c5079601b81e487db00e41f643eb80720faa1f8c03907e10fbe01c83ee87e700e41f9464d8c561932328c62b0ca1483601b920ca0f300e483c522f8bc2489c91784aa9bf309ac1338df8a46f0eb42ea91eaa46b317c61b857b1896156c7f5523398be30dc918808d0af6312c2ad8e7ca463178440192270ece0232406c80d001948be05980210829471620d91c4811b02cc046808f0dc148b6742817f1e8d48ae2ad8f1aa4533fc47f587bb1fad489e25984b107b21052912c6dd04ae09543b9922389e613d401452219ec240942ff9026a43f05ec0ba808501494876386865aa4371d843b387d4a213442414f52198f0a1a843ea52178dda073413752158096152a8f5c70f0f321ff28ded1eb209919263c290af0c911f7e010845923791f763ee875f0fbd484e09c81370fb1484638b844d0961483e2b6854aa41b017c00c81e2a4171c5c2678744a41341dc48152078c4a1c3c3d081f90cb548160949104a4071d8c29987d8a40344fc14b51ff8c46240c43e8639062a19cc1a987d6a3fb2204436c92d10d947ee7cf8ebf06223ff28fcc71709ae12ca67bc24319ed47de1608296a3eb1c5c26b8744a3e71a643898742a033406431a9012a3e3173c3fa51ef806a00cc008800f02f605cc8f6c59302b947ae7e48657208547a617f8772a3cf1f94121839b06f5479616d828aa3c700d401b91daa3c300d401b90b2a3bf0c54484c909125a22028eec907128a21aa8edc36b06514506885889c926725142718932a18343043ae429d8e1e1e840fc9141053921c64a98870a3b308546c451bfa37e01628ebc059237e027a8eac03700723eba8e9c3e51f5d474638a8804a39f1c5c26b8740a39b1c4c335510fa21e11a28e5c71905aa1d0a8e4c92d1211471e3868658904724ec4118058a38b13248d3d1a700b1470e1fa84aea35701648d581cea38304dc03b51b3a36a25343ec48439296210a4a6c141236524c64a789310eb920e64a68838a37f20ac410485390a606b2448c139022921e61648365112221e28dec415096922264a28888a3771dfc8dcc945126724cc3ae48e39276238a41ac94b106946de3cc870d096212bc2e083f50ffa244c32c51318f3e149c89886589057253441551b5828646ce06b8076a363036403b51af83520f228d6c5c519c929761ef851094b7297452d8076a357216c41051a7a34e208a8d4c8e3234f24ec462485d927621728cdc0cf00ed463e0a2807685bb0b7c16e8076857b1c6415e5149824604c4294511588ae445285cc5510b3e1b8427c84f7049e092c014508785fa0bec8a150158fc60bb40a690ab0b12228645088ab11e9247e3d6871b100923ae3f2839f11fd1d5e85c88ea84bb1e8c12e410b8eae2f340858c0d0da61b341d888d9a31e201245fc94511b11d5e37f8bdb0eae2fc445f8be5123e17645fc85b70ae616ac2ab9060923f1d5c5f886ff17b61be460086d113960f9480a8599123e13dc1f8904aa02b1d5c2db8bf0923f1b443ab8bf1117e2f9436685990ed2200c2ea8c0c917f1d5c5f886d109e2421a3abc70115ae090437f8bdb0de630243f286e3088a247c2e0914917ca17a42ee8c0d17f21c242d388bf202a1d5a8a4c6e30fca1bcc60486f91802188c3808ad704821bfc5ed84452292303448f85c10bc22fe42d384bb029a162c47589531176446e1f28468923f1bfc5ed84450e022b5c12086f91802188c3798c090fca1b8c366891f0cea301c88d8be5229230343d68802a2371bcc60486f91802247c33a8c070ce6) (q (ReplayFast.packedGroup 6 0x31849208c36810302045ad8c592222489c2668c2924924334926cc5f18b2314c353867720d1492e61b8c5f0af2156483152498bc217646308c41075a250c923c955228a2482922c45722a5489e888808118b2489c921cc4b18be15f42af9062a4831c848c0523f9896317c61b857b2477156c83152279896317c25b8b5b093e489c2f485e318c231041d6894312b6206c91bc55f0b4a1802913cc4b18be046461b857b0ab639f478d818503223db479f80d902c60694270511181022d6c62c89f913ea48dc9138c61075a250c4aa914509b2133403b8c2924764444917c4cd1852115c91783f318a648f61f2904aa47713346148955228a1764888523781021e0c3f586ff09c2036406d83c8a46b1bfc2df87e8a45f1e1435287d70fba1da43098598a45311142c345ad8b5a1662913c7a7238f1c848e2c5e110050b2e72e81871c81020604082cb235f1ebc2f491d6a31308c40f351318f061f5a895c2390d5543ee2df8c28a1ef144446788eea0e713c42d087730aa603dc44847b9804a0452165c08118c20b2c2e085d30b9a31048aa8c4a8cb303c408a42cb96b631841d68c59128625644ab891511ee1ee462f82cb243a1964808d0cd18a519663bb867718c21e645ad83ad0e1e27cc808905d0cb6196482087bd03de0ef40988f75018a17fc87b42cb8f722d6c63083ad18b2250c4ac91c50f72317c5ad8c61075a31644a18955228a255c47b8959122a47243cc870f13e627dc83882cb18a61e243f4864b223e4374625857d0abe48a4832906324063f3414884a71cf90b2e3bb86770f7e1ef482e86591fe2088c20e8131018e208444a887b205a43a4165830d0dda18e2838cc5f0ce61a9c3c487e9223e312c828c7790abe1ef267bc54b0a9213d408a47b981022d6c63083ad18b2250c4ac91c90c9a1eac37187830df21bfc6298c290efa0f943eb86730c6d19363c187ea8a5746bc30144438f0a1aaa05ac77d236d020662c8b5b0e1e046483890510102462462f921d016a1be462987770cee48d205ad07120a202048c4921d18be001461b811918b22d6c387864d1fa2404491a81ef0e9a1ee405a9072810341c4828800518b230dc08c8b5b0e1e31841d6894312b2255c48a88f70102317c90e91c50fd61dd43c491c7246502065ad8c61075a250c4ab88bf12b2442c1608c370f3e0464387862513e627dc3c18cf70fd607d40f786cd0da21b8c37c86ff0e02314c6148ae5047e4204895829b0102110c05484af21f60fd433986790fba44c42aa852aa0a330dc4fc85c10baa172c2e88c6118963104390922708ae0334917464d98b2317c33b8c53243a001491b923b243a317c61b87210bc2312c2bd855b20a2105425191eb004e193291dcc5f07ea195c7df87bb0bc215ec9015237800a31648eb8fcf0ebe195c85391eb20a548d662f8c3720d23c8c91a852320ca17842bd523598b230dc3cf8659122a17844a38c4b0ab61ef205acc3702323c8c086905d016a148c2f6857b20c948c61218382816b312c4fc89f321ee1c8405a92308c9b18ac853864d0f1a08c4370827503bd48ce3cf86590f7a148c791521d84721aba8f2c7a723ad33de1d682c11f8e33dc77c83bd030a3d4a897c0a9225d12b636b84aca2570b044fc89f5014e033414d8077047e0b5c5725071986e44ac8c490710b82172c2e88c4b188216bc2bc8618a0e344ac8c48c5f186e31645ad870f0c4a479437186f90dfe1c043538c5318522b9433b823f20e241a28f2d12b2312317c61b8c5923ca19cc33b8c530f12429c32590dd0af247ac8ff92030bc2156c62552039f9a195c82851ffa01e1eec83151eb87a610528f2c9f922561c848c48c5f186e2d6c8f285e1246a312c2bd855b1b8e4194357806d045e48cc1488fcca3cb41a49138dd10d5e01b404651898f061e9c3ec91890b82475e3908802a31330dc62c8b5b0e1e18948c486cd0dc61bfc380880318522b9411f90718bce17846208c4b0fc613b422285a720e146263f48721100618242ba512b98b230dc3cf8b5b18c217541d6894312b2255c47b918918be47143f587750f1244ac62951c78cee314a8e2cc5f2392316437186f90dfe314c61487770cee46de1f28636a3132d6c63083ad186e31643cf86250f061fac37186ff0e0230a45729081088a34cc620513b825a4412898c10d021e44be4068812a25719dc891c5590f79447e2dc85af185244466208921888a2482886c77f23fd43ee3f091b6a1ef010c8e250e18056475a85ec6ed227542ae3f0912aa1131f8c888507b87424222046c04501191f7e00a87dea0e718948985015873a405267bc7112219254e01b90f68c9318ac324429d8c4a0a724a7c7e5215525361cf90bc92971f8491b49458c4a48724a1c7e123d524f63b4920292771f9467b49398c4a471a49bc6f723c924d611b894c925f1f8c839492d8e1644ba495c7032245248e1cd911e91ff1f8447f49218fc641ea487c52f21f524161dd90e08c6f188c31b4103805a040a32cc6250cb1074e01781d283a300bc0e841cf805e073a1f3c03107cd0276015809c813300ac04c409b8056026a04fc02b013d044e01f8112815b00f405641fd808207f20ffc04103fd07ee02081fa83ab00bc0ea4201808208021fec04307f90fee02183fa8803010c20043ff80860ffa3fcc7e10ff1196e312865a837b) (ReplayFast.packedGroup 6 0x1784630870d0fe225644ab8955122a23dc8a2928ea54b1be4951c7890fd134ce3518d3324dd499e86686a69a671a8c3c18d330f06312c61b85c121ee3102917c43108661f52351c5dd0b82316462585e90bc6318462087990fe2255c4aa88cf11ee45149338c5f0abe1de4351922ea5430234257529f91aa24fa351c6730f7919263518648a53b0a648668c29128a314a94dc1b50c414a663f083a505ce1ff494bc93112a949461a9832aa497451c42c51558df2455287bc4ed0aae43343f58c530dfe1df4614894587ca43da3cfc08b016515c63c19131087e1f62040c9450f3e020492880810f3e25149258c370ba215c4620524b928a4902040cc59252e1e7c4a28081249a492c920911f98c21fc44aa9145223d492e61b924b028204dc0a28f731e42418c30f81850a463a0c24d9052a52f43243cf5295a4661f5291fc0f113ef04dc08a479f928a020462592270f3e317c4fb8c61248230dc91f855b028a418a3cfcc4b244e251462c879f186e479463087f124ca3104949c783252316dc92c90670b5630a2932c955228a49ec932479f9896489c4a280810f3e310492ac5b722292516040835318b217044a2925518be1e4c2f08c610fe2255c4aa88f7228a492488f8c52a4ff15643e05255a1922512919c23b0d5525162e080811896251463089f7246642c42f549f798b21fc44ab88f70f320d4c62f89f72492314c927925b1881493e4aa914512ae23dc467922ea4931ddc33b87bea46717043cf85e3188147fe126838c8f3f1eac1b5836d17721e0c866879f0fd525164a285e924dd27de11d86ae928b02041b785e90aea25124f9c8f711dd21ee43d8820928b1e0c04087a70faa08ec92a479f8dfe30a43cf86ab0fa91e7e3c185550fa6139c3c092488cff07348864081928a48cc92780808ae3475c3b49244810348cc040811d00d601c462c89f313ee403c2b88c5f0d5e41a48ff82270cfe050c09c8f731e4205f40c281871e8a3a0c81f808b01660ab41468fef01860b26410887b059115c662c8081128a48cc93f8c3700e215c48f287dd0f3e318293fc07124fd4a2633b91b78dd646da943cc290ef2492692490f78b5243dc490527f888615a462f86af24eb47fc8345233928a02040388c590b8217842ee8c61186e1c343f8895912ae255448a88f7228a49d462f86af223e314c9198677027215648325275928a177461b85c118b21784630808100e215c43ee879f8d561c343cf911f228e256c4a587fd24ea2d6a921c251070d25160408c4b244e490c61b927f128a317c934c55b0ae6418a4a2d22718b227cc4fb91e518c21e7c80787f112b224544a287b5023a155c272906324d2050c1fb8f73035644124a2c2270432251293fd24324fe49be61b8c4b18be156c2b990cd24dd49fe9218c4b24fe17ac3c185b724b21fa461486f918a60fcc2d583e5209149fe04080710f4e44c492ad0cd0d5541b61f2855709ca1df4836524987be0f9462986f9214d490e6259227010204740388c5913e627dc28e844318be1abc921900f20d247fc113867f028604fc09c8f731d9e3c840d580e11087044c4218812a487312c9138c59010201c42218c5f0d5e46bc63087f112aa45144ab88f7119e178c620922f8f26157c3bc85a509ce24843de8511185219dc1ef86ff18a645563c490a688871eac038856d0fba110c3ec408198b227e44fa8081248649549248c6122aa30dc2ea924b0fe21c9493f8c4108ae139493483f5095648bc26c8076a4ff1fc44aa914509da49a41fa8921250d4556040924324aa4924630927f2512174c8aa5289a492318462c92838fe225548a2911f2499492639192772506200c61b87692492492a92ac5c1248631649448c610e1a1fc44ac895712aa245447b914524aa046461b928fa19248cc88fc7890df2447c3f4523398be316462986a70eee19dc919528d8b7a1fb2945c6ff0fd14a262f09242a50f30a4942c4cd089a12aa941c72325031e9c401527fa4861eac2b387830fb149f614c8c28a4d31e7c4ac926912ad49e616982d100ed49a648a88bf1272149c33985550fb949562ee92439896489c92a924324aa312c9138c5924d249e293dc5a7088a24ba93ccc37189615d48b55269a44e479463087f112aa45144ac89150f3237443d592691882115c3c191310fb241cc33983f5127149de3919180a453169c91452758f0627e44fa8399074a306412883c3078a0e1c168876b236549ae1d992638e46202292acc4b010249ac61b926318be15ec2ad926f24aa496e3c486f924b5495608c857b186e312c62f855b1e36489c62085eb09da1e2437c87e90b46495461484450b0e45cc47c8603030e0ecc81d5273829a3cfa937cc5f18b2314c353867720c9498e93580810f0649bc92c8c290b6e1fa437186f924c6314a938c2e7070549be86a85eaa4db16d4830526b9896489c62c85e90bc6318462087f112aa45149349255124230a2934d22724cf2484932cc290c9b1bfc3265263986e312c2ba855709ca16ac3ee867307ca1df4930c63724bf144492ec8d31215496e2db87e8a4b31bfc2d987e8a4af1ebc868525598be3104625857d0abe1694929c5bf20c1020604085c1244e312c927d24f24a331842ea85d3186e45568aa8c40a49f489c62585c123ae49043b48c37249317449228c40a44f17042e685cb2223)))) (q (q (ReplayFast.packedGroup 6 0x4ab446c87eaa64f1e4c8dc53258f161faa991c5bf18dd4c861d0931f8486253a8cbc17d232d4c7612486e0a63705341c05319829a31ba98bc1cd06294c561f2863aa6270774198522585ea48948805311896e12ba987c72110114c360fc825ca6174564370488d911a1d72984d22507194c1e266844d21f71c7487d53058d86161a95dc4e725754c0e2738588a5631d4c3cb8ba525623292980cc910ab6329297fc7a90ce14bf638692e512ae431297dc7a925dd4b661d792d8a5f31eac97752f78f3a1e5c6a152f58f4e4bba979c11125e3156429452bf85da4afa977c78706d61f62976c2f5071923ce0a690150b121b0447952eb83ba192a974c79d11de451c8dc895b0d764312973c913240d222e445834aa5cb18943d091b8a5c71eac3c3836b05ea4894196816707194b8617a8388a5bf19cc33552dd873a0bb496dc14d07061b244a852d984a2440296bc35925ab23dc3e052bb829a0bb495d52d381461c0c968c249059a0a1a967c11b22c203cc1c452cd85da0972965c07500e215f2964c1f91f8d4b1e3d392c58e422012961d0710a514b0608887a322bb13948ae52bf85ca2f2a95ec111232d4aee80a85890d8a492a54dc78715354ae608887a30aae465a95bc1110f46465a95ac2ed06f94ace09c8118a563090c80a52af845a083a46cc6cd0da62362956c75f0eca44cc40252ab8e46094446c529180d6138278cc2f5065939ee78c81851cf549f609a8114a4d320e440f522783ba1bf432851a780d615f288ac451254d43de38087e8a0e709341c3501185ea1dca6e7c8cf11ee46e428a83070f8130de21482270b5b469c26340b5828e45f2040c08120224a1c63080b520e61d7c3b185ad0ba617546208c370e3a115c88a84130a92184c25545ada0e61d8c05a90111b9e31042d68c290f1216bc629859907ca116c9344dcfa022373c83980b501024a1c630878318be489c93e5073810240449438c6120e602d480890f7188216e42d78c290fd21b4437c859918a613dc1f2926987e2412a87bd0f718be40446e780b501024a1c63085b91852489e3c887e109ce1de449088ef228e46e44ad82e324d21fe22d6c4510b5941ce2e985d5188241cc61b50f7a19202d604090111896489c05a875f0ec643dc620878318be157c831871d08ae15cc2cc84130b6619a425a84ab087e033c27050fb882612aa87bc775244e1e0c62f878918a6139c2d2855f20ce251487d40b59896489c8089291016941ce3d89072816b310404090110e3a312c913928718c2169483380b518be1de42af90630b7e15cc61484130f621114334867321ed02d662592272022169483380810e3a1ea42df8c29124223c48e480b522621f5433481450862104c2ba40b58d2a02d43758c52a0e7115c31684f1082641cc2a4529d87ae0faa943c7ad0e36200a808c5c120221dd494385d90bba310461b84ed0f06317c2ac929ca50f0204808875f0e3a170462587830f12317c629855f255631843c892ad0bc630dc2b992870b4616ac0d28c28a50f4a1c83085b318514ab604090110f061e2462992ab1896317c2af87750ebe1c742e08c410bd6139c2d28945082630a43348671045e16fc358843f20c14aae6258c5f0abe17042f485e7186e15cc6208cf70b4a494c61452a9875e490a808d28d20214a9e38180a309194a3e3c091b8a1ef1e443de8941127e25248a290771036162c3fc81810c05404662580810e3a43dc2f185e7186e31842ab90110ae6496461485ab0b6e41828add15b0a5140466258c370aae1e6c2e087a924b230a42d59287202143de62580810e3a170462085a509ce43dc63085eb08261ec43348673251e317c3c8855f0ef21ef44a0893f228a4a4e83b85870d7e1fd2947c0810e3a312c62090f70bd61ec420986690ce6170434a8c530efa48d4614892107ca1bac47891c90c6d43de2e085e921ee30da293c3f50a4d02d63398695016a314a945c6730fa94a1e1f286eb25071df4272851111a2232c8e488c70c6e149c33983f50cd149be8a38588a4d30e641d283ad1832490c5ad51538cd219bc366871f2296454c10452558e3e19a2926c15b20d5454e0df864aa23f1bac2ab877d09ca16ac888c3e50a2211a4841c81711a141c646e885899ef1ddc2768559128916e62dc928a98b310fc33446a38e361eb43388669045e1ac22b7c22f0411020604086a320e2444422b856f18b230dc2ea8c6123ae1da48a94c5980e6420c20385650cb2152a2b7d0712222115c04084d30d4601d462c8cf7186e15bc62f855920c610c421f9053095641a43928657041e3f3a2b7d0712222020426986a30ade447a920c50b1d9d447e2d88618a2231a8c620911120e231043518c5919ee30dc8648c5f249a495488f4cf7a0e21a8c0408c59248233dc9418c60a4cb45142c351118ba2174c888525589da020483884d30d461c848eb875f249e134c2aa8431087e12ac2269286a49f06d430f50718d46312c913924f18be41c49348c36a0e31a8c92a9070a49f41c462592270d464a4a838cc4b244e1a8c62c8c41249e41c43f88c61248249ba838d227249a1be4838524f9882312c91386a3010231648f28cf718c230dc93287f099ef01cc3d5856b080e33da838d22718b2317c3c9895712aa493c47b914520e134ce45480588d4702040398c590b821a8c61b81191a66) (ReplayFast.packedGroup 6 0xccc72f83110c6a270a327c0411cc6010c73a8d590c9e04e429d8431022e00949d78667082950c622b84b08c9f010473180431cea356432785410a8e1dcc9d781c7286208340388114a863010c2098e749487214441c81028c9f010473180431cea193c3338d59275e046a327ce7d0082398c0218e7523d639cca1890dd21ce397c3278e850c6a290c2ac8a92a863439ca1881370fb950c608b90e700461f74a17c22d041950b633186670fa9441e0999106a85706fc0ef5429845608e433754278ed61d9485383d322a5509617d8255070d508e338856f0cd150863288235214d507e37d83e90ca14f0e38182889fbb1ddc9e14f9b81b2036c1e34e119c223e6c1348fdca83b034c06d848aa0d7056c2da906a84071dc410146a98dbe095412b86a8a5ab4b544ab51638762458aa0dc3e527c9506616d8742a82f1e74889541588a21662a09c23303cd48963d89224a8231c4c34c8740a81f1bcc9924749927e1f023a3c7490d9a1d1aa06c7830ff5502e09a8116a813104c99694010aa619c4448822f280f008c1045405a7ea1cb2a01c1370231080e2d0845d0405470e8e1852ca803104c3d88548a3e31e6c8f848539046214a920c6810f7943be31690eea097412c9209062a7ff467c4ae9112a7fb4f0431c53fba7821ef2359c3590d654fe688986c106f50c5e43f88f723720c5c280c5010f814fde3df93f591ee24a21bcc6c506f224c29f9c469096e1d029f8c71523014fbe3dd8510a7db246442b53eb8bc24a1a94ed29d07d60f4c2a453e9a39223c29f3d3e308dd4f9631b846927c7230448550af87e610e485753e1860e20a29efc23503cd4f7621c83f2a7b70b9441453d987be11a29ebc14d02223b7a9eac7090dce4f4e25d872ca7a309041bd53cf837e08229e6c7090f221a049db9112a14b0eac852525192b2255c8e488f70c721efc0e59250a7971dac19553bba77625629e4c901124d4d969b28956a78f1a0431c93c5a7821efa9e1c6810c6d4f064808940a77f0be4082832ca77b19d431b53bb920e1cba9dcd1290fe94bae37e92eaa76f44a439653b586ee349a9d8d3b111214ece27080cf09694ec607980f50f9b1f343e48772a75f03d40798772915720b445583faa5ff1b3436b848a89231aac97f86b0891312443688488a75b121423b86e0a7570bec12a838ca753040c1b08895107d4e9e37e864aa74b231426253a3826e08b41b850ed87de0fac37d90eca7430c8c08444b38f1a1942256c4ad0965202e38d880a915322a4419539f8d5e01c42bd539d81b613829cdc06b0af5480e9019064a22b16d488a53998abe155c5885397883e208a9cac6d10dbe0a129c9c70127231e2c3f4538f826603a408a538d843e00bc01f812310494e2e11d843f0fa61ac29c4c44d09194e1e29a8574a6cf03249b353858c860fba9c1c25b03c14e0607b8772a6ff070c0f1537d8c2615d202ac64103c5014602a805100ae073c430883f10624dee081800701314de64308830a6ef21744168098a6eb11e41f5537387a647ac34a83ee815b01e405653719056026a9b7c7510eb24db6889909506f54dae11881e2a69345649a451a38072468a9b4c64307e54d9e04180a4a6cb23dc3df53638aae348a359c7770f221efc4a3893f239241dc31b86b322254d863f187e11a394d7e3e0935d905224fa9adc4271b754d662da85ea92271e648a8891312714d5e121829aa3d710b48f5535591ee255a9a9c1b9039d4d4613d81e0a35b33d48d68cec8a5316dc294534fa2e242a4302534d849a4c649a5c76507194cd62728828a5c704d408c4845820620e442245298a524ab468d85bd0bd64b8c481907726694b8e2df8cbf219a34341f286eb0efa18dc31d867325c6346433b932d1a254b8e8668d0d14ce298c3c192e326322fbc0e68b1aa6931c7437053478f160bd43f593458da60e329a1c22110494d0627292f2a67f0e241c5876b0db2201299ec6eb26294cee222846ea6731e443fc52ab92b64ca21dac3b525554cde0788116a6671d4c35f8586a5170b941a647e78aaa4a2a294c5290fcd4aee47a9147233e256c95d47e78b7a1f9a98cc7010fd51f9e99985a30fce16fc273892126321622997c781265d4cd69948080a66716f499950ab8e2242aa999c7e7010243342d193330f3a16fc99a90c512ae255499b93250fd61dd427387e30b0e1b0c22291b905ca2f6299bc6d309ce1f8c2c48587028e1b0c222838d19a20b8c3be8930a66b1afc2738586a66724842df8cdea65b1c743d884130cd11f9e3f38080a64710fc35847e7a19a451c4ad88f1239215fc2f593230dc61bfc3f3932926594cc60e6877f0c714cbe3be8bfea65b34bc66f8d3909ce1df44a283e50aaa157c31b8d430ce64cae3d587d4a64743348a3895b11de4c943f587750f064bdc9919329875623fa991c7e31a72302c273862326030b948dc52bf875a1fe295dc3a522e22b163fc86c10eaa0e0a294c0810b464ab429485e90bc22b14958c14d26052b1663e8c9124f64c8a294d2ad0fc6168c47a919f0a520e74176814d1246253c12090cd158a4354868875f0f5e1fac37f8701160a2c3c5958cf7166d2b163f18ac50e021fac3ba878325624aea294c8ef117e222495685e90bc21c8463e81110f4613b4294855526021e9c3c187d925ea20141a992bf07320d32956c3b111b3)) (q (ReplayFast.packedGroup 6 0x1c6ca8d54178e12505aa8fc6f30fdd53de21a94f6a363011c8d854e5846e5392a3bc12928ed51f6212947ca8b30854a2c42d98dee0b629b9c43926e514a62e08528aa17173499452498f2649220dec6290379209e314882687a3189c1e852a38df64a8aa45c1392a15078e11a81e29e0b10f47824055846a0152229c1432915028622980a0a90708cca41548d82665232a55c23b295552a611794a8a6a708549a94fdd8dca3f729d0c13d274102b605b80aca6a308c49a852458bb2491249cc7991271248e3f28922921f0f5c487537981924de29e7c229279d0c9e01e8326939b10b44e6551d886e50d2405c7ad1015489e3c69226a1eb00dc87a53ff873e4ffc890551b8f5a508a83fc62520fe4542733c1850312399aa7ac2f929e9507e8a1908702a60e32951c5bf2545093e3c681dd1256507c127824b00520be40828330aa331e243fd551791420e02a8ac43f0af9463e11b918eaa271c7c33655118462077aa87c43d0e7e543611c86b0aa1714f408b55099262221c1a554c987d653241f75507884e031c4095505887615e2337c7b10cdd22a601f81251045015e02b804f013e22a41f355038e4a12ba9b4c43926d1078e32181e2aa03089ca7fc131104553f6066879ea9f720aca6554f98d9a1b6414254f78072035423d807700360fb2a69c0d529a5430e11c90c28127024c04886e0a43b03642704f058e7e487271bcf05031a38daa7ac2f7005153ce38b844d0dea1b828d8c135236153c617b82f922b153be2df9390a1e347fc878815702a62062a76c6f5089a4844a75c2a529d30334046493d8a961eac49e8548a9cf1c8c40187670dc153961198282a73701bc9cd54e38e160a6aa70c6250e0e246aa6fc7ed0fde1e0c3c5810aa9bb41cc38087650fd141d6880878b20e94296852884f29b7257486253bd8dca4ef2a6cd18d2152181a15ec2d505790286050824f0129535e41288e50ac553561f5949f07aa12aaa5ec0c12979534e23d80a4a9a311ec1f554cfa8661a329c0c0f92701532e03c94caa99b1eac2be54cb816e026aa64c6fb0c9509e613c86e0a98f0f34a4954c5886201daa61c71f0dc153063e587d101d952fe0218852a97b01ec04d8833906652ee46484c4a97322e402c54b788be026aa5ac431028614d43078574a96720b404d94b188be0faaa57c07b018246fca4d428b8c2a050c2be428385061b4c14554ad91660fea428d37b10a1290e2ff8a43035952ae0a287d306e152a6331820ca94f0f341fd54a588720fbaa51c433082952860a287d3087e15e2a4fc3d3085a0faaa4ec4370ae9526e060846301355266232809aa92f01ec04d54958f5e17a4403549388360feaa48c6a10de21d0aa47c851035952360748116a91710ec30b857aa72f010c9cb54898022005c03b5487801e005403b537b90564deaa42c3d507d9520e18e81e2a90308ec356432582120c7c1928772a8ff1c743354089899a15ca043c08701121b82a3dc53928f54e1621c9384a85708a4a15547d879a195c1fe547b82724cdaa3cc03301a201da250c49509421b829bcc72501050ac61eb83f0854b0a9415886e0813b02749bc9352a8ef038c18881028c8319041995475827214e408b5473904222541b0547180e201d41f78025021151be01381e28a7f14fc07a8116a8db03c444850bf80de42fa105c20b28d7007c05948b5842a06e40e84003916a209400183faa187036c8615375886a4dd2a34c78b0f12078aa33c63912032404488546581162062a31cd6d0bfe35aaa30c5ff1b25517e380945d8ec21faaa2dc4630182027a8ecc30f0252040a452c82f114935f633a8cd89aeb35d48ec8d7ca8b30c4c9a950f3a1e60832a2bc0c90107020c0595455806e00cc1445453817a514603d80989aeb088410d8d74a35706e48d5544f817a03146a6544d9046207c416937b90724deaa25c48107e151261919442a88f36ec2ff8dc2a7eb4fd43974d5d9abe17fc6ae5445828a10c42be53cd8dca4f32a21c62b0c62464aa20d43f1a3e1a04693543f8cee19ec690543d912e21f2a1dc43f0d5936fea1d85ff0bfa36faa1dcdb90bf636daa1cc6c90b19498637583e524c150de2e184ed0b1150d6315862f07dd50ce4568820a747371c6de85ff1ae521ee23c843507d90b6616c823b0e850b1e43d82c6a5d710c43ea51938466078a873c77f0c6a0c521bec8f5233e0df2549c15902aa00a253ac7090f22444a4e1c78d25d5199e2e785c518ed193e63a85c919010c9e01f83271c81191e09c853b0c7f10c42bc43278c9e010c73a86670a7639f44e183271c5e29d4739907907a627343c6863f0c8e3a1253ac3271c5e010c73a86670a761e1e2858e7c864f270c0218e750cce14ec73e864f0082398c8838327064a1e1c3c68e5f1cd227347398a751d0a08bc8c94a758f7618d454949cd87a60fba4e1c0431cea199c29d8e7d0a863a0c32780411cc6102c219842f085a43747428e791ce6397c2f986350a16141c7178e7f220e05b43c6861f14e9199e33380730231199e3338e7d008639d40208e6321ce3a1408d864f004a03a471794330c8e1e341f789c28c8f193c0208e63274639a43dd89cd0a160c447398e5f0c8e0fbaa19c0431cea41e44e1c50b1ce5199e0218e750082398c8738e850c9e04e421881170af203a43c390790fa21e147178e731cd2) (q (ReplayFast.packedGroup 6 0x1c4488956099eda3c6c0be8f3eac0f1a047ee85070f7958165608b8f039a1bb431d5603ac06323a9fcc89b12ae4fe2b01d1512ae625529b7c6c526dd5806aa08954abff39b40c68f60abfb1c648bd55fba04e40842858ebeaa631c64a9855f9886e15f2afbc4330a9553b6a76920aabeb056c69f55f38e4645eaaf8c2e7176557be0ad92e0abdb1ebc2f28806abd73db473e81851e3557a62f391d6abcf170494355e5978a3d7c60a55e38ce64732af0c5e52301577e8158e6d033e3c1aad8d5b1126157764509302a4931de49f79248abb7133c226848aabb310d41f955d7829a3bfaaeac41128452cc659586771661574eaa8848eaa8b1de45e28c8d182a4f0c17286230f2e55129edc79727b5574638d8668ab9f1e54a2fd35d22454c76380945f2639573621b83f291fb241c47e55cb829a55c2ae4c2c10e69571e2d5855f0ef2561434095c123921d4c4a387bcab8b43f42b955c3807200dc32841db8c56076a259d3d91a05076e80882f509e64c24259815703b6488aae0c77907ca497cac255bf8582072c1c747578eae2482adec72f27b319cc9964a5d8ce64f623e3c779119e23dc3e387c10ce61d4c52e90a6928b139c4a255bbab7616ac2d48c80ab7731a42d28c66aadb1394ab652f189ca4bc2adcc13d02114fbe8db83e527dd4c9e3129326ab6f1564adad1232b6756ac28844dd891a137424755b18d8a1d641bd55af8c6a0f9aad6c429104556ae33983df214d56561f29594ab531ef427f8fdcab4f01240258670862f1e5c1728316ab4b2c7468a95a383f224b2ad0c18302fe161c364829a8cb71c1c33d87930cb5567e0718102ab3b00b40188518ab3719ec3c987be96d72d8c9968b6aab334cb46675597804a009c8f4525da4ba18eaaabc77d0dce555c8db55958a324cecac9c0fd012e05ca394c3e50efa188c22285a90dce472440b8919236e1ca42345591a9c22492ac7c0fd0a294f8e9f1933aab1b188caa2558b8a22234c42c558989ca561e9ae927ea67716a499d51238ef2448a93fc77924fd55ce3bc9572ab0b0f947ee55838dfe53ba891c7952245560603980710d6155fe1f293e71fb955f63bc83e51fba497428c557b9fba4f269e4872caaf3025c07e8178aa2f545c77f5577913616349fac6c32371489e273814d2ad23bfa89fc297227e196a733c6e50d024fd49e1424fa44e399c127824b293e508aabad10b120e0a5c39781e925bd55ce31287932a8121864308810aae3139c38582430fca1b9c77f8e6b0ea21d64ab4556f8e361eb4335556d8ab21452ab5c0eb021155a63f288ef11ea46e48cf86c507050c5e3bc8316a62710dc1f54eff8b52556a733c24f2625197e7338eff0cbd559e3f2814d1cd716a42228e6aaacb1c2c8934e5b9ee2396c0cf8eecaaa31b4436f8288a62718ac37e92272aa24c4aaa1d54302b9558e01b8033050555860ae80eb02f512ce25993010c954bc63ca92f089bb13741f75313a44e270c980c43907d54a7e012815c8f1b1e34989512787ca5562800c5a92aa53d7e3cb93009dd31894ab04ee581a60292735d1272ab5395e774819f1cad394e7298ee5033e3d7a733c65f0a1214348004e379c6e06240c28e6a8d531aa47334eff9d5a141c7584e679eb63b8c0cf8e508d53399c77f818d1c6916860fc929e84071aa4101838c89071da42d0447588ea120c370556183f25422aafc9070e65554e3be83e52aa6556e273955aa4970b94925555da392205c91c53c78dca4f1aaadc4450b19556637286812aae3f72aa6c5a92a99555e9e4872eaaab20a44815553a7d218eaaa8c3d50dc1553e21b83eeaa9b1df4372868109ce0f94222863727d21632aa5c70b0e5d55263d4866aaa8f05ec069921ea7b34f6485354bba976016293fc79524fd533e21494cea54304fc0844411809610440144c5980ea15e231fc5790c7e3162804c2e52a81400e46a89249d671b6436e86df2541197e8048eb30a16400a1ecc7710ed6509c32195470cbe0f6488b5547a8461b5c1ee50ffa1fe22442a95421a8421abc853529f8f261c1c33d865b253e1efaaa2d5411281550e01084faaa831f8c2738930a4cb1944a1081dea3e347c427685cf24ca25529e5c2db0dee1d122cdcfa704da386227bc75f279504cea01811902660cb222ec5df24ed116e22d8a930b36167427c845d0051116e27b845b0b3154fe381848ea1a70bd48ff44df89be434aa9ec6812a774d9453a520183f24804a9155398de64744a9bc75f0fd554d638486e514ea1a049dd488b83f2222ca99c677240d54c612486f70dc14f0e3bf86812a014dae38193c326d60a1aa97c7ef0fda1b343af8804aa5b16bc2ed91858fde1b448c253f7a7ee1cbaa90c3912a4154ae376877f0d0254049e09330aa531a04a9354678dca19d4a339522aa4f0ea4a809525a6aa29d2a91c675240d4f46173839127a15486173824106f6227444d886d10fe1dfc0e69217062a0b041a983c2aa030d643cb87bea69318b49a4507f8fc241fa9ffc76520e5027610a809c864b04f419240038086000a9d4c12927514bce3d192f2a5d31f8497452fd8fc24bf2844c445211141ee3f2907aa14b1e749ff46c788565402333c5d52149193e333864e86f31b1c1bc539f887e4e7a9b7c6bb26dd4d063d1934091e7174c47949458efa2512221c0730885254e1148952aa37) (ReplayFast.packedGroup 6 0x1de4b3f93ee866f1de460a8797066e1fcc48f8c8f0a2e324433d893918ee15645078a1124d620245b386cd240e4c9448a9679128e0d643e14a1189ca189460a87970ef217042f392f31902236c46b89152a820d0c32d4a0f8ef230543cb8337123e323c28b8c910cf624e463b85590f6a15cc93390389273247c64786250fe657b43d78c8121a220145b386cd240e4c9448890092cf1145ea9c8337982a32541d58c950fc230543cb8a11141e1de497e8c9114ea1c244ac895712aa245448388f70a2e14747e28c8f0c4a19ecacd865b12721ef41ae835b066e55fcaa091b9191a320427492a50b6631a4373872f0e5a541c45994929f8b5a5c7e28c80a24732042d195bb0dfe53bc95295449f8b139c3848a750fc230543cb87790ba658746348fc52afe583464685a325493f164ab89538eb2560caf2451791ee30543cb87790f6a15cc63b84e50ab249fcb4191231b560d4c19b82e30ce61a04af28fc5191a1e2c37c89c30c96145c07e8952ad2f29d44ab88bf182a5a54b458c76ad2b17549a052fd992a1bcc99292fd1902139c60a8bc505ca0d643f087970ef2174c974969505820b5416d8b6715de1c4495f823f12b2255c88588892bca0a6c1a686c30322163ab4ac5d309ce4ba4490920b18d14bf660a87792d2a323c3799325178a0b94b128c7709ca175497e5695982a1bcc9928bc505ca0d643f087970ef21ed4389968b0ae631dc27285591b5624c4a84894103d21f0c339866b2d271d7c3fd561b982a0b941ac87970ef24f6ca84890303d2586c8e6569187563052b47c80d2a0d5a369ed8748ac971bc4b2556838ef25a0ab45c4f10bc6500484e5689a1ba0ae2b43c163207950e6a1c83829b3b4fe46ce8316ab53170486053fb8ef21a04ad445038a063f7634093fb1fb95a1688086d326495a0e27285591b5646e2944c77925115a0684a8382a8031ec4209940128da154ab3fc5d3218159f60fc865aa1830e7417687e509ce0534ab4858f0d921b0c860894eaad30e74176814d2ad159ee3c8918cacf32f149568bfaacef1bb4365567585aa482ab06c7e30fea255cb068954ab9f1de427295ceace7477490b55b789ca56daad5c8f7119e1de428d95ab0f7956d641488cb127e56d2b38c1470b821672b37c3ad222550f61738241039a0e04a1e831aacdb0e949e8518b85aa462a28bc55909ca1de446788f72cda145a9b6c3a30e22090c9b6566dab56448ab35c6810dca1c244ac8305120e2b445a282c50e5d0c1634086e50f221de41825669858a54d2b33c6811902599c6349585239242844a3912318ed599e34086e50e121e443bc95830dfe2f143f48763282a17043fa830592b2255cabf91c911ee18e418287be971f2e3cb32c7112cc7174c8965661a54a547c690565f9a0a5464680565d8d021e443bc8a752a7a54d49e6895912ae55fc11180c7239223dc1738fdd2b0a1ef4211813106c2224cb2dc8b7098916063f093ed2372160489c56598b5258621afc39106bd425e3628383028e425ab2bc2e70b6e4a9438487910dfe34fc3f481470ec650542e087f512aa55fc44c83a507064f441218b2125a62e3ab2ac2e70b6e547c37f84511a7e1fa40a387630b320e942e087f912aa22649e883831646090c9698b92ac7f1ba43738afeab2746e44778586aaff1a0431187910fc21de44ac8957239223dcad491b8aa4329d44ab88f712b2241c3848791078258fc1a98d0327b254eaa72c3a514e951a63759315236e072c33994f90e854fbe8668d010de64c945f4951f0ff60e94a908b1505b659241e1816f29ca24dc85b824b28d1492631187910fc21de44988857105225048e488cb236e4fbc924867324fe340c9968ce286f71f84312870d27d90d7e17382410f221f8431186ed039a215c3ae91c910da220c8cf9331242e09cc18a837b0d121a1c05f835f07460b22a2fc7950ef2517aabec6e7088a139caa6957d2afe051cac9555987ca0b14aac56538f161e245fd8d250dda07348b490b5199a168caa95651912e240ab27c6f3264a43343f78bfb1a4a168c2db85bf1a1233340a686eb2aa6072c0e68b2705b659240b78282a8bf188c340945ea7eb05343f293212ad2226c9fa858eac9b255444c93d0ac971a4c3a1564985b60f1ab23c6772245591627396188b6b16d485054158b6a5052b21c3e907b90a1e37b8286ac83168c850465d8e1a197281bc7b50ae6338c2ac8ce31a1217ac2ea83a5206d44268849112ac7f19ecacd85770e5d58f66628681199158ee0a68c76ac73035c11582e0ac6f341432d8d02ac6b056c8ff563392ae23fab18d027205a1eec7fe562f8b6e4e4ab16c7890c9517962f293f0ac571ebc3b9562995122a1401456278fda1d8c3b2815b0b6e0e3436f859e866300dc01a8330ac4b16dc850562386a60f943bc88b1119e4c548db81cb0f760ca407e851aac43104c3d8871d2845587e2099422ac3b491c3fc53098f624c224f9c5d124fe27cc490512da25a2482b0dc6730d2646dc64653e78d264cb29cac6eb07ca1bcc38c82cf263a09242209395050e072c04b93e7262958660a685d325761622b0bc5d519c5584e37583e5088a1c5437991870b82248447891c9102e584c8db5615a7ba0fcc21a8740ac2719cc9f95611a28e2482b07cecb20c2142c824560da3724c168a29304ab631f9444c95b0ac17))))) (q (q (q (ReplayFast.packedGroup 6 0x2f54b328b44829305242738911001a50943cb87790f6a21442c085a30b7e295c618908f07160e2411e86d904ae0b8c3b582fd1b520ea44ce8b7517262b0422286ef0e1247c41bd8b812baa2e426d4c00d0ef21e5c618838905c6139c3cb877914a61c44693c5d32c1930c6273814712720b944034a57922205242c085a3001a139c3bc917d2552051c17188078ba6201a49ccbf717aa1c24b3145818f6a003442884e70fc21e5c3bc94dd21264a940a383ab0ba61fe44ab8955228a16242c786c90d6e1afc36185811ebe0b8c5fb8bf5248659aa428d42505b21feca8f90cd0eca07941c4816302d2059c1d58f631c323b0c80d8fa7024e02f40d6859b062621420a4c911001a1e5c3bc81491272295c2db8be91a0a0d646188b85049e54a4a9385a112ae34043398d0311ee1e2437c84fd24fe1ec46714c3194b22954a12879722fa4aa40ab815300520eaca9e953b1a0219cc33d86f9284e340a52bd4dd21264a940ad8d0117d23414a958b14927357d42df8be91a0a53749528b152a5634020a4c911001a1c9c37987fb2a3e36acb2f9167219a1d942d18be91972052417289392491244600694250f2e1de43c595ef25b241d417a91012b064b843fd83310b4644cc12b814702a6059c1d58f1921660d4c9e7891109ce294c1278955228a174c2c44a5396ea174cb0e491187561e5c52c8b851a0a00a4a9d85a10ce6340c207866c91ab0b6c8bb4807a5d2162228bc40d07b90cde2be854e849f0ea4b054149a84a1e5c921838707121b6412b815b02a6342452a8d01170a0eac388911312b22454a998d030f625752006c24f0ef20cdc0068c4f123e31243c98149187a139c4038c310ab2145c6258a532a5e433461185a32b82311a403c7af21a2201c4028b570b821b341d093f5264a57c20a4c24f001a052462748098ab21de4ada424fa19a093a27ed0a7293e454a127c33705da1e5c00685170ef21ed412788090ae623546928d2119da247c2ac86a71a3e50fcab990391222250427e865a91ab202412784e7066e0bb43cb800d0a2e1f943bc86232a8220a44888941120618a448f88d514a716fca9748d58f6a1a9c2b987970ef2349c3409585195a331c2ac865b09fa40e2314c4e705da1de43f287970c4620a44819541128218a2404c24f0f2e003419b8779101234943d795a9100d202612784e7066e0bb43bc87e50f2e188c41489032a8225040068517292a18a66979585199a560c9e18bfa89fb0cec3e1424f866e0bb43cb800d0a2e1f943bc824f09fa3424680891f2a5e188c68185bf1972561448188d5105254cc49c9257170913f619b839d09f9189e272945e89fb00342db952f1a4a0cdc17687970fca1de4b12880906f233cc66684e509675554ac243798b6e0692127cd2f1a0a05262db952e801b0cdc1d285170292312c38484fd187a139c4f289e90f220cdc3f287792cba29d4623895912aa4a948a285a30b7e308c373955b088a0de40a7815120fe47c448c8c49001a30c20f8c24f162905260a49097254a1e2437c95c3066e0e7c8178a7512b2245427e87f30ef2100458a903703e22e14127967d1a05093e5c28a590f621c74996824f0ce6549c5f444018f221de4b3f41f18b7e2c5465c82cd04921b9c85b816f2a41052e3748b85058a56f20a4d02f0e120cdc374839f14ea2564483910b09fa1e443f987792cfe052481b8b85125a0b140fc84b30e5d05268178709066e09044a686e9212e1be4315839f14ea255c47b88bf12b2241c48a895505da13f43c887f30a2e1f943bc967f2d2a05240a58a5714a640dc20096371a064b9433d959b03e207dc274872d0e5e1ef41ae968e8803294c52b907d001b189c314800d1172189c3298413080236a283ec7b10e3e1ba412089070fca41f422086e1265a104c33986710e5a0acc9885097866e0bb4817839f14ea55fc27e87910ef259fc680502f8a2e1de419b879109fa59fc6824d9dac9a29d227ec4fd1b3a496c623500988a216cc8c192589b3b145c27e8c4b066e5394337c6810dca1e443bc957f060a0b8c5d9878b24a113f692d84fc862f0d641cf82ed0f221f949fc936f062d13f69798359066e0e7c28b8779297213f49f7895912ae472447b8d27060a566c68f44fd8b6e145c19b82ed073e4bcc6ce839120121c043f4876329720d643c887e50ef253e453a83052a76255c4aa8673111223dc44c834b24fe1f0484b81e919da46e433784ff09fa527c81754f986b20bb43c887e50ef23484311968b2b1233ba6cec359073e0bb43c887e51b3952e63c896572ca94bce92d92f2a5fb52e4a4952f3866e0e7c176851725e64bf2693cd2119924a2469354ef8f160e7c17687910b6e58bc3f490090da2090493353ef94ea454469352fd97ee3f145fa52f3866e0e7c176851725e658bc80452f38f160cdc1cf82ed0f221f943bc82410b6e1fa4368926709c613c4404875d1262467c4aa83832ce223aa933c39f05da16642cf85c1028e5a043fc500996462c847e2d57f14e9145ea9c85172c9e0cda28bc7b505b21bcc9928727066e1de46d5851713d227945d98ae1187a139c1af90cd188d145e19b85171b5716dca8f4c778482429216cc6f3264a0b6c1e383c302820dc411994f905b1284612083912149283e16d94689273139c2728ce290131ed42b986231b56156467645178f22) (ReplayFast.packedGroup 6 0xd4c16083c893cb188c1f2958a8d671774983466f87562e421bcd58527824f0a1afc5b1214100360a5800d07321de41bc8c3d219a311c3119169184616a4375835f189e4ab41d98c1516ae090c0a695672ae21c3c6258c490f5a584a1afc14b22d2308c8668c4706f230f427387e313ca27a400687790f2219bc62586f3264a2ecc52a8c1505ce0d7c3598ae094ab0ebc5a243798296295462790cd188e0de4611800d07662d5c6d48dab15c2312c162956494ab052c8668c470cde36ac625466f829600341cc866f14e9294e3bc95b6944f0d6494544b38ef2188c259493982223c5a428c8f70ef2188c9fd91b883e31ec427e41db85da0e0a0a5c00d03e20ec40a58ac1001a07c41d8814b15122a144f98d0903b634bc8b48ccd09ce1f8c1b987790c465614aa68903028e4f6c9a3967883b700340f883b102962a2454289f31a12139c3f183af172e0dcc3cb83990ef21bcc3fd951f219a4c943af85bf1a4a59e4666862306b20b949ed86eb07ca2404a8489030c6e34ac0f495e2829707c400683af0f2e052c52a916914a659940ed4581828e1c7483e41db801a0e643cb8a53170a29d44ab88bf12721c4427387791452289c66285d32d2a4a943c486f9195a21442d181db2c1a0b942c04b85acca332249cc62309ce1f843cb8779049e255c7af91b912720b8c3c596650c663324b1e86e524a1294e006839914a529560a581f1001a0ebc3cb86f30ff6547c99287890b4616fc2c08a55171e331252ac2e509ce1f843cb87790c463d7c9ed89571206201c0a3934d14aa0f94127960494ab2dd42e992be900f139c403414b83e200341d78399206e40e484b8a5514b22e146828cb914ea25644ab91c9122a22fcac2967d2d2a34046818ce30f121be40a587b103b60b945f450978b6e589a81cc00d073257d4ac192351a0a2fa43c48a75060a340281bc1f1001a0ebc3cb87790e4e36ac3fd951f2cbe2e143af87630b4616fc65c86eb07ca240468187132072338c81b907da756401281cc5590baa4a0a81bd32d280219cc2e091b724124afa480d53312024a22817c71729d940163d8961e99db1de4b0343d5802e0f525c0c2ed0fc60534ab495772871120e2f38457090657a2577c0f302351ace16d86f70c465554a3446278e26592a0f8c797001a0e643bc862703e20ecc35987e505da43348b4900509ce40bc67691af15de188c34091b92b9e226cb1d8923170140be3fd875f2b52461a802d169219a1e5c6809005197234147338559235e338a802d0cd1a021e5c00687790e2a1bcca8f93250b7e2fa465c961506b20f94810900507220ee458a874328d219cc9e24ceda44e3322577cced12a7174486046b3801a07c41d9862719022d9c3598c910e164334aa28c8d0f16560c98c8c692ab22bba359c627190207c43bc90cd0ff6547c646875f0b4616fcb098c688c530d649af41f18c4e1e5c00683990ef21acc4a982ed206e34243148d25254a16fc817414b801a0e643bc8a551a0a2e143848a752afe25646808915120e59f4681814b03e140de31386b312a61e5c3bc967f05da00341cc8d0514ea55fc8668d0092a71acc3138797001a0e6464a8c911902448c3848a7512ae174c27387e10ef244b4b06895318d11ace3138797001a0e643bc90370fca0bb437987fb2a3e4334992875f0b7e1acc6848d2517f63334273862306b24f6c1f286eb2a12240c31b81e9251219cc8e68d2a8d67189c81b951f0b7e1bcc99287270f2e00343bc83b7239619ccb3f800d0732597c65c8be907ca1aca81bc627001a0e6464a8c810fc21bcc3fd951f09ce4334992875f0b7e32345e28c690c460b94b0d9602a05f489c66646279b52189a733c77907ca3f726d4c5b719df1c043f746278c4e2e4e2db8b238fda1d7caf446279b562e4c3f282ed2c4a2c8c6778cf324b6189c6924cef801a0e6453a957f12ae22fc92d969519d92c8eb1282ed0fca1e5c3bc8d2f164633bc2db84e32d2a598446b862312612c8e6978b2324b653bc5fb8c3187220c5a5c9c57f192a32442db925b2cce32325c8d6950baa22fcb194a578d0255ea208c87f062905262088670801b052452b8c3d001a4ab462785d3029200349568c4f0f22295c61e8b9118961c243fa912d0cde308c9518c4697234ab462787fb22d21d949218c23168b59945ab4a57829200344f589e713e716dc92645a18ef255b21ecc72322f10f5602e8108829300349568148851342cc1b481e08293052452b8bfb05ca0f5400687b505b24ffc38087e90b4634bc847814720e60bf412694250ef2055c0ad923502c605a4b148d09199a55f485b82890fc6139c77f8d25059a23bc1ec93271a550f560a48b2714ae2fec1728359001a1e5c3bc89f30eca1dac3b782fd0ff634bc3749235199a0f545cb870b058a2d141c586d30b42399c9fb8d2b1a4a19cc27e4b45829200340a3815b1a125534560d0cd1a490f560069235199a1fec69794250ef209448be814702ae056cb148d090fc6139c77f954d11de349499386f924ca34ac1ea94c293e705245938a5717f60d6400687970ef2490c1c38389172e1b4c0a3815b1a12594c3fd87e91a5e16fc385963f058a168466693f71a5627cc339932d19e5295eb42800c933b01ac1704911a28a139c2c686c32a8121463cb8b75199232b412787b112b2331c48a967c8b03)) (q (ReplayFast.packedGroup 6 0x72c0e68b1f0146574a18bc14b0abe1de40de879705da1f942d2897b0b7e1ad43c486f914ba19cc8288317128129762d284e7214e0f7c28888d11196205c48388290c4a1aec0f883770d12336a35ac77914ba41444a38941120e550431186b514c125ee273814b0abe1de40de879705da1f949528cef14ca283c1ac839112f61f02532c7792722560c3718a5d20a2251c4a089072a82188c530c6bb1a724f4c66a4a5d8b4a139c2af867314a634e433d932d1a69294e3bc868113ca337a259cb39165e12cc5844a0f9816300c4e1c62326ba489a499c5bd2a3e0e7449949bf963e0e444e149338b7a1de43cb82ed137e33bc50784e72b6225042ee8779037a1e5c17687e512ee0d6449949bf8b7a1de43cb8cef141e56a44df4a0fa54a06f46888b1f03ee270e3f6878b17e526fe2de92a50ef206f43cb82ed0fca139c4bb8359072224cc4bdd58d165d25de4b885bd254a302c60184b322d22f724b8c5bd03f924ce2de87c10aaa4652466c5df27e120c63d88d2a8f8f16f43f7450182ca55421e9c3d307d913ae44c9145241113a638b84ae888f12ec373873288231c243964401903612dc30043fd8e2e4c2a1cbc8b907f90d7622285a712a10c5e8a2889925b9093e36b848e848f1f943888243123107f63c587ec83ef1ddc1768359039a4f441c88411113506f620081fd126606f41cf8a7512ae23dc467879703ee1e2437c92a5246a168c12387790abe294c3de8cab0ce619ec9968cbc848f4a942d186f90f120e7c53a89551132255c47b887f12b2241c40b87090f2e0bb43f286e709761cb439986732c5a429c0e583df08d211c436486c3017e0e0c890826b28a220c4453839706b21dec18c85011ebd07de1cf8a7512ae23dc17681f71f8a1e5c1238779211907de37381f6848f2facac18cba83ef29d44ad881b12b2241c38484bb279a1cb4339867b0abe16ac68582470c0106f649985ed03fa0e7c3f9879705da093c3c486f9254a1fec91a85a314c2299465f91010ef2157c4ab8955119e23dc3e395ab0f7a0d4c1ae835901fa19cc5f7962d214e270c19681cb07be527c58d876b0a22454c12086ef09d213ac9da81030e1a41fc41b8447101a07dc0de424f926607f43cb89770eee26fc2af824f12e22972127c6eb0eee24cc0fe87970abe16ac18b824f12f6255c880424f8de64c94127431787ca1bac3bb879706b20c5c3e089471282472446693150626146a127c45f141e2b3c481939520ee093c5a149bf83fa26fc6188a5d94222fbcac18cbe94231bcc8b4932517a526fe49985ab12ee26fc38687110e0a1afc22f86ed0eee24cc0fe839f0fe61e5c3da82ed0fca0dcc2af8c3107ca279427284e314222c3c3798a5c961f1fcc3cb8a6714c62fbc4bd837719ce1e2c45e89570c5a1ec423488eb0ee612dc2e094f121f52976b0a9325208e2d0c5f68d030d3652ac1458a549423117c376825b0fe6547c4bd837719ce22f49fc87b1265a104c23793dd0ce209b487a8faa937f1bb41208777126607f41cf879722262844852895912ae41dc8e4897b0de60f948db8717227a42f24bdc8f70eee2fbc2af96230f8125de49981fd0f2e343437987790abe4c945f5897186b21f0449f9077220124ce49981fd073e0bb47e290cd1a0216f43f787ed0e021e2c58b8d9d17d524ce0fe800d0b7a547c3f787ed0e021e2c58d8c3117dd1a2e2de951e8d131b9c22284bb14ba1cb22d7c77b2a01091e2e4932d19c9091667393d906ed07f62d7925b048a34fc0a3824703fa052a123c24520121704475895711ee1e5c2db8d3f0b2a11449338241048649643ba95831b5616bc0a5855f0f820d6456a92d31691091692d85af0d12052c0fe81470b6e15441cf8a7512b6206c4ab88f702961e5c3da82ed0fca1de42af8fc50f820d4c1ac82450f1658bc9c893bf0da2167c2ce84e30ee213c48dc95c50656046c6b390f506823612122cbd70b9a2c3a0fec2ed073e29d44aa88990706090412282470d8a4ad4491895711ee22243cb87e50ef2157c7e291b90f7a1f0427584e90d1619ec1ac83971146218c0fe8351007e203c4b8962f137d1a262d78dab0296496c2db8689028e24cc368859f0ec61fb2499c5b721361fa2344c55f0ef216dc1cf879705da1f9483e86d10e0224cc3608241222625ec5828b2b12ee255c96b868892670e7c17687e507062534933889b0d7624ca83ec55f0ef216dc1cf879727221fa43b1907d047a1b043648241222625644ab91c9102e23dc3e0835917fe2f6456a85ab2471489e3bb9240961f16ac25d86008b5f0e7c3cb82ed0fca16bc86691672a3e1fbc3f685c10bae1b4438087630eea23ac93389570d8a09048dc84e5161e3f1458652098b1e1b244a751f5a48e1ff28c2c62721b918662ee8618a3071c049925179892a0aea507d0cd159e2f4c5f58bef0e02283a8b3c5af2309448e2ad8600a203173447550c18dbe0aea83ec45724cd40e637991f4a06f0d2c0f481c89a57104c2a94d038de6472a671c2490575218643081450c35312e25286e0989301b4035837090c3186ca82861c84fb1ec4205854884eb09d413e86e08d13188c3bc895912ae25548e491b9113246dc99e84eb09d20e0c34481bb039e091c4304b8f84d638625c2c3b7078503be1e480ef07892d1607592a095830edcb244a5587920f1416a83b693d3) (q (ReplayFast.packedGroup 6 0x45548b490c918da33dc6505155a2aa323c8b28ca30baa174c63d835f190945968aa8c8f2a5a459464251558b9617348aa51958e4212aa8aad1551945464625586f188621052350c6f10d42524490c86490e8246943eb516f811605728b2c5d122ab46bc63d51539d060614790513d8b6e1fba88cc5c90f364632880c2e50f0224c287dc5c5225942960a18077086210ec256509b928a433464b508d8bd612aa841d0ef054308ac0e282a1041141fe10a91aaa0fb046408a87ab275d41be3c187e89fbb1f4429987729f9b07347d24f5f9fd63aa42858fe49b9f30141f293e29b9711346d1c4cf090d36860a392ec9b33133c38b91909b0b111448c4d69a23250ac3354cfd8efa4c52676c4252b5d339e3be933c8cbb1e6432e4c598dea576a602c77d236d2ff6376933097c3070ca414a658b6e056c1c6876522de41ba52ec77724a1283e3bd8dce8d1301b435845038dda4cc40e691de89671f1c36687ed0ebe200a1bcc7ad2ba107de1208ad883e3051c0b9414b8fca0bb43cb81f114ba0de428183590ab213948b481f70b461de43da84b3029615cc2d285ab1b8a2f4c42b88291b564a948e4893f17b233b45eb45038ab213943bc87b514c912ce1bc81f70b464a94a8f87c70fda1b34380875f0966200c2e0868889670de42ac84e522d229743bc81bd0f2e0bb43f284b3141e0e441ac8da52b0d0de68b481f70b4607c43cb82ed0fca0de40a5855f0b56547c9528cb30a0632ba1bcc1f706f2168c3e387ed0d9a1d7c8e24379837a07c40fb8a5d22d22f842d18cb72a3e4a9467e837919e92f865f38bd10b5216ac5ef952d0019299693f8941126236646e2814518b20dc252ec1f70b4607f2344c55909ca07c43bc879705da1f943444a53899a18724f2c86107891a26088934111ae24c46e292b31ad10c5e43083c883ef1ed40f886890ae6052c2af906103ee0c5c3cb84e509ce16dc2df8cab219a33944f283e50e2a1bccb0a904693cb13942738ce519ce399c655468983ee1394273831703e225c42de87c72a5a40a43808bdf07222c2a293c231079107de29383170d121c540f887790f2e1ed417687e50de636aca8f868b0ff64c942df9539219a052c2b9875f2c2a0e646e29187208e24c42e0894114ba1f040fb835917d5149e0f887b50d1227942b9831703e21de43cb82ed0fca371486689311052235c4a088cb0f821ef428a83590ce603f45298a6517fa2f843d692872ba217042934bfd8cf619dc5ff4be197fa270c6024a6597c6270c5f04a5386a643343c5918306524efc87a8fcd0682046c78d49e58d120c5c3cb82ed0fca0dcc0da87790f8e0a642de86cd0e02372c3f6893110521d7c4a088cb10061f0428a91ef06a603f4aa383c8937f16f49524689862e15542af800d036a16f42f0861a862f06f40f883171b0a36ac3444629a10611ba18bc7b503e227942b9868922d226fc2ac8779037a1e5c17687e50de64c948668dc50c520c5a4f2c68b0d1126fe3bc81bd0f2e0bb43f28cb70de61f1c866814b19ea157c4f249778dfe4e42344c1bd03e21a242728cfd1b0a25dc0a5855f0f6a15cc3cb926d196e399c92d8cf48e6b157c3bc89310e691a263da81f112ee15cc0a586890abe3712404c8f9246d1a263f282ed0f2e06f40f8897702961a242af87b50ae6573c4df8a5320c21de48dc88ef0b6e29943c486f91011299666a927b1a2126fe4bb814b0abe1ed40f8857324a51a2667e87790abe270c67a925b17021e2437c8ceb246a22f44948a65196e1aec3444977937e25dc271924492ef0a644df81bd0f2e0bb44bb4d71873a0e0a4bbc5b10fca496c3e389770e0235c48144d9f85da0e740be83829b0b139c2728cea937f06f43cb82ed0fca1f1c2de8cef22d21be481489bf09ce25dc6b8c391096534ae37c95c2997b19dc94493c120a130c603791a683e358940f84a618e0e19ec5304a118ce6340a200c6f9264907de2af877907ca45a43cb8a1106b207dc3e08afd129210049e545038ef2140c4e141f1a35e07c25c0c6f90f12157c3bc88cf11ee1ad2587c3df0ce64552532c55f09ce1de4aa0873494c350148284a5d8ef21e5c27385a512f70e745c0493385da479a236c14d2a2d07c60de89330296157c0f8897b08da547c2df90cd204e330c68883e52b9a40824bdc1f10de624cc0a5855f0ef206f43cb846d2a3e16fc8669325198634445f9835907221f0458f894705b64724a34446daa3e16fca8c846c8e6b20a44a088cb0d6b56cc828446d8b4a139c379855f0ef206f43cb82ed0fca4c9418b83590f822504aa095730c4637146cc8d3529564cb218bcc0313ca2f720f8c9330296157c0de8797062e11b468d897b0b7e330c3738e67097634443c486f903e241444a38941120e226439686c122c911b60a5855f0ef206f43cb87b505da1f9427385a508da16fc35a87890df22974339905112824514aa086c30b0e3684a8a843f00d606bc2708d710bee367a236c14b254a1694273855f0ef206f43cb82ed0fca299450783590f8225046d19540862f24cc0a5855f037a1e5c18b8d1b12f6168c2df8cc30dce399c25d8d110f121be40f89051128e205c483872d0e6a1afc38582c108da2e3404b826b163e092485b41f18ce619ec0f88d1692f71de49528d110d021b949138e671fba251c66183df23921bfcac1863917e6) (ReplayFast.packedGroup 6 0x7ce2c18c4d22fa2e5406f8d2903f21c440eb8b25103204168408959221624b43fd8d2c81bf160c626879d22fa2e5438887e103ae2c9411f93ab150629fc06f8d230c461bb4840895912ae472448c8889088207cc5fc878b05ea4c241c68cf10db2103c12b94230cda1da408242578f164f3c104822d065504162c18c4d02220bd41c682570f16075c5928d230dda4eac40c8a8314fe19cc277832b06a60d343a7863707be0f74082802889df08d40f0440f8b0631340f98bf905ea29fc541878b261233c408885d522fa2e54388908112ae22fc3ce910883e7160c8be8b950e2242044ac91c912ae075c59280df1a46188c626879d0fc20b943bf8bfd237219cc0f9947f0f62499a0f9c0df1a461dfc0eb8b250dda160c8be8b950e2242044ac91c9039a18ec5fe8425189a0b944ab88892216194c3ce93ab10322a0453e81e9041243c449683510696084c054868f024650ca06fc6330ca6160c626879d22fa2e5438881d7164a08fc9d58819150629fc5408a7d210225644ab910b120e22fc3138bf90f160bd4984838d19e21b6412b85d50222192c69686e9058a24b4399872f053607a40f981ed085219cc34680ab0cda103c45683f5005214b406f84ef1021192e2c182f5071a1b643698a7f15061e2c9848cf122fa1a4c32593cf0cda44261fa84e50a59189e2c1917d172a1c448408959221246741608626a33b1a4c88581d7164a160c8be8b95047e206414b81e92d264732884c583189a0b948be8b950e2242044ab888912b2241c88586330ca61e740eb8b25047e4eac40c8a8114fa34b437482c5125a0a6c0f680a90e3a40146788111069a0d5c39994cf0e5d43c62c18c4d0f3a45f45ca871103ae2c9411f881903d24422840c583189a43142ea85d319e2427468345838b06056c68350759e0e061473645838b063f369568d308b07174c0a39075254a348c0a981571f9a4cf45fc877f1032434c4ab81d7164a1bb431187e3075e31345ca879d05ca42048dc858321e141d640c90749f9b1fcc2bf8819233a240c7e69075a64e451c4ad90d29f9b2a0c53f94250052075c59292a520ea348c5fc86ed039a1dfc7e6863b22b217ac1ef92230a2d467640c907721a53f36180881903ae2c9469181e51f9943c640c90d312aa45140a39302a1a723fc6264d27a2e641dc2c585890d7e1d4c3fe4819a55a0ff669883ab1899075e9568a7f150627cc68384e703ae2fe43c083fd1a464a942d187891a621fec6268d2d05ca1e743848d268a031c8c8ce43fd950629fc1fe89f31a0d0ff662692ad1a621e741fe8ccb0a020ebcb328b948a034ab469885d3189a0934839838b0eca051c38087e9264e451c95543fd8e06075c126892b03962fe43bf88d525a631346968b9528ce43bc69441d78f164d7417a81d72c6a341a0ebc7010f160ff40eb8d2d0dce434c0a382f52726433c0e581dd2aa6348a1fec5a30fd1075e38b8a830dee29fc86982f50f1609340ab815321e220641fe81d70a0242ca99ec78b267a4d7691a8ccaa67b4b645ca966526631e7462653278b464c0a98ad3d1281e2fe2988c2ed18994c2e2738d070eb6138c36484410b32167c9858147074a0e0a985c5c10ea6467c4ae87f4a44b0e7462642898f160bd41989224820b1e2c9df8105051142a687a8671215219aa983c3e5249141fe020907ea5e7163c47a884f034d4bb63899422a5d3058c1e452e1980a47244a3855f0b5641443a99260a5af05b419452c38dee506295ccca70296318295ac7912a4a489a949c273017e09ba642c68119094a2e8b99292a513157c00652838f2259ec9aa9226a4ff4cb43504fd984d23f62936d4151a0d499e2728cf0a4cb2d741cf8b6e84c71b241315253828e55e2928cce9265a34524a9c7a312a549262d58a1789ca285a28cc4e707ca16a428c5019a0323e42422c0e1023e2112923c5a52c31285e2ab851088df11142d484e70dd60f943f08623234a24844a288f111de472440b8919119e301423784690e1a14641108429018204ac50b524187ca4f8c67352398fea1e7462152198dca16941f28445124212ec88752098b4a59128f3c70922e146de8e391b6a3bf171c95c51c589ca155c3f282ed02221e8c96151b7abd2341a8d5c5bb2051469e2739594a2cb1d7c86851558e2259ba854c433046a1ac284fc71d28111cee39d86e0a13707e41d38fc69947052c6414ca18a7215ca64fc8c722b9325e2e0909e991f0eac60d4c858f224d94b3d4bc998ae052c64e426384c611ba50bd4330d1d1a8635086f3142e1f1c64746a1942e323c3508ca322aa327c2de90c903fa4a946508bc9192e0c16182967a98db42a43fc4a17a2d21a84651915518da16ac50b8ca10abe31ec64f8dab2136321263dd67b15e712ec85d4a1798da16ac3508ca30fc245543c193190ff61fac3f690cd15e6327c37185b7192e1c2425d8c850c46139c4908445234a4224478826312311a863508c85235e31ec8b28c8f0aae455450b85730bce418a50bc6a1190a1e9caf446a1a34e1e0c350923518d91a868d387a70f0646bc63d9165191e155c39085a522aa285450b8921128a45cc64b88f90d42180425d8c9ea34f46bc63d84e522ca323c2ab91550b4a32842b9879520c216fc636892119ee23bc5c08c96a2cb46bc63d952d190a26fc8b28c96a34b24849f48ce6a2cb)))) (q (q (ReplayFast.packedGroup 6 0x87c42945518c6218bc2a84859862235ea427c4bb164d154654985509033073459c448d8db618ac367862f086a12341f8475181e251923a7c43b23351d2600680de8d973dbc83085ff20b51b163e890fc8d6f17f42fd90588d6710e4a6a46938f2217142d2877925124a2c3a44667a5121f02325c4570c95163e030805d0ae9160e38d87ad2b4d10969168f74872f1c5c36884930e810d3e218843b09550bc6116820885df1e4c65e429f8ed643fa137c51f0a463c82101c04b298907b61d583ad16b907762e385cd1a39069e0d38ca503ba34645568aa903da14a492641ed834e32940ee8d19155a2aa40ad8202834f069c0ee96251a31069e0ee8d190b6e33ec27281ed1a861e6c3f292a51a6e188c3be81a718120b9c8dc895704dd069e0d381ed254a34dc3be8d4319f61724178958312ae3374467930684df07b46a181a719f617241774257844621e20f6c1dd1a3207b45d285e724c607b41d98ba483db46bc0f6889b1112077468c8cfb2bd21eb462f8d3d03f219720f6cc5f03ba34644918147090507760d381ed1a86171412b85bf19ba24848a3895b03b9095e0f687e3254a34dc3118257166e4e4c60484e7053e069c0f68d430b8a07762c181dc84af07b40d38d430b8a095c652826f05e3350c177c8eb18bd09be12b8ca5034e07b46a18aab154e25548a2826f1812560c1ae8cdc84df255444c895710fe256443691c90dda090417383910efe07345fe912104de0c54949831b0c761094112920484af069c0f68d430b8a1f8c2c192a51a6e188c12b8c0909ce077414fc95518be4bdc880425784ae2e940f68d430b06069c2e2958319ba317c2d392f72109095e96c8251254a34dc12d8c09039a0ebc95281ed1a86160c0d39425070e07943b28fa3246a169c66e41eda2d2069c0f68cdd235e33ec2ab8945219a34da0f6c5c7034f317c34983ab01be176468c85d3053e069c67d80df0bb2346434985d303da34f4359892119b907b6349870d0d261e741d580df0bb234642e9829923ea33720d3c0df0bb234640f68ba5034e051c0a6917d1949069e08880df0bb2346427686930756174c12b81a725e6213c35f94da84af037c2ec8d1909da1a4c1d585d3014e095c2c7829fa28e256c0ee425783da2e94392811101be176468c84ed0d261e742e984410d7e11148628cdd12ae133445f91c283db044406f85d91a3213b4349879d0756174c5558aa70e224afc4ab895512b622fc8a2884d257a14b420e825703f207b414f86670b1e069c05c812f08920e5c02c429f81be176468c86930ba61e742768111257e255c45f852d07ea095c0fc8d3d0e3a07a4338876b01be176468c814d194a051c1c686d30f8d095e349879d01be176468c85d3257e255c444895922161c4414681110a3a0eac5558aa70cba0d4465282e305ca30243c582ef1b4208f412a829f04ae04cc0da817f1dc10bbe1d581110f3a174c95f895711120d4417882ef09da22fc1a791490a5a4af420e895b109a25548a287110cce163c0d380b90d92112422590ab101a088c409469381be176468c8d430d2632940a68c5f073a0bb42f091af27d649ac67d8d3d174a13b42e881f909d6221c32e46939a86037c1d8868f8bc24c3a0f9c70f03e519b6380824d26961fa22ecc5d922cd19761ce92cc8c971c8425a45838756317a0eec8ff18bd037e0ee8d0701be324c2c185b719de4a945928d230dda45a4665864b27a2073444e91c919f9192e0ee8d070b6e537a320c39129bd189e3cc87fc8b07037c9128c9288e316dc0fe41dd83ba451c06f8c932bae11c2280c4e7251d11c68b48cca88d711c435b846a881f18b431586ac87fb46640d642c3873e505a0eec40f1a620b0c696895b03ba2fe4ac18ccb07fa44d43a587510b050ff620783fc83bb103c698889f01be324c0ee966d16490776161840f1a6234b44ad80df19261e040ee8751226a0e7c62641dd83ba0b0c2078d2d1a621c24280895b113e037c64987e50b06332c96992a3246a2e54691876307461b9486983830d9617042c2926c8b0707741618d2d081e34c4384850101be324c3f286e70d96111468385b721424c2c678879b10b107762078d310a02242c06f8c930fca08f4362824304822e5459282cd0e024b4c1428ccb0396339c691925b03ba341c5fc84e70f024cc442c440f858634b448580df19261f948b490cd1996348c3738c050c4619d469487ad21a2103c5ca82430e161b2a280c0df2622324a207c445236d0b0e16190cd1a450b0e16182d50e32242c20786d10dbe462c8e5940f0a022c9498c82850c8245e2207c2c31216103c59285019a06503c3398bfd17f1103e161871926390f3e31187e5048259da161c917113e037c6498b95189a248c1cd9315164a1bdc16d82c31a621c543a18673240e34a43d6814d236d0b0e06f8c93172a31341cd889f1246051c4ad87110f3a1ff41618d07213a175467842c381be324c626839b113e0bb498f425d8f3617543fe41f3873624cc0fc9141052d075e116917e820b092428040df9f9a075c592858322fa2e5462688190e22037c69481f903e61e2c08241f38b0645f45ca8c4d01be34a40fc86250f3a1c443f081d7164a08fc40c8a8114fa2fe417281f30eea42044ac89572216245444491b9053e0a5c903865d06a20d2c12e83cf01520b0c20f812321ad) (ReplayFast.packedGroup 6 0x1a41a18a1d13f604540ae95e10af2292c22e85db0e91117608880350072172c2ab8d671d0e3c3428791c486871c8c008800f02ba5784506806900ca1c8c008800f02ba57842bc85db001a179c2e580350072412a082c65f020a0d0c50e89fb01be11742d88a4a8bb7176c93545b18dba54b45488a6b0efa254a1a1c10500ca01a4006845d0af216c40a583428b6301940088117006a00e44ec8a0b0ab204447438f0d0a1a16f478b4343806a00e44ec89e10ab23cfc8238ec90a1a583c2d8814d13c5041603280690bda15f408291af068628364f0814b14150d0e24181050abe33f450685c313b21e540328011235e045c031806700d20ecc48f90d9142a4af408888d71e123bdc1a1957299fb120c2af814b24e6278a082ca1d13f60194031806700d20ecc93590d1123e1ebc86c8a4b020a13944be82410b82120c53585a5202933e650c814b13e933c61368964999727b40a58c4d8dba284a4f6c6dd13d928063c9867b20a1197e1da8a01156a4b644e9835900ce01941b88035006600e40348c4d0cbe05ec0da857c989b45f4033806525b20dc41d7816307892c960da817a9443280455a814b14412aae0e685a907ca3eaa554c77d24c12a9e37581cd20012a8e4e989bd0b8a26e2464caaf0cea2a8a43dcbfd072259ca42cc1cd1f5d1f6e1f2837e8dbb1e24695466384921c04a2a42bf8092011436f86d7057d10b611784330cc61aaa1e9c42d07a50b26395842905911b6e1888ebc8c631baca0d454f818606b2246c41b1049014e20f8824800336b4a8e8dad1a32123400080531b86086c5538d8680a736b4665862b0c5e512c000854f04361b742468dad199621ec36d86311b0617fc0294631954e1232029c053009e084c3158631154e356c6a48d7528860784180825b0fb5153e36e800100a6013c109848d1b5a332c43d86db0c5618c4a238d611a86510c0f0830104b6153c6a887dba6f6523a3a8c0cd18991b76000848d2892350a000cdc71b5a332c43d86db03524e8c6d6862b0c5e354c6658dad10f62aac2468d630dba1b6c09783531b5a21ec01c862b0c5e50d41f880610902513c3ed881f00b220ac46484c51b5e3534a4b8d6b0136532c0008d550a461d446b247db805a00bc0158d471a891b765538d588a9f36b4665862b0c5e512a246cdad199618ac317854f091a1b74a258d508dbb36b4665854f091a1d9c3b087db0db621ec315862f07e212046a78d4d1a961eec2ff85bb01bd153e36e862b0d9e18b431882130a9e089c110821b1aee35fc87981e08a9f084c31686311b2e08641068d88891b153c36d8d3d1b5a332c43d8aab091a1b6c05e802b1b5a18ac4e694bf1b6512366d68ccb10f612342a786db017a00ac69e8aab1a0e52fc6c7448d8a9e1b6c05e802b0ece1d843ed8d3d1b5a332c315862f091a21646af83f1139a117c6d89397105a2c9242cc7bb01be36b4315862f0b760fc2246c54f0db6025c3b387610fb634f46d68ccb10f62aac68388590f76123406f485990b236c22a7c6db1a7a36b4665887b155618aca238d231aba153c6c98859139a36c242cc2270db602f40158dad00864e5c416802b103e20e431586310c5e50d41f8807508be026c870800704b6040c0f088588a9f1b6c6d68ccb10f6511c6918d5d017a00ac3b387610fb634f401c876d0c5a17fc6c887bb044e33c46b18daf272e20b42ab8d2d286a355403080750ea233f42a78aa919f1358e6838dac99e31b6c6d68ccb10f602f4a318cf11a0e36ba678c07b005618ac3179397105a33c2691c6db017a00ac69e8dad199621ec315862f07e2273422f816728c601ec04d882d1a464e5c6d885ff1b5d348e691822728c1355e11d91a2964b026ca65807b1aae2c946b64d479a8e51246a54d23844e08846c894491af1332e6d6862b0c5e52946d68d231995356602180411b01332e66586da9a872a9c6ba4ccb9b7e06a436a86cf0c42486c06f87411996374a69ec12f025a364a67ec62d0c620832678d4b707e11b6e36d8d731b5a54746d68d191b5a34f46ac8cfd036a18ac31784a719e2058c0b6816f1a86354e22f83f09a872aac6da8dbd1b8e374c6a98d6f1ac6010c01580c1292e04ac41688230d8e08946cd83bf1b1933c636786d50e82486c6e38dbd1ba637342fc8cf099fb06d436786d50e82486c6e98cfd19e134f66918dac94af1b9452b4d3786824ea236dcdad1a4636b405386d50db6341c2574d31905e0262696c62b0c5e14241f88db908be1204a658d4c9a531074a7f4d23886a50d268cc62b0c5e5292683c62b139933f66de8dd10be6371a67dc135266d20ce41994ca99e3332c06f4cdd887615ea665c62b0c5a5102432c6db0d9e368a0fdc123068207ec1b2886511252c960228b24997b4a242b14ca580f602fc04c4c938dd64f9262fc07901313136156879e981318342ba4bf9801202625d2c26d26a507ee10c834103f52e5633b8675034d2cde0228049057d2c9601a86310c5e022c075802895532aa46d74aab955610ac2148db695574d6c6e1487b8c5618bc43d4aa99b76195c6c14aa78c5a18c4a174a938a46535a541ca05154a07e44d648199a7220646054a818d9e517253fcc2d19c2052c6394a7d97fa59449e849338efa4b82246c62b0c5e50d41f885bb0919246639f83c8922f2cec33b8b3491d70c449d44879805e)) (q (ReplayFast.packedGroup 6 0x1ddc1d182e72c16255444c9231028e55040bc85b714c51b6e0f889ed00ce0c2c03486dd0f6a1ac43c882830e2200d43bb86e50d0254d439793f7074624a44d888b10db618e20f8c30b05061c4401a8037230616cc194835303e21e444a689f513da259c3bb86e50d020b149fb494d86160a0c1d481bd143225a4b348c4c83e300dc01a83290b660c2c8c191e305061c4401981a712fa27ec50e823f058a0ea44a690df03e1263e1368fe092c7258c01980371bf10c2e185898f281a503c4d0c06500ce26564d083711329268601a8037061a0c3c7524995806a00dc7c783131d6d263ea06940f0dba0a0c08280131382272c4d787f70752256448a9533138a2e443899005136d261e173936c92c700dc7cf430ba81e258c0328035006e00e403486dd281a1fec6d28f9f1d7e40843ba830b039a0f9428589b3204e0a642be430b8fc22704548831106161e44285850526bd25b63bb80371a563de431a87be92c700cc01b8937281a25f43c88cf90c460a0ca0789650de61f84a8f85a3227a45544ab896d09ce283c345928885070a0c3c58105006a00dc8598987131e06f48f189a88507041414189a50ff6547c3c1810513521b744d08065007201a48b485bd132a15f494483e5208d0a0e0828983020a1b744d086e50e121c9c3bf8035006600dc033806913ba258c14182c113c626a435889b90f221a049fb86db861a1b6a4f1c7832631277608286dd134200dc01c81cd1f5e0f948b489949373041436e89a10dca1c9c3bf86230fc200d401b803900ce01a44d486b10f221a049e386391d463eb4481850527c125be08289630fee259a40ec033006e24da403c24d28a9198e3c590b28b671e2c8f042c385ca282a082c2c3075e0194031806700d21b7485a85b313da04142db8a5a820b1b741b98a130f02041495482e3075e42d42d1917d028e201a2d9c2c325520b8c2d987830fd61bfc1d790b50b4645f40a381050efa207433189dd100e2892331c2c3103a16cc3c1928d0efa4aa417187eb0dfe0ebc85a85a322fa051c3fd92d9020a0f9433189e312de201c531496f820a1fcc4b781cd137a2a8c90c89b892df0f948ea46638b661e0c3f586ff0ff6198c4b78d2285870b0c62685b323c626c43318969039a00dc01c916923a6281a4f3c90708210b0e161866312ce0b0c2d991e30f064a348b490a30b6e278e08289ed135e279c4ee89e3039a17148d242c38b66198c1618a2b281a25e2515cc85145616cc01b80390f061fac3fd86ff138e34645174c858b661b743c187fb15190b0e33185b3058633e43c187eb0dfe25ac1f290c912df25ac3938063007201a44b784e109764112161ca2b020a16cc3c187eb0fda1bfc16186dd048204141cf87e112b2255444c93d1138226cc3948c8499f31b744b94ccb8e121cba642c5b7137128ce3be846e9457478c2d94a1393824b6450945b3945633f4331896b0dfe32142d980350066004400785bf02ba05e22d9c6ff006600e422885b3091d28ae67e8a330dba2a4451586ff1996321612883af11d928ce08287f3146634b464285c119f226cc8048299154533e63bb81050f221bb436e8035006600dc0338069281e0ca467c86b106a61c2434093c727ee099c1348e12990b04145198d2d0eee00d401b8d07053226cc1948c8519f1341e0828065006e01a42be9289250633e46838fb499f3503c96c8cf8990b0d4c6424d2d964a07341808a3300ca019c1b88d2c964b16f45924d2d80ca00d401b80690afa4a247508f97061e3e2a683c1cd020a019401980690afa4a2494189c705aa388c1348fea946728ccac189cb039a560c4e58d070722287491a87652551341e0328035006e00e40348f931d32142c2868f971f3216f42be4cfd820a018c01a8033006e00e4034845f1a7a0f943318cfd12fa27ec683878b25b2503c50e81a706520e7c696928d0e92138425d8e1b04da3ea2696c033006e00e47c990131c1a0ee47ec4d0787ca019401a80370072019c1b88d43139533f633183e500ca00d401b803900ce33f44b3814b12d24b641b8896506b23ab46838f8699fb0f940828065006a00dc01c806719fa34b41b889af1a8707347c38e9d061e3e4a696c3e50dba00cc01c806700d2503c3588d2d13e933f61f286dd020a00cc01c806700d2052c67e92d9281e28643588d2d8e121a046a14cfd82960f9436e810500ca00cc01c806700d20dc469689b1075e490c3b287fb0d62271c67e87091a87449c70e826b203d34b601b803906b234b269ec6dd020a0194031806700d22a4466583af24861d943fd928d103a2a343a4928914b616ac2e28c7a9a5b07347c34d2b806600dc01c8f871c0e09a47ea4d238cc625e268cc3e5039a0e447c94b25806a00cc5924d0786263fd267ec9c10d02271a421c03f108529ae01980391c524134231905c9443439c1bf4a158ea64632506c5c52cf5282e31191ba93c313b483892b693b309ac7be465f8332064477545db9cb20654719450f9e920c4c7ab4105820a4354287437d86fa16222d8c4fb23d1143e082850f0cc625fc36e8a9713a607342d890a3155e1b7454b8063006e00e403485bf0b7a28e42708a8507ca12ec7d445b18dba2a5c01b80390de641bc2df91d31471143e8f181058cbe0414510445d806a00cc0b94343825a3ac2082c65f020a1c8c0328011001e) (q (ReplayFast.packedGroup 6 0x1c7438b80ab20de29445528ab11512017402f8061156e42442bd867b0ab6417a055c0ab10ca1b5c022804b0ec200ec51e84870e3a2a9438b8ab11512017402f80610bf2043c55b90910af619ec832410f809601143b0906e8157219436b804500961d8401d8a3d090e1c5c38e906f14a22a945588a8900ba017c0308ab7212215ec33d855b20ad00ee432871d154a1c5c5588725135a258454484bb0526428452885ab0096012401d8045008e3c4c7e5904f1cee043408781f503de0fdc1fc80ab225d0a4e432871715621b9c54484bb0e3a2a9439289ad0e0a0114025804914e61f8c2d384451f96413c73b8657052656443964865808a012c3b084ad095e115c2f587e9066f1e0c02e804b008e018419b476da0de1fa419bc75f0ec60cda3b0c6cd0da212ba316c045008e3c4c73b81850c0915b6097812d0f81153649093e91809020e6cc920b099e1bd422687170c5e18b43b3800129460f7c25584af18b250744328083055a47442dd9358881f003c6cc920b0472133c38b844d242212aca7680cd086643943b0876d0ece103c2b692130a9925362548c4a865f1e2c197492f8a724aca09bc137022a04642a293ae919312a4a74481d84d632923aec00f218d1616066879f089a0a921c1c4e70f3a1c241cf95410eba4fb44aa919f0ffa16141c148079c1238a43dd8e228e9b00ac05b88128e8704fc084878b274210dc2bc94a10f9653241eb83248dbb050c307857d0aea1f2ca60852f064919360158823102620b445994cb07f6117c1e583ea8b67010c2b0855725f91646136809c8a371e542ad92268a2712ec93d85c322e623e489144df9f264f7c80f445d801e421c8bd432b8f160caa198c02f2685094e09580c5148507c694487490aae31fa082c1350cb102c612980b1012901a63c186730cea1f543d486a080cf146c3a6851280cb094415c4063801e137c9534039801e036c861918f0fad00de0078047238100d63c583b906520cb411881c303c100ce7429041052a3f42009c7a7100900469e881cd112e4432007c035006e00448ed80630022503408280670f061fac38082e1001e260c4b28969006500460f88035006e004c3c58329066216cc992876b0d9a201400888028027003c59286dd00ca00e403489c1137a272c2be855f208e0f948b489b2801f019401b80670602003c009845d1f3e0c441b88ffc88bb003c18089a08027003c1808065006a019c4ca8ebe80230eec8f7400f860207c43d387830fd61b344018805281a2c9436e810500ca004c03380690412003c1dd91310fb24e1c248400f83e24ab4008800f0f4e1e0c3f586cd10061fb4367801305fe1dcc2c8815d08b900ce019803712cd07ce12181f286171dfc98b41f183e20c2c8b48a38861707c43a189d30c9a2ad436e8a97006e00e422f8807155e20744bf81cd06163eba403c45f164a1b74031806700d21c9c34086b109c229aa3a1c1f10c9a2ad459286dd152e018c0338069281e560c35884e1155e28e43408a6a8c9b07c432690b114e119360f887430c9a28e23a1c4e703e22c9454285a50dba2a5c3be87830dd60f9422287432452201c33992610be64f92403c1f1164a2a142d284450dba2a5c3c18743125e293c3d583e50dd6139c3be932d0faa15549308511119223443798717102e4fca3a1c3e509ce16943be81f111e223bc8e488cf180a49242888673149e155499546db8de61c543a1430b83e20f9451c42838b52584a0f8c6dd06160a0c38886db100e1c044f1956328aa069c54882c1049a1b9450e83a303e22a7c33a93bb22a107c640389e30db607c44e5870128aa093450e82e705060e8c36e8a910efe188c18581a70dca1b6411e956305821c443f0894d226a25644ab957523721ec42728a4a929b201c4f186db0e02515436c810500261e3c3cd94230826292a403c6db03e20c2c141880712c625f44a6878300721fac4b69020929b25cc36d896312fa1e0c141830b03e2201c4bc86e5129a25a43888035006600e418987eb1bca3b1c37f863512d625bc23193b692e71b6c4b1897d0f060a0c18581f1100e00dc01c8faf0fd625b637f83e512d5258e141830b03e225344b48807039a258a4b4c9c7058a25924a6c30b03e2018c082806705c200cc01b894d12ca259e7c0898f1c092536031830b020a019c1708035006e3e0475483131fc1201e031810500ce0b8436e8037151a25cc4e082c51f0226947f046db83e21b741858283020a01940318033006e019c3da86db06e2201c170894d151a25cc4e082c506b23f4c7bc826d1bf9253618582830eee25344b382c52a5225924b3c06700ca1ed41b88033006e271c4bc81cd06b23e0c1358df2929b018c185810500ce0b8414187f712ae23dc03287b506e20ea43c89535138e25e41ac896c900f1b6c0de8283075207c4380956328aa0b04126894d2a6a313236dc6db12ce1c04403496792ce019c18580690dba1ed4358879103e20a0c388810500c60b844b4898713d9269601a803304da0c4c6ee4987806600dc3bb86e50d023dfc9fb8e031fbe0c346784969861627d24b3c30b13ea0b04ab18283058a259a36dc067061601a436e87b50d621e440f88283006a00dc4a686db05820b14ab18cf912d225943bb86810746261ca9d830d061e3a8a4a6c7910dba0c2c141803500662a3450c89c70c46) (ReplayFast.packedGroup 6 0x3112054c301275607948498399275645f437681cd0efe188ca8f815b255a19b468e81a715662ea46319361047e1c2c162946705ca3504b108cff09da1e8c08885d11262215c439888711ae47244368a4f125a0a6c1a6852d0c7209c4a65821b01520d5c9cb882c8cdb0734a8f815b255a19b468d91691f6e16a466f466da2fa1bb4956868117fa22c48e48929128e16bc52e8b5e82b74ab463f830102b627cc2db90a324b636ac336806100be01744c0920d15322ac455b8a050d620dc40e6868106b23e32642d2ad18ad31fe956815b13e64d1c4eb4c7b8e1212ec371915f12b2241c6fc873298b30b14aaf8958989b16ac63d4c4b80e64a4261bc2e714152e463be878118012e3e21c83d707dd23ae07188ea96b70cac17b8208964b03848ec4ac5805602fc4124ab58182525a557c7910b8a1fd2556c5b721ed15b606287c10f7a15b461b46bb8d7e1aecac94aa38c561e143b94a9f88de17149374a9788de1714b0847f98b8a11bc3fc9171228e4cca3f3c54d0fce2512164c22505912a4609f949c91e716944794a8f822245724dec79d08de451c2e287e10b4a139c2c386bf0d861ff4880895488df17144ad846f0ff11a7e1d787a925521d943eb83c507861a7c34e89bc951b1ea434a87850fad11be2e2895b23ce11bc3ce808088df1bcc23787ee950b1e0c34c91f32822569c89887d50876051401c4a7185a61d7447fc78322621f641fb83c48d83385c1368fa488df17144ad86c12672503454285c512b64ce447f87f90f3645c42d184e70e961afc2c388ef119e567453891e708dd1b062e2895b0ff2256c538879b0f3a1d2c2e2933923ce17b431387f3276a139c2d191710d7e161c47788cf2b3a11be237814d0d8129c653885c512b64ce454685c50b46349c46584e72672479c3fc917111fe1d2c3cd959d08de1b0660c940d183511be38886c10b8a2a3c1288081281a1bcc61c89fd21de4f9c615846f18a92a3e5ad940d16b92a362e2895b0c4e17b43f98a8d151e1c24a0693b4951f17148b84a8d92b62a162e2862711fe316a313c70d0c4d29c62e2895b113e2b142e2895b22e129ae31183130612555431d42b187a60ac4ae6854890071b3440147418de61d0235ac55f0d69021e04380a494cb12ac21e93b294c710f42704a618eee4ff43e14a5d858a552a527c7e31b0928e67dd8fb10cae3dda314c02b006216a422286e70c5228aa2eac5d50222456c51c4a4b81a60b82521d0c12a0528e62ea90c480cf00c4016928900cd28be3c493189457139cace4a25863647f41394a1d817e085c8df8ca494335164189885f0e9f20f40fa400f801e1d3a2a8c00f0aa1080e00782029427003c8524149801e05224f9c00f13e528260079308940f003caa3445b801e116a4fdc00f236127d6007941e93db003ca7a49dd801e49324e9c00f20d5272e00790c2938f003c9a449c5801e49e24e0c00f243d26f600791b29373003c8da4935801e24d24dbc00f21710b7600782dc936b003c8ac49b3801e450a4d8c00f21d526be00790e48053003c0144077801e01da4d4ccf50222315a4d2ce1504d23e7a1d1d26507520e8c60d49a18b5e123449f49318c461dfc17289308597003c21d91a083170b2c0ce818b1ddd1a4e2f68692932b172c8e2498f8f563f72141c77d050507be02181ee8a031f8c2804987874e4c324c1c0431a5107ee10c81fa853f1dc414f46b9805e41fa131c6b904c5144e2d3851290f7090443d45198efa14624bfc6eb1b9d25f6375924092f3174495b44b38b7a12ca16cc9e305b118b61c8862c92e71bac80041f5823e07d24b7c0e323b1145e20c94a68163116405844f389e6145a325c5e70c950f661d983d892db1e2c78c496b8f1640424b4c78b28e125963c593be865b1e2c19640558f1601524b1c1812b4125863c58a5c929716a4abe47938f2629821bdc79906f5250e3698eb291171f8c73548658e0e48023b6c7a1111504ce3c581328e5350d487646d98f62427a281c77f0a0518b63bf943c891b1dec9ed44878fc61ca21fcc777278d0f6612483d887ef003c21f8239236907d6070810283df031424640ab8156406c866916903de3e9c2cd82671fc63b94010801d07e240c40fa8bc705270f945df41f5861a0c4c7ff95b91d8507be0f381e500da08c400f8fe3014a2e3a055d01b219a509485a81e50b3605a41c4838b0eca1b4c3f5403b808a012c25685c10ec200ec05585eb08ae12bca8187170e3a07bc4d38a49276a0eb44a1895711ee41bc9528aad2c8e2a3a0f7c03b0156012c02284ad0bd6115c257871d2a061d840fa81ef133e29e4520894b12b2472414992a514ed0a4e33a93bd07be121c6028a2883df012c02284ad015617ac22b87610526121c00d806103dd0a4e022804b0ec200ec25680ab0bd6115c25786d90e0a07d41fb85c10fe2256c40d87990c4a0a4c5118a6527221394504929913690fde01d804b008a12b405585eb08ae12bc38e8a472232256c40d87610b82006c0308293145a121c0f7c1ef0f120fba149c4bb0b5618b20fac04b008a1d843ba87e883df012c02284ad015649642f5410f829a4aec4a840ab808a012c3b08061008e01743b6403b951202ac8508a730b4a00ec51e88650e2e2ac439289ad0dae016c02f92a713020b841628fec8157012c02288650dae1d8401d8a3d090e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c14685af0b820fd459481f9110e2c5c8d78b0d09da14b457882ed0cba0534275452d8a5a2b8a443c5e70b5d0fd63d6891f07622bc444383f5128e57a458b494795c60bb412183a70b5e17044a7889b117e46bc58687a3226d221e5718af105da090c38d87ad074e19c40f495e9162e2adc4a745af95c616bc8f28b2c8b5f16bc8b1814b15e116be3da926b15864a1c59481f916561a9c33d967d1fa22454957821121ea251c0e385af06562b4a275c4eb110d2dfe1118852956f226c444865d235e2c3254dca9b0b9a590455b88f920ee4ca45714ab78bda180494490b116592a6e25d85b5160129c60b18f548a5b2c340888ac3074e0ec49678f0a84ab07a48a7415b8cea2ff2054c0a90a5a056c9568a71188a09546314a7185ea2a6c9a3816703f90956273852d01524b64956940f18c21e2c91a928d185a213c00692890b4e1b9c28995c10f2630ec62b8c5d0df20952054c52d01524ab45de49a983c20da4293452d8a5a25c414c89bf01524ab45ee8c0312820ebc5a68a7113522ace3458c0a94e3051c2de829a93531c2c375862302b64ab40548bf32a9a222c606823f13c62b624a0c5bd2169198e0b3896c8a5b45a44d49347028e07f4866894102b64ab40b38663039614b468e8ce112e634ea296d169135207f49a3816712da0d4c33181cb12824ab43a481470b4643340ad87970cce23dc4a388ef239214b46618ce71a21199e3bc8666935343344a080a902b64ab45f98bfb181a300c0d28bdc92831ed405494df219a50340ad92ad12220bd49a38167153524465f98bfb1806302c1ab8bdc8f7f1ddc45888f70c721efc0e58353065502a686680a88eaf1d5c91b42558e3a58848a7932d004e09540df86970e52194247fc24d216d213e6308c2d0976313a3a9cb39109e2c2234fca3d156212ec54440b586b21e5c3e040a98602056c95680a913c61e0c3f692350fd61b4c05a8753163e29cc66181cd0d3e50941c3838b03ca1dac17e90af10da0f941b78fa102c604547a681871de11a7e05a80a913c6056c9568753163e0ebc3c187eb0d9a503468d8b8d0efe073462294671a2e1f0c46887a9246a330c3f685a307ca339c48185bd10e2342434f8a17229e33aa3a9c0b50c4602a43c187eb0dc648d44f1940d255a1f8c3a98ae918c230b40e6844511fe0ebc5af823f0e16246c4818ce691ff02d495680a913c61e0c3f586d30ea62ba40e69235185a0e2c0a38972845b08b4104486d91fe0f0a3a9c753016a02a43c187eb0dc61b343f685a3246a278ca0692ad0b7a10143f1877f0c4607344368445140a339c6978b97120608fc385891a90db07343bf8cdf199a2dfca338cdb0f86236c47885c723be4c0c2c08cb68f871ea48e4910b17fa1a7c96f4753816a02a43c187eb0da248d43f689e3281a4ab41d792a922fa50943b5877105fa051c85785bd02ae058c1e38405039a25cc51e802914e248bc1ee440596722c2459383578b8e486205ac0a90f061fac37186d10d9a48d43f689e3281a056c9568b2f190a34e417287812192344427387e319aa349425d840511e223bc88592e51a6a1ea405a8b9f0e161a7c16283568d3f1d4c116c22d045e1f5a05aca99016a0dbc34f475383d208244968399284910162e3892086af23c4477890725ca1cc496f8d34816b139c3f18cd515320ebc954917d284a1dac3b882fd028e055c0b190af1dfe00a41e388ef07ba271497284051a6902a605487010f8e4ab40ad83571a22139c8b48cd51a7602a462b835905ca1dec54c8701049a349494480b50f8634e417d82fd09761b9c3c989c71a690d5e054835722d24ab467092ad02b634742228701049a16a4aae88f112421f1c0ee874886af188c054870102b64ab43e38749016a45a41ab87531986337c3f184e70d0226823a9c79705ca1dfc3118701049a1d4c68d87e3088a169c273955d10ad1d4e375879706b21a049e183f90976251c0e589072b920e3a1abcc4518c230b427392890b4a570205ac24d2a3e0b6c9a68169216d02a60ad92ad01520d5c05a8d111a3a0734956815b1a221dfc2d185bd0b7e3424661855f19ce19b48e48753128e31143bf908a816b0d5c05485a3255a21b41728ab31a761dec1ac87970b7a16fc6928cd50abe139c37787c30eca0bec3fd8d390976144c3e0879319ea250469a8911016a58823e1c7970fc64aa45cf83a70b8e3ba49148d3511de222447b834d0f864f644d44ab38efe188c43687e30152139c2de8ab325120d643cb968c956702a42d1877f06ae073437692ad0b7a1d2450285bf19c12816273844507ca339c8d2866d121617cc460846890db139c1ab80a9255a16f462b81cd18c61e042d192890cda16fc616466d87ca497c673435781524ab459d83570b7a2c9a1abd2ad165e056c58f85ed0b7e2c240d2c5c725122512054d2ad01522cbc0ad92ad163e1f8c3118b3b2a3e2ce434084e713422ba2054d51f02b64ab40548d111a7234ec0d28cd50536051c85a83af1dfe16a45cf8c5711de0b1417283590f2e14046ca83b91b150a6e3f687ef0eca4d12054d2ad039a02a40a3829b06ae1fbc37f897319c10d5e14d80a9028e0734a8f92ad06ae1fbc37f897319bd14b62e3930286af1a045fe89030fc6073431192ad0fde1bfc273848d12e630b214dd51f02b64ab468d8d1d0d022ff48e489472786) (ReplayFast.packedGroup 6 0x138e1cd83a1069a3a9c6fd8fbd062609ac564439b86ee0e741d58b7086ef2cf455d8391169d0d3635087c503f213ac0e68ada86971ea4ad386710cd610cc3ae420f841e26c43d4869d25d619a218ccf2f03263bca0f9c01303ce07940f9836d046250945c24205875630920f9d42b03ce0b4415c41a393c6068c57581f3075602a20d1c9e315ba0e7c1cd89468157278c0d18955113202ac9e88add15fe1e0c3f685a311324f448a289e30b6e4b7457e40ab8346256405582e305ca07cc60791c9281a1e0c95487eb219a30a45a886cd184a1f0c0ad8c2683e7278c56e40ab8346256448a8957281a278c0558aff160a2bac05487e1219a2b741fa879d0efe282c0f9876b0f524aa45819523157d07ce27180a913c62b743ce87830fd61b8c36786cd219a503458283f512ae22244ac891523921dcc0f98353069a08140f483190cd62c0c33a952320820ebc55f431987ea19cc9c5863709fe40ec1c283bb1e7e05f47b641f38f061fac37187ed0b46278ca068b0501521c244ad881b12b2241c3ec91310aaa19cc39782c10b9a14aa055c34b034607cc18c89571112256488591c90602278c1bb86a1184e02a43ce90cd0156333c1d78bfd16f219cc162823f2262538c4828353030a0d321bbc1a303e60c644ac910b23920c044f1815b06ee433461295a301560ebc5bb4377834625648e481f306ee0c621a5c1a303e60c644ac91c906961a841bbc15b219a31aa1a5c7ab0f1e1dac0d18957117e22244ac91c901524aa4866834b02b62a6c612434b998e32c461385c9151d0c664ab888912aa50346378cd701521e643f090cd1852334449883190ed61eac9548cb3130e2dea18cc959239243346688bfd0ce60dfc0e6877f12ae21fc89883530a0a0c620f9c1a312ae22244ac91c9281a1e0c3d4834b03e631bc66880a917fa1fac61486730d9a44c4335835303d208121a5c7a90f061be434a84fc83e71ba43d481a312b20c044f1878303e631ac05487090fd602ac36683af16ee0b1411f957483e71ea40d189571112256488591c90602278c3c181cd17fa19cc3f591310d9a0d4c1b6866b03ce07a449681f3040a303c5a883af1f4d08163ce834a83e702a463990d516c1068e180940d13c623cc1bb80a903e625d43d4871d129e068c6398c6f18d6475caf491af0c461dfc2e08c6718ca1f8c276865d181e1e8c4f088570aaa47240348bfc8347278c180871d129e1ea4a06878305ce0e449e88897156e334466a90d523ae17048d795e927a2227c4269147113622fc44b839105ce1e0c374867f137a32ec5bb8caf022225e43858205029a17fc0d1497586ee23cc4ba82e7144125d6054940d18e631bc35090d516c20b1411f8975181e21946354a2186ee23cca06878307224f4444b8a2119b6335c3d386e90cfe25d46674a2191e64f4444d888906ee50345108cdf21aa46bc5bd8cb3130e30a2510c8f327a2227c8a3889b1112225c1c883770dd2288456189bc9443288433a8a7c95871e0c86a87a7235e19fc4ba8a9b995e261c5bb49758f0625d24dec3910f0630b43d391d72bd246bc33f85c11842307c612814d09da4a942d1858883e70ddc05488f3281a278c6648c69199a1ba4173839127a2435444b8b7515360b1466381f318450dde479940d13c626f4173839127a2225c1bb8cc90dd22a6c8a88cc695370c043c187a90e3a19fc4a78cc486ef4f4444b839105ce1fcc180940d13c61e0c8588a9b197e171431383770f521c744a78cd1156f1bb433f494f8f52253a54dc3910e1231dc55b49bda1622a6ca0689bd0f3a2ade6148c210b8a479a4deca9b281a44d465f89bd18512a6ea068cc918d21c24611879d0ffa2a6c2e98cb8953728a44f94a21a19a33524bac6f90fd5253e34a8d68840b1ba49e8889d120e0812479d40d13c62bfc582894f15d623cc054494f93c6503458287830fda43341fa85b70efe2bf44798b09235e2bec4a98adc928f2c2486a8abe91e744648f3915115f61714581968b15f9236e1738a7d27a219cc44e889b0fba472443f83531441235e76d81851c95221e03a80710ae91f1660b81f916d1197660782e5177d13ae59f81f91755103e15a84950dc10fd63e283f5162d020e2078083205d0fd61fa8b2f09d619745788ae30f3a174c1d78ac30e22221c5908399053247d4580488787ea2cbc27583990f8a2c5c54b8b010b4a139c2e2846f228e161c37f86c30fc2560c2df8ad320de1fe459689570f22157c50747c58cba2bc44ba89f28cbb0fd45978ae30f3a13ac1cc87c516421974595865b12ae22fc2e68a8f161a2a6c58b84e711e519761fa8b2f281a19723e2c3f5165e432432ecb2d037a2b8a32dc5cd23cd16be7c88ff306223ae2296c2f703c113ae29683f5165e2b8c3ce940d16561c248649169216213ac590452d87ea2cbc5718b2d037a2bc42968b210cb62c5c27386932d0a16ba32dc52d16422b8c1fa8b2f165a0eac2e6903f0cb6178c586465b8ab6044481d892f1e1516be1ac8ad28a5b2cb457183f5165e06f44a08af089d72c5c87d8b0087eb13ac3d783f521a22b0a275c5af161a13ac2f38b1689d716bc27585e1164113ae57187a307ea2b0c86883b321aa1eb45968b290ab625e446d88d7118e24548a2893f24f62c04275967516561a9c32d904106761f12275c6730cf6366459543f595c6)) (q (ReplayFast.packedGroup 6 0x479c3ea89590ce6279a0b8c0130f0648d405590cd281a278c58a8c3d1a0234140b883e501520dfc384879d120641dc3fe44d9a19a02544f1836d03ce1e0c3f59235281a2b3c5f48bd317622fbc0c784bb0dc6457c63d870912b22694aaf418fa19a02545f5877d0c4650345f78be90f0648d4054818f178646bc4ca8bde8923432407d85c1028e0254866940d13c612441fa83db09b22b4490c8ad489b31e0c3f685a307b611142c5914711de278c86683f50c46004c26c846f15c20b943ce850089b31e0c1ed89e3219a0fd426c842c892343243c180fb0b82051c24886730faa1e9c269c7ab0bd512463c187ed0b461244222858b228e004c866940d09a611bc2a6836f988e0dbc69044d38f061fb42d18491088a162c47a919f11de22fc47891c9012a004c86680a909a62ff49e88c17193a323427dd1af23be31e2269c4d303b62f3c5e384d98f4e1f9a269c54d1769124604a80130f061fb42d1923501562f545d684e726062a7c47a80a9233e2efc0edc24103b50f6e04a80130f0648d44f180ab15950f4e2778d2f19be34e440c8a0481f71e0c94689e3219a03ec1fa86230f061fac36692810fda02540838167028e1b4491a940d07b60f4c2168491162a172458587ab080e1522248c7e10b8a2bfc5688ae10f023bfc273879d249510b64f190cd07ea1e0c3f586e30fda168c91a940d0ea62c2458f83e51dfe111488743d38f061fac36886cd246a50341e984ab276610d482543d38f06433491a83d32095101e3d58413080e4a521edc76901f21f545328433085a0f6c919914f09f506de26c84d300ed03ee0098107219a02544f1836d03ce1e0c3f68169036e1fac3669281281a16f491f80fb092213f41cd4491812a43343c19235281a02a424841499a22052464544ef8efa1e04601449192221e0424840fb8f56152c07d87d5082648ca248c4fd19e6342464a8953189d0e6e2e99616836f06dc1dc86c1202d06de0db8e1086df1c240e4c79d23e906de0db826704da38020dbc9d91bed05c658a8d01190205261c888da820f1e0c3f586d10d9a43343f6940d0fb21f743d387ab0f5216f40b183c9225610cc21e908c812b0dac3c187eb0da61b4436690cd0fda50342de8965036e0cac27b832905ee4bbc2b8913102ce041c0b681710aea0f240778239225612440a489af019a02520dbc36b12ca42c43c187ed0b7a43343f5940d13c61ed487a836f065a059c083816d079226a40db839b22621f743d387ab291615d40e4820f051a17ac277850487fb0ff41b345059dd63d440fd8f5a89df3d140be8f20873743344f187830fda0dac1b7832d02da26a401383c9046243d44b290b10fd61b3c366940d07361f3421f84fb0a6212421cdc36b0f061fb44f190cd06de0cb40b683c9020e26a400c89cb004e42c42de87eb0da21b3497a92f925f6528c846436f8ed60bdc277913083430e940d0430b861624241bf434d87562b62169c26d0c6a0fd2134c9291995083e037807505c108167998f3d0e563d1a0f9cf9b09c1068e1348e0e80270e643c187eb0da61b3486687ed13c6004c0f9836b07860f14118816d03c2070c196418f97f6300c5f9921917b902c664c8c87265e324457a8bcb18de0734502401387321e0c3f586cd00265034058808107560e740548ca6816308142828783246a1fac36683990026063c1699219016202a4639839d185902c63c187ed0b7a0e641cd923503460814a0690cd0fd642c410786cf01620dbc83e83ab069a2eb48be81cd02c63bcc0c38f4e840b1e0ca0690cd0fd61b341cc80130a560eac10280808a5702a464e839d18ad08162828783281a1fb491a90cd0fd60e64858820f05a60d2c2de86d10b460eac1028709069a111487d942522fa4aa48f8878f01ee055c61990af09e600a2282c7830fda43343f586cd0732004c858839b0a560eac5d88505187d14ae0548c45073a322a282c78313c650343f69235219a42c410785bd07560d3456f8c212552100e0e683e50ed642bc7d742d3831e0e6410790b10f061fb42de87eb0d9a004c8669235281a0b4c05492a907561dac6118c470fce30f2169c1a107560d320c7c0b106de1e0c3f687eb0d9e41f40c741a185a6313a0c7c1a1031e100c0b18eee89fb17342e585c719d5100e0cd81a11dbd0b4e1ce8c948393170436886cd069d03ee3d595f70fa902c63c187eb0732083c1a590b10fda16f436680130da61b443679235281a0f0c1e282d105a606bc0b1816d02de41f403b886d0ed61da43d580fb09fa0aa40e485050162423420180288a0b003c53187dc89fb42c43c187eb0d9a0e64009820f0fda16f41a5886d0f5617ac1e182d105a60f140d780770da213f43ee843d096113f685887830fd61b341cc8013041e1fb42de834b10da1eac2f583c305a20b4c1e281af00ee1b441a7434d874a0d3460a434b8da61b3459b420f8f06278c3f690cd0fd61b3436786d3041e0e641cd834b0716058ca7e83c506de41f40c544e387560eb459e439b86d64b5c1e2434b8f061fac36683990026278c866834b06320e6a1a6cc0f1826306460b85c524310d2e1cc80131f3e13f418cc3a707420eb460e420f8732004c1e183c706da0dbc1b581b302c605b40b7907d0716083c1a5831909c60d3427ec4eb073a2cf455d81cd16b113ae5b883ab169d0d361d0834d1f85) (q (ReplayFast.packedGroup 6 0x7cc4ac8555120e104433986750faa1ea458c40698022278c3c187eb0d9a17049408b1f2192173458a401180d203ec3c187eb0da600441c6876b01561f9c00885d3015101a60088783015202ac00987ed281a43342de85d3152e0dba008c0ab0f061fac36690cd0fda01a4008818f193a4a0460b85c10b7a323449088ef117e13ea0c7c18f002605249e8889f228e004403480ab088a1e0c3f586cd0fda168c86685bd0392254469241c9888a4a042e0814d0b1500460c7814900261e0c3f586e30c46072417393d10022226c3c785008393063c0a481cd0efe01a405587830fd61b8c36687ed0b46469450285c125024a3464a4069831e02ac22287e3029202543c187eb0dc61fb42d190cd246a50344f181c9045a188c3bf81cd01621c2427383e519ce19b44be89030aaa246c0fb806904ca3e749ee84de8163168c2de80b0845b063c0e480ab00261e0c8668a97251a32320e4c01302924f4444f9147113a090417380ab0f061fac37186d10d9a433491a940d152e4a348e487f3088a1e04273892106f6173c3ed85c1235a347c996841314c9063e00981490156063c0e485d305ce278ca0690cd07ea188c3c1822d0f3a248428088ee845b2b9438487e70f1e47d20e4c18f13c6503457a87090156004c2e981c915b5063e4f190cd07ea063c3c187ed246a50342de8404831f278c86683f501561e0c3f586cd05f5052605580950f061fac37190cd281a278c0a483f5159e2b543118445031e2b24116836d15b108b6a06809513c62b540098709045a1e3c3d591f50b9e2b321b6c7e321aa2ae456382430e160bb48929320845b278c86683f50f06174c3f3418fa81a02544f1814915aa2b3c05580fb00261e0c3f586d3219a02a41c687090ed60db20a4c0ab01f6025400987830fd61b4c36690cd281a05245f58bef031e02a49d5838d22fa1c245d8876b168608b4162823f10ca2fb43358673180a240c83b825d2c422f7a0c7c18f012a05245e180ab219a2fac1f2877d281a2fbc00987830fda168c5d88383251a2fa21c1c7090976196c83b90bd18ed063e04a81490f061fac36687ed17e64a045d885c10b7a063a17fcc592a15052605580fb012a004c3c187eb0da64334a06814901520e348be876b05fe1c241b6c7830ba61f9c8fa879d17690bfe5dc8b490f3a59920a4c0ab012a004c3c187eb0dc61b343f685a3219a48d4a0689e302922ffc2de8bf7152e0f4c17dc7a7250217043f3414981560254866878302920bec17f928d17e90bfe31182410fc602543c187eb0dc61b343f6877d090e23c449085c1250216f45d98bfb05da0e0a17dc0950f064a345e241498156025400987830fd61b348668149178e2a5c90c8bcf0b824a020a4c0ab00262a5c12080950f061fac36687ed0b4643340a48c032502139c17f8bb482931e0c3f692350bda02ac25d8445012a1fac37186cd0b464334a06814905f6435448842fb969a4a042e0921882931c2c1e788c1223502ae07d809500261e0c91a8149219202ac5ea83db175a02548668783246a2f5c311940d17b21f8c3f586e30d9a1fb42d184e70efa0bec5df824105da0e0c5ee928105ff170480a42fb80261e0c3f586d301520e3432d879d05c658020fbc1e727be0db43ee4149812a004c3c1923517a64a3405540fb8f064a3407d41078efa42b477f40fb820e051c04a87830fd61b8c3f685a3219a48d4a0689e301f605245688bd517ee2fd417d80a903ee2fea17dc6230e123bfc1f28973111623c440b8262829303ec0a380130f061fb42d1814905a7139c54f4149820e02543c19235281a02a40fb8c0b02922f720fbc0950f061fac3678548829302a407d8107012a1e0c3f586cf219a278c0a3854918062f3c77f88f103ee121a07dc10701f6155404a80130f061fac36787ed0b4648d4a068be917a62fbc25d814903e602a42a48bf283e742ec8f34149820e02545f487830fd61b342e092810b9a2fca083c7830fda03ec86692352b9a051c04a80130fd61b344f1814905f6170494085bd03e602ac08385d305a62c5217dc9e3219a03ec2aa81490f061fb42de8013246a02ac17d809503e657340a385a3281a0b4c222858b11ea467c9e8894506de02a464642d385a6340217dc3f5128a2c52169c3e510b107ce0f3836d04624ba20a4c149012a1e0c86687ed13c6058c2e681f303ce0db42934011872200420f9c1f320561e0c3f681f301f6059c86692352b9a278c0b4940d1f720c341898eb51bc63b149c582d31d9907ce0a487f30f0648d42f690cd01f657343f586d10d9e503417f85eb0f5615ac29a84f321fa4e041c282fb02ae07cc01480450ec10bfe0a487f30bda134c3c185ed02921fcc07d87eb0d9e4e0417f90fd0bd50bfe04a817182ba007c17f41498bda051c04a87830fd61b3c0548549020f02a40098783246a02ac866842d020e0e4412093d1113a472417395170fb63442083cc9d154e322a07dc01321921e0c91a89e30fda05a408380fb0b82124426c80ab028e02543f586e30da21b3c36690cd281a05c42828549029217ac3d584070faa4e04339815d011612bc25b852b1636343453e8c868a931e9c8d7938102ba008400f85b08293004c8668149085914ae2e087f323ce256448384110ce6134c3ea45058b82004c3c187eb0dc61fb4a0680a9255a17ac29487ab0976) (ReplayFast.packedGroup 6 0x87c10c8f76962f3b7c0c48f44962b2b8c8f24b0fa0ea3d82586c5bb0ae52c2e21b848890f321e47ba4b039df6061c7f1487790ee21e44be872b12352c0605c80bd1bb52bfe73981851e1d16562ca95429237246c7b441c5838a0822579c11f02523c02127c6cd049d2bc61a283411ffd2b967858ef906763c02571c01115c52a6e4b88cef11160422453ca9b15ca05fc4534ae59c8e05f471c40ed8fae03b419248db9cf23cf40c88f14840b21dc102817d11b625e43958f2295c717842b9457b989615ea570cfed1d522b462868fe4923b24745688e4d030a3b7a568c17f02fa390254dcee71caa0644793497992f23cca43bd0e31ea91bc639084b1011a02cc3688021069e1bc454d4597811a02cc368802123210cbe43b8ad11c7d021604280a482b315442cb8158838f43740e3832e8a5b0cb4296832895ab27b41964ad39dda3dc40ca8f2a8b632efc25d8bc482b305642ca85b10ee51056390834f08292b460c48e80957f01d455f4acd80de01ac2bc4ac3887e1abc55fc0710af10f5e21b83d729911bf637e9420957708e40e44a9b8e422a6a55bc44d2a7d2a9e096910290171a0433d8cce8e47202c3919688953f1b943bb93fd244d0a06a44948702b909e6140827891fb23f43994a9ba7664652287c50f1d223a4c1868e94951f2a6c5478ebb06223e5254dca8f061e0c3474f4a8f9f123abc1898ff693b3010c020803d1cc10f0600f89d885af0b5c1e04a85805a00c40158de0882b10548ca4a6580424a7a510c6750d02316a50bca1702fa060c78f4a179dba06247a144b1895a10c42584a0b889a12ba4f3c25913b3008c0ae462f8c5e565a4dec18d1c6112c639084b1095a115420a49a9807e26a24d9c03d00f200ac41180ad105a0b1404c4093812600a23a6c157005102b6056874c9363195c5db49a98086010477a49a5809208ac03b450f8a1e0c3c1888f4a92f713b44bd499d894e3f9a4c3ce651e66064477d497d9eaa39940c28efa92f33d540be8efa8317062c7388f63030a3c2a4bac1290256402a4b3c0c1016e39e21a1c49106851b5636a880492cb0afca814909818a24224aece2118be39e24a9d45b013201e473941c9808a072241ad487014902b641a80ac92a30e745af436386820d8a4a7c231046e0ca24a3c947129e030405d8dd4929f37b405b8e54928f02f406280b91bad24767968e5d03223bba48dce79030a3c52488c045019201da484c0b91cf1216621a885891e717f47f4485981aa216206ec0af01b9236e79e8f6902fa3c523e1c3c902861f0a453c1851dad226e10e90e091170074052487b81c2044a43ccf23030a3a1243bc18d030a3c7a436c18d030a3a22432c1851bcd2166a4394d280a7010c0294857856e4f3a426c41728e51ff606a84e08fef150c08d46f58dea372a3e6c6fd0f0a429a3e2c14329391f0e0d980768f1f1084a5743218f160c843b9476f84f63b923a9cfbf042e3f5a398cf5b04323d42396c30f06263e121c9c30f07251b3e09688788d83089cad646bf85521ad611582088d3b567c1ba883f114e0e4a34ac4e50bab1e6c2ea469389ce1a4a14fc2fd053d19fe1d683ab16a1198662181a72b4a2e2a32fd1e72cf607b231bc68114f915de173839110f615dc28143cf8bb60f3c0be81831c79176e31b83cf0bb518de7218ed3033e3ca2315c62b0c6e38942308e1e8c6f118c23290488c574114710846720b516c61ee89ec8b17087c1118f808ae3259c6fc89a48a9738bc74781911d1501a62d280688a931aecb06452ba50e1a82293c43509c1043e2e385a7088a043a282c6e7120e205c2348b0f0e5913f63d48a8489f726cc43b44df849218ac37e86e088bb1dbc22e41d580221d220e9d2e70fed003e022800e809f07d441e882f10be07540e9804f17f1136621a939c89a707040ef4491825604bc0988e92885b00740594407805a513213ac1bf0cc2012421c864321ea09d44d99484880b050c2ba440389ce0f6e3bc86b487a702041ac81a6879f05fc32f439b80e226721c1c1cd242e4774673437b8aae44642e490ba86df155c88c85c915e5071e0e3820c86db16acb0742ff85fe17142e48b0a85ff2c7c2e18b1285f71e743cc879b186908b62ff8f3c83ef2eb41768bbe8393033403b418f89fa0e6c67985d11a1105267ae900b0bfe401a07dc64327bd02c6226871d095d02ae47c8602812b0b943ce960c80d3171c0a695dd2635004e024822f00ed0046858940d0022433404a8d0d0156432468084bb00d2052400987830fd61b8c36680b119064f4444e910b120e03ec68890d50f4e2e1c61f870b058a24b4ad1873103d24b7c68540fb80d2004c0a490cd002202540588c8327a2467c4ae940d1a1a432432d8d008163503400890cd012a343405590c91a0212ec03480fb0f061fac37180a922fa1c2461f82ff170d025686480690022052405580fb012a004c3c187eb0da6433491a940d13c61dfc0e6818f01624eac1c681e50805063e0e693d1113a472467340b18f061fac37187ed0b46433491a80b119020f9467384bb121622c446088d3125211a42358a170d7e31d43d590af123a4082034c0110f06278c034928d162901a6034814913c643341fa877f0c4650340088b1b0156004c3c187eb0dc61fb42d184bb031e02a458f8aed039246bc58541c993c6265456f418fa3ce)))) (q (q (ReplayFast.packedGroup 6 0x1fc63408a9e8c4b18943f84c378ab2399a611c14b183d2fde3c88c388ecf1d9c6874be98f22582a595d67d20062972590c71d2a912b063b587d88a03255c4aa93050a012a3e3408bfc94cb409c7838521205513a63be8630815b00f40564397872e13a2178c2f101dd298e016926912dd295610c82231f79165658080b71cb907060e0805481f303e42ca49e7805a00ac6ef49dd844608947fd450f8a1e17fc54749518aae2542048c09113cd25462af8cb490db157c2ab8be490cb25b45328ad48c7b219431e8f09032239ba31ec193032e38ea116c22d1e59134e6f885ff1c41056639284d30c7a25340ac4205846a081203fc07b00fe376a432ce491e72067476c47b39e5a17d47a24159a856056239fd0350bf240f2009c43900251a7616a94fc8aa3036c39f8a62820704ac081411790da38b2000c551022e00040c785eb1b92141c6e045518aa2045e08b81d48d1337bc4328dd88b3f147c20e85628b3b0e946ce44f98fba1f643c293dc89d731a466681bd184506860d0969119290fc61f983f100ea51ba26dc26d0d39068e8b48cef06d104f609e8f9703463f6a08bc1170bd62fa226cd2b9034d045e08b86b6857701bc344426796562c820acc4d30575045e8b48116827b04f46ff826d1ef505567fc8fc106823c0a09ec26b04ce37d208bc457022e167424f8175291a247208bc13d189605540ac8be9093e045c0c5436b92a213aa0acc4f917d2136c4db817b027a27741db81550b3e1e2c6258117092e0dac15389cb07721364a8987dd0f6605621b5c3c906d64e842b893992bd526de06a80848e7b157c2ab8b828b3f312c5fb81090ffa05ea27cc49f17d1136e26d872508ae4c7226dc9dd076d0da6107939c827b277409e42bd84a20ebc15e413d8d6e133c35b836902ee035422b87170b3e13e426d80870e7a04f41e444db8e2e115c37b89b686d31adc560815514aa04f626a84db138204f487c836902112b0622b9531158130d631187e505ce55541bf4c278fca30da5fcc55712892fde03780730d9704244e046b78d6e1b2a5f4cbe91ede41842fa906697db089441246b78d6e3db42fc8f6897d32fa45f64bf581aa021a5f6cf730bf6418a5f4c5ef0be23db25efc6d10dae1d125eacc67037a3082595c3a516552ee62d285ab19812e9e2e683a5174d15262e285a50a912e9e9e89095267115262738548973f127c48e4b979e223c8c32b8ef881270f0453280f101252e3e76a8e45030a3c925c2ce4105223be25bcc71709692dd609f95f896e71e443bd950b06b24b525a1c5a50b5632fa59ec045009612b259bc71714151fc63f08799252e1fc2596d28b11f12cae1d68b6c9643329c1d08ba6962f10340144b15867a3ada4dec2af054e19c21d4c39d075213aa2edc5db11af235c0c981971c81235e726819d1dbd176e7388f0b03223cea1e7c3cf0bb6235c0c489bc86fb05341be4317862e2caa586cdeb1bd2064c70c4b0b9d863a3c0c98e8a862f0c5c8a94affa07a3c740c98f408e8754743a14833883620ca57ece371ca52b8e93b92b28687049c1a142d38b4a0b4a1e7c147079d041e2d4810689fb1bcc27e4a5d8dd2297243dc11f10f513ce21a94d0889f113cb21445588aa13ca326c0b70c992b4e37591a695871c2caba4039887600e24e1c7771385214645888509067030441942c9818e0b224fac6df13e9294e7f18f3303363fba43bcf531df2061473146a5875a0e9427545538f5621dc3eb86a5171e154a401cecf1006403a2a9c9cd0aa521de3d5876320f2154a405c43f0f9215e2401c3111f711f7e9e48638890b202c2424767837a30fa399d1352252332a15cc6cd0da60ae2378cafd058a2dca30ac385076d165e118820488b300b490242fb8e120bec9dc8732869f1b9437483f4840b14b40f340898e4e2b8c9438089027e52348eb91e5261e1c843af8573159a2b0ca82857909620d3c368845901660ab43f481670c2a08122bdc57b1e5a3bbc0ca8f728af72c5c0be81831e4112166be8cd288ef1fb43f7875f1005114e0b2891c86d70dac1e442a38ae25142044d2b30af6165c2dd84530af6165c242872701122b8c23b82a301a6028c44382e08b2f15ec2298ae3250e1c9c8f28b0c8af72cb45718b1515fe2c54229808901a62cb457192870e4e475c98787210af61d7c3b3861d08763c14378827f04ee09ec56986e1274e52142cb8b2a8de34d9c3ef80a48af7475c3b392870af649ac37842a3a4c60a8ca7345978b2e0c5e0c681891c81022659684530e4e2c540448a5315c64a1c393816915860812044cb1510ee02243938b1510ee15ec571831690ef2b8c2298b15165a4a1c393861d273e2c2c43b4b0d964212c4585d26b28ad2bfe044861d0ae5294e23e8b208b2f2cac57f90670a1a3b3a229cb150b2e2c345718597162a15cc529814308a62c2c2bc4b2f817a026a596cae324d62c549438b2c8b2f2b8c9358b15250e4c3c5968597165e1d440b94b2f95c64a1c58a926b165a1c9c2588b2102f5165e3938b150b2e15ec5718b21062f4a1c9358b2d062d165e5719287162a49ac8eb87670e4212c456685968de34e6c3784b2d8e42114c25880cb0166008422c9190865f0cbc72d4b2b9dde3dcc0cf8e5c95a7103c0464a17942e2b4a2bdc43b0af52ca605f80c11fd12c8621d86130af50df6273837c9633) (ReplayFast.packedGroup 6 0x52c550435184860bb43d081f90e1e173c43a8873111222641a89231009201146cf81911c9d173e1e283c9073247da2c4c047242914068d7808887b74cb42f5439f87324b1a19cc6bb0a010c0e866931907e90b0e57d85bd0e92155c2b981bd058633849568dc518e2433461589950efa334a161c5bd0e922bec2e58afb0b7a1d242ab85b70b4606f4161814b0606330c9568c668607052c3ca84e50fc6162418187890df22e0447785870d861cd41cf866707b60ce464f88ca8b131e54913839f927e231c9a0430398d64ab466a42c395f61e542de87490aae16dc2d18c2111ba252428d8c250f2a23744a484e50f121be45c083db11de23ec46585890c06231c0be915c837b004457d879b037a30ac2ac82c31842496c6d58c251852489c9aa869485872bec00881bd185615643bc879b0fc20b0c614940f0d162eb43a485730d261524181902685872bec2e78011037a30ac2ac879b0d2a4a0c4ad8c2511ba1e24946800c837b004457d82c3037a19bc2e787e1034e503c34590cd17b62e443a48cd305ca155c31189e0837b00440de81a71b5633020dec0110fe62bec0de839f0d1636ac3a485730bd631321cfcc6f146227cc65f42c395f61394008870905860e7c2ac85d48d2b29d4b3d91190732170400685bd036a27921cfc4e50f361f8451a8cc113e6496c6388cd3073e0bb4311877d2372255c89a42c38e122bec27280110f361f842e787c10d2a155c3a485bd254a537c66982c322711a5657d87090d291f062e784e50f361de42ac967b2506255c45f88f725e202d43e083390f1e168c0fe8c3c91bb155c2d288dc9737051c1694afb880625c42de8bd119de4a9460f90c92a3e2bec6578cb52a5632ca511d2ad18ca00445cd49618d021e44b4282f50732258453a4403802232d420192ad1971100e0088cad196e17342018cb31b5617ac2b9895120c5100e6568cb70b9a004465a967b12ae288c657925b080632aa511ccb7144631941d28011196a32b42e686811731288e65b8011196a32b42e6967b12ae23dc3c88a2313e632ac2018caf12a2489a201c8f7119e1e443c486f908052e6e6118cb48157139c2e280aa80d30904173839100d12e663c8933915034d5482848dda28e206c46e9437232e180a258d3cf16b5105620a8b9517421a045d14415973a2e645cd408f878a1d441e44021896202cc010808f08290dae540857a86330c641b54d1fa03216bc7058bd6850f09348ff8169050d32e66118c64991f0eb465c4b17874a323a14fc3af22fa4aa4a12815302ae2c5c14f474d82a61d3268bc79d1855289e3cb8a269a1319cc33d927e9a0f2eb40a58bda96bf2dc40a58b5e95031e7c18b47678ece320a221c0f10cb227dc221472587720e1a032c3af0e4a019239dca810e75124e540849282b32a040ac432195020c825faca8117e9024e540809281db2a040764279950209e227dca8109f5103e540840e84eb2a0413a40879502021a09bca81026d1616540858491932a044644475950211d24a6ca8112991b7654086dc8d8b2a04362498f9502263a67fca81229933f654095fc99f32a04af94cf5950253a2679ca8129e525ae540896a854b2a0415244a195021282192ca81064933c654094c099d72a049d74cd795024ec2667ca8127590236540808c99932a0487e46e195021b823b9ca810ee531d631b8c74998f32c40d349af83f221da2b6c93f0ad9140628090c4895f2a0438b86d30dbe26bc2574cb987562d52658cd1b188206f46434ca5994a395c0c681891c75329673d8f6a8d4b1fcc3524c95844a0b1a560c765158131362e4923a872f0e5c2564c358efe30d2577c55f189905c62d2817082672bbc0994595812e1652569c2ed1ae10d8e09183628c9b172c96043d78ec60f5a01ec03d0c99100e2d2840295371df45694a6b8b7a2a6a2d9c41b0b6527863d189e0943b1dfc5354a05805628723c7c6bb2c191af6016878e8d771af435d41718efa2812031c5bb00c503de07b817086c708641b1466d8efa19b2475c21f11d5324600e8ee4954f087c5534037806e0ee40c54c8d8876184c9ce4a438e4a290a52ac06100b61382000c573000126be2528717093e53ac3a2473b8e6e1cea358cae5067a31ea15dc6a705761ac44d7843d01611d4e52a875298ff035c1704b5796ba2d4c2ad8b5689271c5c37084930e892e3e5c78c7f1ca206447714c7f82fe05f471a4ad795ae31fc421422d845a3cfa578cfc715e23c2a642d029204e17e481246d58f5e1b54b154a9f953e322a029c21b00a508ee11d86b100e60dc2640c21f044e3eea63fcfff18f70d147df4c77861e3b2256bc12315ad31a658e82c51715134e2698e2298c317cc7f54c5d8f221e7462e4c5f8f2231763cc8c5a95af0cf4421449197862fc21a1c34309223172564cac915ae052c5634c5d9eb204a40968e96989f109c26291a9189d2ece06f8bfb176606f45e24c598e5a3a6c1868eaa973319ec3408b98989f109c2b148fd839a1bb4139460591fa1812055d28b01552ede350814b176d2f0e5e1814b176113f638984fc816b1dec05a4c3da54a2f5a3efc6e50fbd2de6022804b16f12e365c68d1703f23112595c67b16552fde4838a5c8e3f1e6c5fb42c38f460b0a22ec71f08b92fde3ce8bf68c6f30bc0a58ce88aef18dc34083990aed2a7e68e814b1889)) (q (ReplayFast.packedGroup 6 0x25e2009c0a101f6004c58c40a18432089c640942b1fa1024e4b3895d12ce254a031ccff049a24ac03181d9004e028c38186d7012616ec26e40938dae1c0c03193ab22ee1614a12824d125606fc0ec81c3004e028c22f81a304b6024c95392ff02ce058c9c289cd07de553c4a389d900e6105c39281150fba0d0c3a4887710f2086c87084d2812745dc157824d0e4a0ec41de91770e720934495823101461c0c87784cb093a1264355809307de2ada049c24d125645dc11880db00ee27644e980a308be096c0b38479150a0c5c8b081390886024c3a480a10b2a027c416811720c6403c3639068822f17342e38b8c8143389c6f885f51c45018e8bb89d301461c0c0d1824d26d627d427d80630142235416681570b0a1ad401483e90916123c0e2816702c641cc39283b1022e1d8c0d8411787d22a14381848b08be093412d8373214e10f44e590ef08aa127424c811d0dfa063c8b089a90f6a1aa457e8689022e1cc472c8f511ece3d9405b8419220a0d047754117817a045c04f88a5072507163b881b18932113a050d17703460b3446a80a3049a4dac27d8703211e47fc1de83b90eca05dc0b9910702124a840398ac1014211e4877942081431c0c97f83e900520284464857a83470bf40a991fe80c727d488b824d125645dc11880a300c616ec0d8824f02ee0fa43a64155847e0b1456141498e3a453c370914b0389046e2e5916a81f3248447788cf234a0c4c28c40f789ae1862053c5310a5e12ac36887ea810f1c3c0fc913e806b398c1a08e40804300448d783b3077a00842b98749006a1adca8f81a2806b0ef41d9802107620ee4043829d0e4215cc3a480a705da0e642d191690236051c04783c102ce0bc401a80f70e7a2544918889f228e0d742ab863681ef03dc8b081470e92055465287ff01f21dcc3ba814903ee100c1ae88f5233e248c0a58b82829318dc24881111dfa0c3c7434035a19a460c01a411b8e920b7c9c781330232046c0b9807305b609ec3fe822d029248840a684910a1e31da16fc74905be053431b85572c110b7e3a49609045a2e7c3d940218bc20a6434593eb01de11dc5668c8d00410aeeb4991d6853b179ca9682bb053a1c84af4864b28621da4217941527390aee3a88482853b0ecc16f83bd06d60ecc1d885e505b61c541de938f023507de3d1897a814f0ecc1de80a703ee179416f829c83ef0ecc04380a705b60ec41608399219a1feca8f940f0ebe168c8b481f716aa30fc56f8bb11842090c1c8838283ef461c2e092b111ea467c0fb8b5905062d420fbc243029a4c8493881f705062ed2053c01101020ef40538259a35e178415d40a78e9202041cc83bd07660ee404380a70dca0962053c081014e09668d78089219a3154619855b0b96418c2f38c3f0a2645a461240a7a35e02041868c390b962d7438582c1014e1cbc2238673144230acab786ff2105029e5ae82430582249c4929145113221c49ab80a704b2310c0a6907b24e2168ca6f430d8c660204340832b130a26248d78b5316ae02243ca902720ca3db480587f12a1a04b40d5830d043e2132195c6810eee0b04385872f1252249c49288b111ee2264438863903960b043859357014e146c12191af04b230bc0a6932124e20b8c1958bae84b31c842f3829d01b650c2043c3b307620ef41608087169e096460a8011219a306c60b832f18321c2c37286810e5e24a447b851b235e3042197d0cd182e305416d940f15b62eac37681cd22d2303c6d5817118250966345825918310aee04480ee84b30044866952d0532306c60b8c131296303a043c011010d046e8b0811b02e605d4011801d1dca0964667429d8bce120c8b0836a81df16f430d40939ea63f3c0c1818d1e62023c7314091845612c2043c0870ebe1fec1d880870f5a1a843ff83b9077a024486686a701262e541bc8c988127285c047832e8123021c3d7875f0766046498c839a810f475c1de83b107660d440488087271e20048669169053a16dc077870119ea024c15d9581081246bc08d440980460bc4ab786a10812069c6378b6d12023262204c42506f319ec33a8c9a857746bc08c40efa71e0e6c32c80ef02290a766778a06810f4e3c16d82df010d03be6488172810f1c543799169010e36ac049817281230ecc1d883bd053a1a8404890cd193603bc8b48c711b560a0c64440efa50e1c6c2e781a727d6037c8b48c710976246c9ce843d085e0de2048c3bd07620ecc1dc829d0d420d4404895e927d64334943871b0b9e03bc03980750812083ca11866923060f044e582bb171e16c445340efa50e4334a8686a32ade128c24b822b01de4f3c15083c116b619945c788a70dfe16c61ac85b1179502461de83b107660a7435092870e36173caf4891d05b64a1c1e080912a360bc4ab784a30e7517562a68b608b9f033405984a7003e508a14ec3b307620ef432987a1053a2dbc8668b690cee173c5b686a710f21d448d791c716c602245b3855b2c11173e8668b6905b6503ca8f85bd157a2cfc37681cd06b24a24530429d83f2194c86d83bd05820e644d780a70ea20a748eb8673094e3d4c5cb817d1e610d461d983b1077a011c02280490b060d443508993135e276a1a8c3b907660ef41cc80110b060d444f88045008e017c03089ff219a1ab44f7867710f10d462c180110b9e0d440a589aa8b9f) (q (ReplayFast.packedGroup 6 0x6a45808165008e247201ac049008e390401a80fb023a024401b8e2e8123011c720809102d6059472e817d1c9902466ed802b01f6012c73a801b0226165408c841f08323a147399385294a397c3198090823304740248047006a398c10c8e4102460c9ca394113823a03ec0248047006a3904091815f1c9a039c089884b112a43a408c411d823a38bc1878e6c823b0c041ea41198326004c1de8e7081f7011c720804b1cea0174030851d0a46149473e8e831812011c720804b1cea148c73e851d009200d473182190246017403080fb112615e43da8364822b4e1473940fb809639d473c841b0092011c01a895f1c82149474185231cfa398c10c8123064e07bc4128e5d0c1e27ac26184bd13f22cdc4ef40a187aa38ba048c0491cc608540238e41024600d40488e2f07aa0c0445a885b111e0d82048c311006f211443d40278a3a148c73e87d319b9001e1098007042e39a4009843d01b600da003c41d1cba049c2ca802b064e0864412881f107a20ac42d850b1ce6009c72f8311116a040c3198007296e4f72013c2350c864da49c2845f004e4e0c870408f84320d0442140858a16143473e8e7f028a1f4c309951480e70c4c0fa404f84da0c4c027404d865a1dac0489255038d004e0398f5500263bec01f80a11e66261c0c981951fc63fbc1dd8fd7024601340b58e050056127c7f48b29010a023c41688230d821d4c2c58ff1056e06fc2b7408581423ccc0398f55009a05ac702807b02da3fb40428fe8809b01cc7aa80130142261c77d8f3303263f8c1dd8fd701ce3aa40268e0528ae3f8415b830f1f7a1d4c69b404d9d5201cc7aa801301423bec79981931fc60eec7eb80e71fc20c3c592883d01f606bc02693a881f701cc7aa80130142261c77d8f3303263f8c1dd8fd7032a3fbc1a08fbd056e127c9e78fe916523e04047938c809b3aa40398f55002602844c38efb1e66064c7f183bb1fae3f84592883d105e032c02282130ea6162c113804d00ee0adc7f8825b04161a5c10240a180e63d540d780a1022a3fac07d815f15c210dc08bd0a30af904560398f5502be3aa40ec80fb80e629c2009c1350cb24e3c7548013025203ea009c01301f73f5c7998fe1077604d408a80f30712047409b8a5280274e3c0098fe901f610ec21a8f5e81f73ccc0c688371166004c7f480d9026a011c050807701f63f9408b88870a3a14ec28b8fe6822f03ec9c78f5e81f704d408c81811e663fac09a804700263fa406c80770426063441e8353271e3aa401681b1022e150c7f38043104a03ec0ecc5091fd903ee24f816f01f639920d8cfeb01423fbc0d687490bde3fb423c87b907d506b63d587d920f224f20c0c135008e004c7f480d900ee084c799818d107e22549c78ea9014215f43da818106cd06369c78ea912de3f82009c18d271e3aa40d489051fae3f840828f3312de4b8c0d685391fd6210447485431fce107428e80a1025232f42fc8fed0086011c09a8115004a007456a883d105e06cc0b78e05018201ec04c8a632936096c0098fe4835b011c9c7818d026a3aa40d489051fae3f840828f3312de20fc44a8115004a007456a92e3061e04a40508fef0332399406580b324ae0adc14f909d0ea60d9c3da8bb30b9a171c5f9418d87863f8c7f081051e6604d4050811525c603cc07a8389023a1dcc36a81370a7a06846308fee823b04d408a802325c63f8c1ba938f1d521e2c08e8f8106262eac1d59495179d04763c5823323261e141b840fb816e3812050c1b500e63d52042cb29293101ce0d4807312fa3bec0c48fef093e3fa4047811d01f602847f688f3010a06b4702885508ca596a050c1a900e625e405081691c0902860398efb035225e44be81891fde059c7548b031fc2164c05081b1093e3fa4047811d007e03ec0ec8ff10e8e06344298825107a07d418083131f0208cc0f183c1219a464a0f1c3010a5212ec870825b219a079a0ecc0731df606a44bc897d03123fbc0b38ea901c23f84050849f1fd207147f58f5f04a60c041898f81270a009c0f141c5828a18243e99514831b088410d8f8110ae3ef2042c0731df606247f781a912fa2c0c4bc80c926f2515c0b48165094a0adc15a8fed1d523ef40c682151f0209e4042847515a106360398efb035225e44be81651d5205a47f681891fde0324252945726f206c424f8fe9011e047401f80fb29761424570845f1fd610dc1f984df138102860d4807312f206c40c68fd7035201cc4bc897d03623bec0c48fef093e3fa4047808b023a011401f80fb014223cc7028fed02ce164c75488651fc22c9441e882f271a20947c08753044e06fca158ff103c6096ca2d8fe4836300b40158ea902ca38120c6c0731df606247f781a912fa047407d8fd7093e3fa4047803f0d9e3e04581885310ae1d4a047c41b133901ce0398fef031a060c7328f33035203c44fb808e80e701cc0d489f7079106061878fe0822f107424b8fe680e7045c7f580fb004a007407480f11e6605fc0c08e651fc60474254849f1fd217fc0d8811900e601ac05982b50e523d7a0d8cfeb01d2009428e85450bba33ac0068f5f01be313c3c28d52822f24bc08b411d818a127c7f4411782723fbc0c186591e6503ee09081271df64e3c75440a181423fbc0c185f11e6605a47f640a18352127c7f488f30bfe3fb47f58169125e) (ReplayFast.packedGroup 6 0x12454e92c9134d00ce1d889f90b06017c030814913161c8440287a70d5e00ca08ec11d03620e9c4fc41b1823a0e642c1805f00c20e7c35783a70067160c024804513fe00cc4f8411d873204740a489a7031b2cf439085e70bd217844028115133626644cf87a7132e144c4d54149857e0d2c67c411d8b06012c0248045008e017c030811d031a1ed435781491346001c0ce8b968293017c2c18061031a1ed4357811d0291063608e8399031a4b1c4d5418d87420e649638a1e829305241d08a1a82930e641d081488303178459e41498b06012402289930d4200ce33d8032823b0e64025804512c90466008804500960e5c38b87610092017c03090cd0d5a54dc3384115809601145054113802e00548f6410bacf61e445404107a512155c52640cd88ae16640b19098815f05dc5a2817a814f57fc815400f8f621c748a7932d2b4e08bc21f800f0ad202bc0db807723f212ac0668bde801f003c4188139265a5454996800f19ae20c2007d32d087e453c11787b10e3a569c083951500ee1a6429980a709a2003c90e8316820f14cc27a914f0f621c74ad3806b028a050c08384ab095a1b444da82070119041e907932d12321d8c996914f0e3a5604625844d0df612d437082b30291029e3b180a6815f4cb421f914f045e1ec438e95a70ace4a142b49323036e01dc25584ad0d661b4405786d9279e1d8c32840fb81aa029205fc78b13da1dca050c0a3156d027e33a84e8813b1bdc1678ce3037e0a12048c091179a43346008083181a02742de85b70b7e037c5f88bdb029a041c8d7886c813b042c3f74083a2ae042c04187c701bd020e0418957119e02740488bcd074a43346008a9720da2fc4b128be4810702445e683a50216433460086270cb6301c0d3871301062f6cb0a85ab07ca2a5c5f885b72091020e2df86f519e6133c04189cd095d02768b48bda8127139c22291108123042c3e38093169602441da8c0c8123024c5a5825101be042c4e789f311da2fc41cc80908127273c04989f317e1024e14680df012630341d8891f284a2eec60382112135024e40a8091a2d22a5c5ed4085a31633f424a82bc80ff0ebc22e924280e717144788959142a161a02bc3b307b20924166894d0e460a12029c12d01862dfa027c14d06ba22840ed40378f02139c3ce82e5067100d617c832c804f188430e8cc92941001e73680071cba009c0b080351cd2011c1dd85da804f009c1ea8ddb000e3974013816d1cfe00dc739846702be393403f80351cd2012473183010646164472f4037800e3974013815f1c9a01fc6ed80351cd20124731801b00c200dc18083231cbe0fac136845f013900de1ea80279bb6001c72e80351cd2012473180471c82006402f8e2f023e013c72f8027006e077c906825b00a601ca01bc0471c8201247318e2f009e397c0038e5d006a39a400c801b00be018418081f5107a20bc01b81e107da096c22f809f00a702fc02940379c5e011c720830103ea20f40248e63009e397c01a8e69023e001c72e804b1cea0c9c3218e850436107c5628052804f376c0038e5d006a39a401b8301004e09ac029c3bf002500de0238e410092398c0278e5f006e4832013ce73008e39046ed81f5106e20f4459882f01261e1c0258e75079a10640238e41006a39a40248e6300ba185c1fd947d004e3a12027c26d143100de73980471c82001c72e80351cd2006402f80610c66013c72f81df0a1a142c73f8e7d05161f4c3e64007809639d40248e63008e390400c805f0352048401b80531cbe077c906825b0c6602446ed8b0107aa38bc0bd80731ce60f34042821b042e015c742801308be118c73c80070aa2184c73e4085809639d4739841904b6011c7208121006a39a402e8061064e4384231850b1cf239f404286130f9a15f2039c04b1cea012473183270c863a1410d841f21c2117c0394091806e014c72f805f0032077c05180a1008e06a40398e73123a14340b48e7e80e7006c03083ea80a700dc0238e410242012c73a80491cc6017402f802f042a014c739809107aa38bc50c807304b620f442c81ef1cf102460248e63006e011c7208ddb04da286405040538092398c10a802f008e3904090804b1cea0c9c20c80531bb62c0413690e1103e2864233882b1c5e39fca2981671c99014e0298e2f006e0f52029c0491cc6085401780471c8204840258e7500ba016c02f8061143201cc12d883d106a07bc0488e78806f012473180471c82017402d805f00c200dc71780531602030c48480130226397c50c825b10b203ec41a409188fa0242089c05d002a017c13d876f10b203ee23e8e730123143473f40538602011c72080371c5e07d441e88af105e20e40168121035200d4734804b1cea0124731805d00b6006c02f8061064e014c74280911cbe0c7407d881f270a39cc1e681130c661e341f3808508be39e441a84631bb5044e0248e63042e004c01a8e69009639d400c805f03c24d4412d8ddb0126001ca8787d31cf903ee0258e750036106408a40918602011c72080371c5e07d441e885f005a04840258e750092398c02e805f064e08540dc8ba503a207bc4128ddb0c6639e420c94f71ce500de18080471c82048401a8e69009639d40248e63003601841918e5f006e02446ed826d174a1ae442e8419105a39cca58809e8123011c0d48452806f))))) (q (q (q (ReplayFast.packedGroup 6 0x2761d2865a80e700446d4809d0e020474644805709ce01542e285a500e631c496983a308de0b4c8a381470b0e11040c240738b4a17143848445243201cc08c8c9a823b02740488da9016a04749048748830b015438485bf01464a9c0bb84b703524d3a08ec74905ce0154380825b074a196c4ac89551132047466085bf01464a8c91a92d31a1e2e2c31186e52462091c0a3844102ee05e4953848f035e06cc21a8969006504761d2865b12aa22644ac8907102e17343c08a6d14d20b9c38484bb0b564f54223837b03e64d3c339822519d215842ae81ab192a208c49d9231105a2074996846b1a2a13fc31240b58e021f1a04ec09d155a1d8c2db80550e02015c05a8c9715dd02d63da8791013a1c043e38057251206042db87f300aa402488a85b50b8212dc00081a929b1027608e809d00aa1ed438087c700ae4a240c2967b060a2bbc4ab88f7016a1d9c9518c20830b1c042e68056823b027438087c700ae4a242e6805515de4a0c5e992a317d50276380809d023a139c9238056823b1e4402a87090e021f1c02b928921f617149418bbf25462f1a04ec4e70ef21e4402a87090fc21c043e3805725122abc2a485a512ae1d6450740558e02015402bc0110f8e1d2202ac11d0e02015c3f982db2632547c16c8765050e015202bc11d281a1c0404e95392a3e1fec86682bb0ffe1c5402b82db25864f2c21e84970926092c0e092ed126e52040b783c8813b1c0416d931905b202a402ac3b70e3209248e5918b050a0154207809c82bb17b40f8411da2d200440d3811d02ba4ab46d48149190d0576866811d0e02057489e8d0c82bb04740ae8cdf197e0606b1281bc82bb00440d385ed25120474040814b02aa425cb1784d916e62f2a0aacd1b12660bbc3378244823b00440d3811d22d205242f6928918de171c4a28a2f193105260a58080823b169427380110152069c3c886930b8a02043bc878f05c60cd45cd91fe823758643ad83a525b504662d384450976141208ac1b504b1003e2ee800e817f177c943400f8826003a003c007017d01fe003807e80c7001c0314001800e0002089c0070f85043e0038d56820f001c16540b1800e0fda01cc0070071024e0038288811f001c5094077800e2822030c00708b5017e003947880bb001c4e3405b800e2712025c007137101260038934808f001c16e4029800e00a2019c00700ed0066003875c802f1ba40aa40158f7e24a2003c149002200543a48019020e001c02385c9006612dc00b8a6f0b4a0dec0d3951f0b7e43340de89451529005e00a85c900ba016c02f8061002e168c2d281fd2a3e26ec9528a67060a296a00bc779006612dc00a85c909ca1e6c300801706f623ec47c871111ee4a2c4cd87bd1422299a023c019002a00cc25b8a4d147e139c2d287910b8a01165968600800f00643a48107002a01242e08007149a36ac92d8a4925062912003c015009200643cd85c10e92041c02e803319ba12dc0228047000e3c6c0c2819d18da181a024c0190e92041c02e803319ba00542e69062803300640238049008a06d418b40498bba00660199169066e1fec52a4017a1761fd200ac019009206d40258017002a011402385e10d1e192c1d8815d079d012600c8115003200cc30b86110b1229440258047009209bc788852120a501260228007003200cc02386110c2e3c6c0cf906280371bac04940198032160c019804b008a46bc32580b1099e43342c786f3264a4834008801b0e92291c5228a2305de293200dc0610b06017c356801b07da023c2e5804914be28b45fc8a8a8093012c0249203237a047451c855b0c6a4d8a047ca59145229dc3a485d10f4e1e0c3f3403b8246023a00cc03b14e62a2401984b70096012400d80610b4a00642df8a3d14aa0fac22286f3264a433454c84ef07ca447c3188fc92086294432b914f1549006600c805f19de07f4952898103be275c54c81cd1f6d00ee544803300ba005c00d80610076178c05884cf147a1bcc2db932507d6163c084836c816300cc02d806122d2138201dc457151200cc02d806116f213842da8a510b1e046a019c149023200cc0588b3d14f62ac401d8529143645a42db8a31021e299a058c033009601140238149007602c418b891d0b2617ac3b083370fd502c601981190292044c01d8045000e012c024804702c605b40b788d70bb6236c1dd83bd01761d4c2a5801315e61cac0c084b9083613045148913016229e20c0c045000e011c4d98de9032237aa089c03b0096012402280470302044c0b185db077a290a089c045008e0c5c0c5891d075e044a0c0c0450096011c0c6891b030202c434f418d8096016c02289ad128600ec02381630bb6236c1de869f002645d41628980830301240228047150621da0a4c1b5022b017402d80170b7a25c48b48cef0d9500ce08c804b008a12b40a481810066017402d8049008a011c02f80610e42179c2f481150502176c46d80210766004c0d884bb15f6277c0c68996836301240228047148227ac4cf818d82222e120a4c03300ba016c023805f00c2286c59e85e70bd2299c524828127ae27e208ec04b0092011c82a92030a462e5a019c181076205240d8818d03620ec4019858314f22cf439085e70bd2201452f8115148e1e9c5168513154100ce1d88033023a012496441b187620524019811d0b06) (ReplayFast.packedGroup 6 0x255c45f864d19d21e2c17a866300ed01be86692d9015200a42f68791251202144ab88f7244e0744577806f0b4616944bb8cba80df1e4403740858f2244d45068c8e80df17b49448779119e23dc91390510cce2804339835312da03f428a85a109ce33949968d0a80cf1d242e285a509ce1c240418b91012a30ac90c8c548053071c05485cd038e0764033951f0b4602a4014839903b500a60e380670ff61d943b190cd2a3e16fc37980850bda0044956942507120e1c899815302ae058c0b386df2c2a00a41e283dd00de511482541db8abe4ce45cc895b0ce6206c30084b722d907660e3806703b24334a8f85bf0de60214a0780550152004495680831982077458e8d0f17161f6c388890320ee48e20ecc7fb0eea1d94866951f0b7e168c3798085281e02a400885d302aa020c0ec8a9712420e644778389070e076c4678163078e1a7411e8a2b064e28ca0edc3ad173907660548011006e30aa0aac4e70f22157c9458045127e12dc828867322d9019e0e385ed01521f8400881a703b21e443bc855f02aa139c2a486930b4a02ac945804505c60d4c09688cb127e031495480670a221454828842101fa0c1c113832d13922d24b3285ac82ab02040e38011034e157c05487910bda4ab45b9950b17de255c3c5958311ee2d0c65f866702aa0d4c686896d0df203f4ad541c780aa02a4008874900ae0a6434589bf251a06d44b885bd0d9a1b4c0d3875f0eca42d414d879125520e640a3808103b632fc5c48bef1a1a2c6c1e982e50fb624044818d13110a42a481b81c683b71e443f084e703b633445ec8b7b1262174c4aa92be83b716a477f914712b62fa401b8b4880df01bc2f541d3959e2ae4b328aca806f174c01b40158d0200549ea40658dca037c62e93d5199630ac66c82c103a644745be81e900c907462e981d0836f02a464781b683b3174c2e68d0483a3173468041c7a8460bc4335823b086654341e441c183822c1cad18c2a838319ecb3e8a5d15b906e60088b1d07ea2c6c0dbca7512b24724a9a92b525120b0437287770d0218e40e5838f0532561437841b394ea25648e490cd176230fc3bd86e5151e1a04a9a8adf2b7e18e20d1c0111885046633b867b193103de0d18b67023206cc5b291691b56496c5b080f716d906ce0078b6303462d9c2e1811922d243345b08cf716d1068e0c6878b0232003c5b18795281e10042dc8b6d16d230dc5b0418d831a170408c85e116e2068c4ab967b0d162db20d1c8bf001e2d8c08c9695169d063600781190f6a16f402a868b036a186c43080af157e292c1e440f7ab8e2da2007c18d02321ed40d181b3001e4a2408c87b5034606cc0078b67036e42845b286f30e4e04643c88991131a4a943f48b690eea139c2d280ab128a4a2c2b68044801f1bcc81c91cf04724a9407b800f287506de0d990a10ba62d920d9c1b30b7a2d9a0d9c1a30a3a06cc38686a116d64f9cb45867316d22d942e285bf0ba906ce08c87910b7e16dc5b090fb16c9068e0d18b6d02320d7c5b287090f22174c896829916c1068e08c8b6d16ce068c33d85cd0215068e5b3811916da14743508b6b2d1619cc5b285c5021506368d78b70823300445b740a18ef21e743f08549066a1a4a037c455081a0fccaec806f128501ce24388d10a31018e0088a7e80bb1df492e851080ab460c0398063212e015438080a10fc21c240088057219a33bc0c681cb066606e402e839918ba444c4ac89572392241c47b81b327aa04648ff905105c62e442a48cc0831b33bc0398701219e1d9498c405d99de01cc8668701049a068c0e5833303720e640db805d023333bc05080550e0201cc86687c70022018c84b814702d2046447f82c1031a1c7c39941b9a0e6423c9bf8be102c60b5a0dbc673219a0ccc0db931880bb4eac02e41b78ebe51fa0d9c485152e339c2e68aef1a1d046637386e502320b4c662418d8e12332c3998929124a1d2c3cc88b120ee18e48b885d3229e342a08cc6e70dca32ea050c0a900e701cc08c80a1031a1e245568011153d063602a8073023202840c6870100ae028c677419f9806571c5ee418d823201cc0508701002244f468e40a38b7e16dc68895c71985028605185bf0b46028408c807300aa1c0400880571952024467082e70dce12ec273857f03ba575c84488f5012e467c99092d11751028e05084e70afe046403980550e0241bc9528ca91a76015c2d280a319c24b4c5d48c630486077480a40a38afe077490c40a18e0202843e380550f6a06ca050c7b5023201cc05085bf14fd02863da811900e629fc95280550e02046403980a325a62d7c38580a127120f7c25b8a5717910476ab08176823333bc2db89e3016a1d2402a870102320474ae391af033e063428990cd18f1067e02a89e3016a046408e87492b8e16dc0a5819f00aa278c05a81b38e9206c625d81ab8b8e1d5a0cfd0cd187d06368658c82823b16fc08e41198b7e278c02a8091023204768d782c282331e042db85a313c602d43a48055097604746448445219a326c90c81190b8214aa08ec7810b6e278c05a8749031a28bc4f180b50e92015425d85a30e4e1c040cf811d22ca1faa0cfc05526321d7c96283992b9506368668d0f0c46062e8d78c43132a31d20c2c4bb124248648b98809193504762228b9d0c62006c3398415265a1cf208cc6750c61)) (q (ReplayFast.packedGroup 6 0x15fc58982ff17f101de339932d166a19d4a068b3880cb1bac0e6817103a901760e685a90fb625cc48581471182234c54d4041808200a402e890317fa0154584405d808200a427386230fc60044670848d185901062a685d10b5200a43bf84450c6212dc02e84e7155215542a685c10082493c94440418fc6139c4bf854d0b522aa43bf84450c62030425d8427180a240c8b98eff1216234c28c807f07ca03fc03d84b70b8218a4311856311ce237c47088e9116620ac04c819b032a0104032882905ca0ba403b83ff07a2280c4064077980a240c372807680cb30142b188e712061b943aa850300ca1e9403bc70729c2097caab40658aaa0d54a6b924f150d010645988850dca099450e8309061e53843d283ff06920f44020880d03d6016202ec05d00ca1a2c66f405d80ca0174944806f8022338202ec06500de333401485a5146e28ec273877f00aa2c2437681cd17fa0174481890b121a0f8c1f091731036234c43785870a2a1b24225810101fe180c30080c5098e16b446288c3101e20ac17488272936085c138406f8b8e3332032c4e700521dfc22285a912fe15346028aa90c62242c21385f311a601fc037806511ca174465e406f805216a4273877f0a9a2aa42228631096e15542e0924e80cb030445b84c8805318cc5ee84450b5213bc273802900ee17040328aa90c621554033c4b7249d01965ee802900ee17b4273863309de1bac2d483e5088a019446888f10a32144403f8eff0856567c42088e900ce11a445e88b100de56142e8856280df2acc014406797ba00a403288f11dfe234428c863309de01fcacf883d116e20e41f284e70b52144421585ed13a22754033881f0d0a1322033c4b717ba19cc25f806e80cb19cc37585a907ca11148e4881719ce11a499d82210182019c03e826326ee0192033c3e50dd6205c22285a908d212dc311806680ff139c2d483e50a3204ac28840778dd616a41f2844513a2275431189210a9a25148d288f111de19cc110842b102e233c234933b0a3212dc060812b103e216c0328067949e121c3828741181501960dd8263039d00a65ee8bfb00521554944855700ca02445f385c10f56019c2a6402997ba139c31984ef0b52006c55484b7005219cc037d16d181501965ee8bfb0c6613bc2d483e5088a1554944855701222f9c3d580650be6324c033c6730f061f52032c63317f6155c5f3928901221eac158923d17b901162d4861b0c3a155425b801a806f139c12082e70c5a0e0444e889f2392451c1bf850d0b1900a65fd84bb17b9005e0548011002e1d2414c89bf008a25c404180291a1e334c2d4803718a900a602280a90022005c3a48299016a00a40338b1d00ca2e2c1d68cc107ca1c24393808306fe240c946907710e21d8c12e8ce90cc2177436c40678c4626fc1a780a90e12004403385a907ca174c49091a511e2451c40b8a4f12b6098c8628ae680cf0a640088b0700de2df4162806680df0a640548011075e4b6485a80831856168c01b40678152004414c85d3160e2df414c80a90022345c11f80a9075a0a6400892bf215625640f4891500ce3364a918c2a80cf0a64054914f0379011601480a90022005c3a489bf053202d41a7870900de019c0229535224e0b8c954867e80cf02a40148011002e1d244df8299016a0d3c037896100ce0b0403b85d30d021e44384967b060a44b44ac81d317ee2d02037c067015200a43c88011002e1d2414c80b5137e1c241fa806f05820b1403b966316ed01de00883af04a24b6447683c3078e075c15c406f80ce139c05487790f2201bc1d792a9216a0b8c2d185d30f1d01be0548011002e1d24014801300ce0a6405a89bf0e4e083ca8687910e12174cb3d912d12b22ddc33f910b122a241c0e095990379019e05480290022005c3a480b5137e1c243938065191e06dc53a81b9187e2e1c4ac82c5047e2cac337910b052e342c12a8ce480cb004400b8749075e2502022c7910fc21a044288268802f00a405485ed00de433400b9289008a019495482e300ce2ec45f583ab1f89019e2f6928900ce1734941406796e630fa032d0cd005202a464781b703662dcc5f540458bda4a243bc87910e121f8427385a50ba62abc2a480450156042c941895912ae25543ac82e30e56442c8a28a0f25524c0c4b18b46802f01bc86680a900521c243f08011255a07740418b9100ce1fd44ac895712aa47248858907119e451400b84e70b4a152451593030b0e025417182eb05d2051c224844b25520e340f689fd16ba3154126881115ce219c52e892d02b61a140ff4017815200a43848011255a077403387f512b2241c48a91c900de020c86685ed1a1e005c03b8d150cea056c03292d3163901de0088055163a1f6c03f8cc0802f00448668d0f015200a438492ad03ba019c3fa8957117e256448a8b8b03460eb4a91864d1a2a33a43d8801700aa2c7200bc71d002d019e008806f015200a43ce8c4301521e643ce8011219a17b403b8c5b00ce01fe37f807e80ef02a4008879d03da1c7c62f858105a501be03792d9015200440f681fd00ee0b4c0a3934680ef4b64054802900224ab403781dd0cbe255c45f8959122a43343c58d0f18862e2ca91864d1a2a33a4049807707724c64634801280ef004403790cd1a1e00a496c80a9255a077432f8959122a2e2c62195231a2a) (q (ReplayFast.packedGroup 6 0x10c0828f37015a10ec06c89fb24fa0094011801d01e603a400380e71d7e408420c810f1ffa04a407283bd002604b4a3b8f9f0a1a08a42be90291f862a8c0b781e51c2a096c502412d906e22cc28b40e5a03603941e1410f826a033493e80f3015a10ec4c7857c81cb408c11b80b1129e269402594291ffa40b47e191fb067626c2056c097019a14ec81190250836041402185330a7a147409a8891271e00940798ebf005a03941de8013018e039c810851711720eec7fe80ad02520162073c4372a9e2a8c2be40e5a0563cdc0cd901a819b502c67d8f37012e40ac07a80e5019610b457180cd031d03960cc8e6c812f24bc04b40ad9ffa08641118227043e02547e18fe1205a3e7c072902081331af43e29020812f025c04c81451c29026604c816f02d602ae75f80a7204d026e24f9024812f409c04c80971c2a05ac04c816f2052142475f40978156409c04d90230a86025ca46802b1ffa409c09895fb01ce129c04a949f1cda207c22f94fa813702b479b807b005602ac7fe902702620264021841d021e260c4128821105a20f445694510136096c22f938f1d7e57ec28494772b3e40a47cf83010c164da41f8942b251240b43198fc30cae1a32087c0ab271e0254afd40ab81320eec80d80ab1cda02b40cb8f3681b70efc7f040ad820a0262055c09925c6026408280cb026e1d9409a85390a86409c81183bf0776010c009901b071202ac0b6816f1d7e279c095849f292a4094afd810f205a1d1c164872b051a099a055c0990a72409c09b875f026a14fc81485091d7e03a41924099813245847b080ab125e488479b817f029d02ae04c9403015a408c25380ad2046036c81380971ec202640a98327291a02aa06dc0ad204651ec79b8f6102fe129c73640ad925e0264a469027083a3d84021809902a6500c055cebf005a3d84813812f2bf6214c04acffd043e025204ccf6102a614e42a18545204e408c021841d271e3afc01680991ffa02b470a80db00a614247f09029025a02acafd4095812a3e7a096c45f2bf611e423f8473204a20cc73682a51191036e813841d00863d8409785ed244217ec814812d01b611e4afd412da442127c03c40db9ffa3afc016855101b640b4b188227104222b4afd95d90a4e18cc3938690815b02649c78539204e3d842a280ad244217ec24f90291cda05a40bf8f36815b3afc8138509205257ec24080ab89f217743a440a78a1240a204cc0a7026e02649c78ebf0a72409c2a19023083a010c7b0812f0a3a054c28490292bf612042ee878b197a1d2447287cf0f0a40b41f883311f3d029e04c938f0a7248844fb95fb004a13ca04cd38f247e05ca04bc427092e409203cce6d1ec23ff4009817f161e029c79b80791f860a440789475204e39b41118f61025a1fdc811841d015901e60789475204e3d840098079012e00ac11180c30cb21fdc8118983015620b42f692212996026422f825b0ae2312c8c290f483670654815415ba6ce09dc13f84a081fb127c815408b82d240a2004c0fd23f63ff41838f07007e00b47b0812d1b4e36940c38b0f0312406c8158751093e004c81280c30446054443d851d10ae3f0c045828d059240b4ae7843f046a44ec1b2825703f6244444784b900124dc470a408b8116515c05990bf0c1205ea0a8c34110ae3f0a04acffd0432088c1138fc31fc2025481640e780860c9c03ec4a7204500be091803f043e00bc0e5815f02d63cdc70a80e7028a00ec40f8fc3105601f41514145818202dc0a84117828a183c08b4147805e10dc0a38f6102a600fc0ad813f0af21ed40be8f3701d61d0c0848ffd06022a9a0d1cabb161d056e75f8437028e3d84090803f0396054c0ab8145294215e481683d70f961f4419894c90ee620f40c3817d03ea406c79b8301070a18ba0abcebf03963ff48fd938d0e9d054e06280b902a340940a7c49f1cd9051e30784048203057c0ca8f3681ff058c79b40e581ca08c407480eb280e0aa415385da81cb02c41ef95fa816b031420d94ba8157010c20e8052809708c40254095a70a009413a40938f521ec42bc4085a99a15d2041c1bf295101fe21d937c80fb08ac0254077823e00b401f841d152501be7608e8d032e38aa001c0c50005014601f821f0622101c0fa8051107a002469840678d0207343ef4065a2d200a2020c57f002e01940208ca709ce188c3f1801119521a044d08c1c80cb01045e7857f002d01060208011181a052c5de404180521bfc02b8055002201a459d814b15d100a602a8028806f0394071858c80530104014877f0c461f8c05484e700ca28ec51b8b0918e61bb40e682e707220904033806f242e4a4c139822500ee00dc04d8101105a0c6c3168863110221f40a791c9112e20a431d93d107c2203c4138347051e01fa037c39105ce0734273877f10d621fc61383150f6e01ba03bc24107220b9c0e686ed09ce1dfc411882d00ee01f4139886b10d221fc6138897062a4f443db833f08b101fe32a820080fb00dc04d407784820e4417381cd0dda1dfc3168a2502a2026a033c6870cf21a0c6708cdb09fa337a01bc39100f6112c01b406589ce010401484450dd60f942d4806500ee07343ed91a50cda242c2e085551182019c234407780520104032807700222cea03bc6730d022ce437991ce80cb19cc0328b2700fa4cb403b891680fb) (ReplayFast.packedGroup 6 0xc78380071d7e047c016803f02c605bc79b8e15032a06440c980c1205639b480d94b5077a0eec81180131ffa106c1118157104a02647cf88490a3a054443d402b80063c1c0038ebf023e00b401f80490fa6004c81680c708522fb2013c43b004e1e0ca069235243a002a013c43b0afa050c005cf6100063c1c587818901f9001e0058097000e40940018f07032a06440a7902a800f002c00380cb1cda02d479b800303223c1a003c027016a3cdc25b8007001605b4017860f02d62a4470a9021091218ac03d80c10842526c57d882b001605ac70a802b0276000c783803f021a064c40f901b04260ef41dd8033002610fc4ee402f800602e2013c00b02da014c81384271c2a03048148465096e321405a8f37292e20b447180031e0e409c092800b036a1d2465e8507004e4082003c02f00b2002c0b68006805f0164810802f0862408c1e6843b204a105c005815f1e6e14740b58e1500f622aca4d402f8016057c79b8059204200c428e80031e0e00fc0b6902902d63854233819520561b7401c81451ffa00bca4b81231f3e20b4411804b0446004a02cc00b00063c1c02c815f1e6e02f430781b2817b002c02c816d21462dd202cc00300b202e6815800b02023c1a05ac15f0015025e0af8f3680b3000c783800b02be3cdc02c80970322053a04bc00b02da321202cc00b02be3cdc0298e1500063c1c813851d0322064c736901b0bba002c049802b00063c1c092803f197a0ef41dd88e9093e2ca404a80588127109c04d407982c23cda029c16b001500e62118419204e14d4811400b9ec2002c79b800302fa3c1a013d02700063c1c28e8523004a408a005c00b204e025c0018f071ec2048401f80eb02ce40a42fd81651c2a00ac05e8187161e406c24f8751204a004c213846500a63ff49d08f9f0ae2226a005cf6100063c1c05c8027204210dc04b800b0c1a40947b080ab0c1204fc0018f07024200fc0b280eb121e3854057802b060200e43a185791ffa02543da80791016024c27b902d21ba10a47e18821112a0d8a03cc437027e15e43c580031e0e03b419093731f3e408c20d81468073025c07580030a6e175c4b5916f161d009e7b080031e0e03c404b800b0c1a4094304902908c210840188f61015617b40018f07024200fc70a8177015e03ac3c58187161e406c3a8801300a63ff418f8027274240b42b8822521c1002e0018f071ec2039c03c8749027e025c0018f071ec2048401f90290072409406280b50ec61da429785751522105c218843f2042408c81687d700620f34230800b1f3e08846998cec816b01e43a480b51ffa33c43e58324816b3d8401c9025018a40a403c8749027e000c7838121007e02d404287c9082e10dc8169021044e00c423094ba816b00e4812902900f204fc0018f071ec2048401f80c30aea2a44218843f2042408c816803108c2089c05a40c39ec200e481280c500f21d2409f809700063c1c090803f0a6a15ac0be90231e6e106c0b28e15015e00ac3c58b7f01da068c7f0403980f21d24006813f012e000c7838f61024210ec2ba80850a5e049c7fe8039254203ac05c4039827e0c043c583210072004c2c580c307f901e609f80971ec203bc81485fd204a10ec2ba80850afa14bc03c812799e20c9203cc13f1ec203bc81485fd204a10ec04280970afa049c70a80af093e1e2c01c8078824f000c7838f6101e3059405c40ef9ec2000c78380e782ce02e60be8f36812f000c7838f6100ff0624815400b99e24e82003d029204e141c81040038016001c7b080972056000c2fb85f10bea40948149027027201fa001c0030172409a055c0c501564092001c007012e155407780071ec204bc2aa800b012e40ac0068749291a3afcafd850920520094811841d0a3e167c46f88e5116622dc1ff83fb07964dd40019024804b47ac83c9373285a2c82005c0071ec2025c81580250172409c2fa800b2046151c2a080e7001a57ec88380df01d21e2c19287d881cf002c81185410a8e025c81580071ec202e481385f5004a1474073845f021e409423d847902ee05ec0788749064a06b2087c12f018a003462740e78016527c811400b800e3d8405c9027025e025c81585f5004a147420e8cbd11be2384459882b0a2e0fec81083cb0016039c812843507d63d8422f847b165e3852073c51d0172409c20e80071ec204bc0128097205617d465e88df11660ffc1fd83cb0a2e408447288b70007031400184c9098a19f422f93012059036632b8fc28173001c7b08097205651b40c18f36804b14740038f61012e17b401290250c3e031429d90230086106c9c78ebf005a049c06c94bb00b2117c45c80b881b3001c7b08097004a187c2b281392056084caff818303923cdc009923f04463ff205cd4c7292640841e59312804b001c04b80ef0c264e3ca3680248157030c05e80b91fc2385473684cd02b500960ba80078156057c79b8007204e00948128427012e40ac2f9816d02d640a470a8465297902ae0da8007004a025c97180ab020a3cda055d0271d7e04ac28e9025084e40ac2f98cbd11c220e4415959f01560c040b795fb0e9238540d687ab01822ad41df945108be15c494e83f10c8a1922012c0d9000e05b493e802526ea57ea06cc007271e02aa066c49b204502b60b180a6800f06d409a80cd0a3a14ec29e85332046)))) (q (q (ReplayFast.packedGroup 6 0x6d41de80b1251240ea011d0cd00225432005c5970a5a002c0484009802243340048005036a0efc1de82c1035e01540ea91690b2e0ca4005809115921e5c11f8023008e00ac339869b010e2eda015c3bd077e06d400290cd002201540ea91690b2e0ca40058ac9004606bc023802589aa45b2011c59701ae31fc107836904724b2c1f9802328ae0584052816f003a1cfc93e863c80470ca42cd8d1e801303dc0018005001e0efc1de8055219a00442cb83290e5a052c048400581ae0efc1de8025001200140018023020a49f400e80f301660e247df8f351cd20dd414a80f680470ef41df80250012001463d8f00800b1ad40029425123e0ea418c4009800600941df8023001200aa011c2cd004a003c1df802d06263e3c01395111f7e008c1a2927d1e0100b61df802d00573c041a28fbf055206747344025801e0efc1de833d004a0b34001830f005a00ac4b6942522fa0ed4a888161069a3bcc1368de880570efc012800f00060c3c01682d5067a06d4015925721aa43443b5832d01220e745e28bcb17820224915402b877e00940078003061e00b416682d1067a06d40d0802b065a0ca429681c3073a00bc3b582d1077e0ef457282ab041a2a340d7863f02ba3c6a017c025059a000c007830f00560b441df852d06520cb40e1802d067a0ef4572820d035e016c2058697009900b608292e3001245f492b802b87560e745e74025801e00941878002804b0cec19e83bf077a00944b6942509c61ad41d38b4d267e041477c4025873a0e9c07b400f801e00ac1df833b1d6d003e75383bd1d86001c01281051d1e0dd41de82a107164b8c1d38197001e0aa4717402b877a3b0a013d3cf059a50aa012c3bd1d863a2c1df8b14803f3ffc81d87bb208100661c482fd24f9002e62c85ae80134e3c01a927c8007000c783800b000e3d840a9807e800f002c0018f07000e39b405b819100f23852003c009204e001c75f80ad0012409c0038ebf00063c1c79b8195205600640b780a68033002c70a80c10135002e0058e6d0012409c0018f07000e3afc5878191015a3cda005c00b0012409c00c902b0be6409400f841d0199007e00490270016006481585f3204a033c2f790290bea3d840018a651e0e001c75f811f005a00fcafd847926ea007ca4f83cb102652b4811401f886a00ba00cc009204e024c0058009094e408c24f9025244232140b180cb0012409c0018f070a46001c75f811f005a00fc79b816f1c2a006401580750872009c81680b3003e009440988b3041203641ff4025804a0252015c0190016002481380071d7e000c783802f005a01ec01583cb0b6500be1098095028200ca015c02d115252ca013c28d00063c1c0038ebf01c2047c016803f087240b41648fe1077e0ab4154809515ae406a00cc009000e57ea005c009204e002c81180071d7e142481480031e0e00647b0817d1e6e2c3c0c3901b0ea2004c01380770b7a4a2200cc009204e001c75f8509205203fc00590230012409c0038ebf0a1240a4afd80031e0e0064305928900ee064c04a83bb2035006600181b31e0d002e0049027000e3afc0058509205257eca4f845f08f24094213802b274a002481380031e0e001c75f811f005a211c47188a910f600642b1402b800e0024afd90271d7e1424814949f08f2409422f8f610b76043a012c22501b500661ad8ffd077e004c10b8225043a3f0c81680831f3d002e004902700063c1c29190230a3a001cafd85590016009406f400b8012409c0018f070a46408c0038ebf2bf614248d5949e8013002400c8f61015617b40018f07000e3afc08f802d007e2c3c0be81871e6e406c3a88013004e214c00c8f6100063c1c0059025031240ac587841b00f9009e10b821d1f86215c7cf4019836a0026013902500063c1c00380191ec22c3c0be8189030e3cdc815901b0ea2004c017803100d642fc064817b005600e40018f071ec206248158187203605f479b91af001100ae1128223005640b2004c53520463d840018f07000e3afc08f802d03de20f442481f500121854362403981921d4406e403180063c1c7b0818720362c3c0be8f370ea2004c0c4902b018a001c75f811f005a1e7c25382b720463f0c20d821703de215441e81f50602153c01885fd011500c6146801300063c1c0038ebf023e00b401f82c9058e40b412d8571046a05640f3402f80063c1c00c8f61030e406c587817d1e6e1d4400981892056009c81280c5000e3afc070811f005a00fc2b98c310e92147429a879f0bfa408c14682b72052106c1648fc3205a00ec015c1c51ff900660a18027204a001c75f802f205214348108437080a15f400c802b0182031c05d8e151fc239b402d9456803310dc0a180032bbe032c01980190aa500ae0038ebf005e40a42869021086e101428e81430afa009c81280031e0e038408f802d296a408c20d803110f6210c424802b012900c60139025296a408c20d80071d7e00bc814850d204210dc202851d028602142be80031e0e00c40b08e1500723e7c08b81568073106c21b80031e0e001c75f811f005a00fc02580130072406c1d3833d05923ff43e9902c807310dc1dd80031e0e001c75f811f1ffa02540a8803d1cd900c601390252046106c0a1800700063c1c79b81790322034402f801901ca39b47fe815702a23e7a017c027204a) (q (ReplayFast.packedGroup 6 0x23d48cf8ad3185600dc0a6824122d2004401880df0b8e01245dc930311ea467c569940f034e433490c8012808f00448b48055219a012401b803101be000c026804701220e445838b1d0b8e03e2023c01122d201548668049006e00c406f804702da000c0268bb9281e4c940d386cd00962c1c1ab8b1c8097069c3be8623009e330462183e5097626541ce90bd19d241dc438865b1a3a012c92b8660809f090427385c7202a4864615404d99a60fd468780238046004a025c91f0f5a0eec8548328808f01248b480110062037c01b90cd00aa547c0d380030c822c1c58e835707e900c60188055006e16f40088046808b4624a0983c8806300dc2de94df05ce004402490cd00aa00c41fa8d0f048219042364031a51a1dd42de94df036a0124866805522d200441f2804b163a16a402285c1128a03e42aa901d2bb200c2025c3e5006e16f4a6f82e7036a0904320838313d20c2a01bc049219a009c02a91690022322457b8c71193600dc06f85bd036a0174a6f40378022009c8668c9b0efa45a4638805515ee1bbc1f28049191216a4222800b039a000c048839504c209b4a0788a32676069c41d88bb097601cc8b9801b006e040a024c02722d200442db913d0fda1b443b18599009231c42f192450e9216ac2b981f120c101262db87ed0ec6012492281d4808f45a40238b06809316dc89e86d10fda1d8c2cc9169002201242f18b93037a3382024c5b7227a1b443f687630b3200446d581a700aa12ec02485e3172616ac588837b167501262db80478c82000a021c03d07e900fe5ea8cc08027004c62986f3007e30cc02a83f50086315c46685e5188e4c9461f8bb500d202a460b40438026314c3458c47008616fc61280470b6e2a5c61f4047874a009c60b40438026547c629403f8026314ca06803f0026314c021940f01522ed460b8dab00aa30fc03483f48087315401f801318a617246d5951f187e168c0aa403f988e004c3458c52802700fc62b8501007e315c02183b316b2008400982c500aa0fd2021c043188e00fc62b8727123e31440238c550d4e19ec832855b235e30ca023c03f258e315a021c03f022a315a01fc03f004e305c1d28bb500aa0fd46ce8042807f1e2cac18c25251a01541a78c470b5612ec1b78c33004e004460b8c550f221e4c01d803e8087004462a403f98a25a2c61f403d8722000a01dc4e70b8a1694945893f11961de4944814b0d2641440038515044e0b9c17993a88073346c0328d38806b2fbc2e891af17c500ce0138bbf0f6a341a018c5bd0c4100be3fc8955113211bc8a3811a805b1734862401b8b52006a011c39d009d007e2df82c280171bac0b840098ef22e42002c0050785001e3f18548800b0f141df800900160ef446c80550016001c00281b5077e0ef416090cd261e54bc8b481d52312007ca9c8080803f058c0b6802302de168c2e0801103520d3c016837724ae4b8c161801f11ae2c3424f84bb158e09b47d9402d8e16181425d83a1181d002e1df802700160026004816d03f9009e84b80168017433402a91890022002c0038005036a0efc1de916903aa009c016816d02be2bfa016c01f17562ef41d296870045007e00f816316160c3c1898f8e804f16ac6168c0f18562b745d38bac804b16942d58c2080473cec7ff8ec30076038c18793a9285608647e3401f9d960c3c806400b877e002c0048011219a04d40038005036a0ef402a801f02c616dc00b802305aa1bcc02380252312035c0588737011a00ec013928900de402c7da88eb1e7d009e1d1800e80470ef41df80050016002486681b500aa462400881d5003e058c01d85b7002e45a400380270ce602c401186a724fa4b8c04080f504fa17040168b17001d00b6085884f185a1d5c6224027836a0efc00280110016075400f85b702c6002486680552312009c1ed802c804f0ef41df80050016002486680d7036a01548c4801103aa007c0b1803b0b6e005c0b785a322d2001c0d482c1004e00c41159639055200bc2e081dd011e00ca017c02f194200cc0d3800f069e00d2019c0331e6a065c734403380660dd435081191da223ac7dd4027836a0efc008800b03aa007c2db8009219a01548c48647007200f493a8026807b150c2f54039877e00140058009219a06d402a91890022075400f81630b8200b2018c009219a01548c4803b0b6e168c8b482c10062328401640318062069c0ee834f007100ee7618fff1f4e23ac79d40398062069c00780358e120e9430284bb18e100c640380311d6e3e3c79a89750626136a018c03100673d1c3dd8f3e80630dd43508119147223ac768402d8b6e009c016802f9e8a3b3c80788eb1f7100b62db85cd0b8e028c68d402781220774401401f81ae45a402a810524fa222c0bc4019833e302a007c09119520e4459d400b826a03a40b681fd021100264a78008800b00149c7815f01ae0efc1de800b0bb60aa4a3586be80171ac45784009a19a460c2964005801e0efc1de8005001225b4a12800b000e3ffc5798f0b15e20a8435a82a9004e0e2c7388fa702c238642cd80b700a1002e08280188013001400482d1059a007c1df83bd219a0044005402b82962f2a00fc009035e016c1688005001e035c1df83bd0056007c21b8203020e3ffc81a9031206604a41ad80430a1a40f40b1816f1e761af470c402b800a) (ReplayFast.packedGroup 6 0x33bc00085d9002e002400786110b8212dc0ba817701f6035400e8a6b064a01c41e4800505c2177424b82c1137a004e17d8cb0801f16f40fe8055053206d430d80af136e03540ba800d827e29aa003d1690012000401387f3001a13ac009800f0f2200443bc8015003200fc017865d000d0066000800d0301005600080110b4a006c01f401387560e94607400d802600240008027001a003c3f992890b56173400a8601096e0064379918b076e1a94002903b295645b200cc08116e600aa00ac0010b9a00243c888fb11f223dc83b905126524ce433980811a061a92009c009001a002400a8000801f009c004800d281e004c00781490011003e0048001001e005657785cd0001004e00780010f1600243c880130b6e496c3f486d10dc6006457785c10b9201842cc82f709e2005463c4019802616dc007940f0022002460c92890b5642842b98133127231f2009c00f0002503c3f980090026306465885c50f220284b0e4013801e560c000940f0012006457780130c9d0066000870900121e4487d400fab06000400480192512006c63385a5001d006e0c080008033560c00081bd002200243c8803b2c4a00fa009c0010fe600446638c6718261c2425d801312b200b2009c6e7000200244838d090821003e3bc87910b8a001c273869305c64a2c1a9832d1196563a000c001001e1c9c009800b01520024008802100323274ae380410e92176464540198036002c0548013004200041208019003e344460182e7072211b200cc01b0016004c010800f0e4e000422f8009004600f400c4023802217643a4401b80aa002c0548013004200243bc800f0002004457c8ad907ea006c3f282e70c46571cac287491206459c2eb8b130f2a4cd2010c055001e002c00080090df2496c02b84bb004206ac58f40218002003c37c805709760024005925b002600840d58bf28043002405480010016003c92d86f900ae00840d88c8a80431be4054800b00ae496c0088069153d003e009800b000202a40048779001e329c60580551672008437c925b00ae01a468d40219816015459c839104820b9c01c8d39103216dc3ed8903121a225c4378883070223f4929831a801f002c00980a900221bcc02a87c71b561d24866801b003e32740078d10803f01945f9803d1915006e1fa8065163d004ea07800b002602a400884d8802725c40058001015200240088749036211c454f400b8036004c000845f0012004402a90cd0016503c3798715057654e401087ff0db61d149ef8bf525120a0c1fa813d235e15ca005c01f0002004c00d90cd00221d2402a80a9001206c42d492890046002caf38944801715fc94484e7004625140058aa9006a0734598402397fe0fd40348c98803f0004009801b219a00443a480a90012007c040814b034a326200fc78b0022006c00080130e92002400f95c7219a008c181401f8022006c00080130e92433405485c70309004e009801b8bc212ca009cb93002600443a4801b004a00243cb805500021bac0548bc32b8e4a240a5835915da321c0e6953914c2008400f4025800202a4004940f03fa16dcae3814b190d006e00980010012006ca0781fd0b6e571c620401b80aa004c00080a90012006c6d595c70101006e6098adf007a2f0a009c0a9003610040fe8013001216dc651401b8152002401292a500362c8c6514025815201542db90cd1906010c5f5401f8ce61b6a00dd2a500250006054800122d2006c02a90cd17ae010c635401b80121004ac18c25029631aa007c069180500060548001001e45a4639400fa35e45a4007940f18de07f4008801e801f45a4007952d18ce00243478bbf181e0d643cb865d0fc61ddc3118399076606343b686a1017e2bec08884ed111a289a007d169177e002402a8aeb25121bb40e6800f181e1e5c53083f90ce631bc36d80212a71003e1ac8c0e800302a40088001001e006cac18065153d006e054800100c6003e004814b004a003c2de801b0d020202012c00922d2052c02a8011281e547c15d95391a0e168c2e0839918422b74173839106f9003e004814b235e003a00dc00922d2052c02a952f03fa0e640198a7d15b9003e8b48009251200443a485731852009400f9060800316dc5918dab000201540048299036a25c45848cdf0aee2f72000c5b700120004007814b0b6a30ea007d0a115f5000605480110002560c53f400180121e546d587e5251213940008cdf17ba0b9c4e140018b6e004428e800109ca00240a5879500aa1bfc2288d3f02c2123c5de8ae907be30d2004c01122d201548668049006e00c406f8047009602440228009034e1bcc3fd87170ebe5854007800307222c1c1fa828301f21714014400f99822c7468c8d0e801301540258011012200dc0248009007a2c72004c0110096024401b803d219a00440258009009245a401880df1772009c02a8b0707ea111425d92190036027c00185c10b8a4e64599871d2302003a025c0110062037c866805522d2503c99281a70d9a01340258b0707ea12ec3be9219003617042e2939923022cea026c011281e069c01880df009243348b48cc11a1e1df41f2804d12b2255c8e488cf180a4ef4836867324a10136a078011034e00c406f8049219a343c3be8623006e009c04e818b1a39012e01b8241002201248b4803101be2ee40a685c72606))) (q (ReplayFast.packedGroup 3 0x2f1c52b84cd0525003e25b928d0eea000c384800900ce00243c88005137e174c896829918d5000e002800f09ce00244b8829900060e44b2c8032801f00244df83f50b7a12dc0028013001e117c2d483e52bb24122007c68b001d004e1fa83a52799003e8b48b04800b015400285d9137e00240da89710b7a188430e85550b82005c000868b001e0fd46418beb0b3a3432007d283190e2fbc01e8b1a800b16f467780010bb2005c0048011001e18442e081fd096e26fc34582990f8e4a3436686e30ebe1d8c00289b7023a05ec00e956b064a56042ee8497079219a41608012800b4a343b1875f0f8e1b8c14c868b0b7a) (q (ReplayFast.packedGroup 2 0x6d414c81bd0aca02bc006806d01a63124089400d853216f402a800d1381000e002857f002e01540009169001e000c4df95d900261a2c63740138b7a000c007801312e200144df81b50d1601145e58aab1931004e3458af4801f000c25b8971137e1c240048013001e0fd452b83e5099a2baa009c709096e) (ReplayFast.packedGroup 1 0x380010fe6002a000c5bd12e200040018005001e00240da87910c42187405785c1001a034c1e383992c39003e2de8003253616f44b880110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36765 : (runProg 6 (evenMask 217) (s36765,get4 s36765 0) p36765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h78 h91 h94 h96 h103 h106 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have good : Claims4 f s36765 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3257,Z7707,(R u1 Z4 1)⟩,⟨Z942,(R Z4366 u91 91),Z942,Z942⟩,⟨(R Z1791 u39 39),Z5405,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2475 u64 64),Z6826,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u1 Z188 1),Z3568,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1121,Z4663,Z1121,Z1121⟩,⟨Z1968,Z5559,Z1968,Z1968⟩,⟨Z2677,Z7034,Z2677,Z2677⟩⟩,⟨⟨(R u42 Z456 42),Z3763,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1288,Z5132,Z1288,Z1288⟩,⟨(R u42 Z2140 42),Z5817,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u126 (R u117 Z2788 117) 126),(R (R Z7247 u64 64) u128 128),(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨(R u15 Z708 15),Z4188,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1472,Z5278,Z1472,Z1472⟩,⟨Z2297,Z6422,Z2297,Z2297⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7511 u64 64) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4418,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),(R Z5446 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2506 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z264,Z3596,Z264,Z264⟩,⟨Z1156,Z4700,Z1156,Z1156⟩,⟨(R u103 Z2013 103),Z5578,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2703,Z7090,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z551 4),Z3808,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1322,Z5172,Z1322,Z1322⟩,⟨Z2196,Z5839,Z2196,Z2196⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7291 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z724 15),Z4230,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1567 15),Z5303,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2347 u125 125),(R Z6549 u94 94),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u57 Z3014 57),Z7531,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3420,(R (R Z7796 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z4596,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R Z5484 u91 91),Z1871,Z1871⟩,⟨Z2601,(R (R Z6916 u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨(R u4 Z347 4),Z3677,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,Z5066,Z1182,Z1182⟩,⟨Z2047,Z5684,Z2047,Z2047⟩,⟨(R u53 Z2729 53),Z7140,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3859,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1349,Z5196,Z1349,Z1349⟩,⟨Z2230,Z5867,Z2230,Z2230⟩,⟨(R Z2906 u128 128),(R (R Z7394 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4290,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5331,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2401,Z6678,Z2401,Z2401⟩,⟨(R Z3075 u64 64),(R Z7592 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3495,(R (R Z7845 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1081,Z4633,Z1081,Z1081⟩,⟨Z1935,(R Z5505 u91 91),Z1935,Z1935⟩,⟨Z2646,Z6964,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z389 1),Z3726,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1231,(R Z5095 u91 91),Z1231,Z1231⟩,⟨Z2082,Z5706,Z2082,Z2082⟩,⟨(R (R u117 Z2752 117) u125 125),Z7189,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u78 Z680 78),Z3970,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1415 u32 32),Z5223,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u42 Z2255 42),Z6162,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z2932 121),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z913,(R Z4334 u91 91),Z913,Z913⟩,⟨(R u42 Z1720 42),Z5384,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u103 Z2435 103),Z6740,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3261 u125 125) u128 128),Z7723,(R u1 Z13 1)⟩,⟨(R Z964 u91 91),Z4376,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z1797 103),Z5412,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2481,(R (R Z6838 u64 64) u128 128),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z208 65),Z3575,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1127 u94 94),Z4672,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1972,Z5563,Z1972,Z1972⟩,⟨Z2681,Z7050,Z2681,Z2681⟩⟩,⟨⟨(R Z490 u106 106),Z3780,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1294,Z5137,Z1294,Z1294⟩,⟨(R u42 Z2149 42),Z5822,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u53 Z2808 53),Z7260,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4195 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5288,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2318,Z6442,Z2318,Z2318⟩,⟨(R u126 (R u121 Z2977 121) 126),Z7516,(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4488,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R Z5450 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6883 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u15 Z289 15),Z3613,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1161,Z4710,Z1161,Z1161⟩,⟨(R u103 Z2023 103),Z5585,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2714,(R (R Z7117 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z560 4),Z3828,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1335 u94 94),Z5178,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2212,Z5844,Z2212,Z2212⟩,⟨Z2865,Z7304,Z2865,Z2865⟩⟩,⟨⟨Z758,Z4242,Z758,Z758⟩,⟨Z1571,Z5311,Z1571,Z1571⟩,⟨(R u42 Z2353 42),Z6573,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u121 Z3027 121),Z7540,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3427,(R (R Z7814 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),Z4608,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1888 53),(R Z5489 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2607,Z6927,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z361 68),Z3696,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),Z5074,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2055 u39 39),Z5689,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2735 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z611 15),Z3863,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1362,Z5204,Z1362,Z1362⟩,⟨Z2236,Z5978,Z2236,Z2236⟩,⟨(R Z2911 u128 128),Z7400,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z859,Z4299,Z859,Z859⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5335,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2407,Z6690,Z2407,Z2407⟩,⟨Z3086,(R (R Z7611 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3527,(R (R Z7852 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1088,Z4637,Z1088,Z1088⟩,⟨Z1945,Z5525,Z1945,Z1945⟩,⟨Z2660,(R (R Z6991 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z415 65),Z3732,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R Z5101 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5793,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u53 Z2757 53),Z7197,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z687 78),Z4134,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1431 96),Z5229,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2275,(R (R Z6229 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u121 Z2937 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z917,(R Z4343 u91 91),Z917,Z917⟩,⟨Z1744,Z5390,Z1744,Z1744⟩,⟨(R u103 Z2444 103),(R (R Z6763 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7677 u64 64) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R (R Z7732 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),Z4395,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1805,(R Z5422 u91 91),Z1805,Z1805⟩,⟨Z2489,(R Z6845 u94 94),Z2489,Z2489⟩⟩,⟨⟨(R u65 Z218 65),Z3583,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1135,Z4682,Z1135,Z1135⟩,⟨Z1976,Z5568,Z1976,Z1976⟩,⟨Z2692,Z7068,Z2692,Z2692⟩⟩,⟨⟨(R u15 Z512 15),Z3786,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1302,Z5162,Z1302,Z1302⟩,⟨(R u42 Z2157 42),Z5827,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u53 Z2821 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z716 15),Z4199,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1505,Z5293,Z1505,Z1505⟩,⟨Z2322,Z6510,Z2322,Z2322⟩,⟨(R u57 Z3000 57),(R Z7522 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3378,(R (R Z7775 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4500,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R Z5474 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6901,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u103 Z323 103),Z3641,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1165,Z4720,Z1165,Z1165⟩,⟨(R u103 Z2027 103),Z5675,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2718,Z7123,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z566 4),Z3835,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1339 u94 94),Z5183,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2217,Z5851,Z2217,Z2217⟩,⟨Z2882,(R (R Z7331 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z797 78),Z4258,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 Z1583 96),(R Z5319 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2378 78),Z6634,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3039 121),(R (R Z7551 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3470,(R (R Z7826 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z4620,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R Z5494 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2611,Z6935,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z371 68),Z3712,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1213 96),Z5081,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2060 103),Z5694,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2740 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z619,Z3880,Z619,Z619⟩,⟨Z1367,(R Z5210 u91 91),Z1367,Z1367⟩,⟨Z2240,Z6022,Z2240,Z2240⟩,⟨(R u57 Z2920 57),Z7420,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z888,Z4309,Z888,Z888⟩,⟨Z1680,Z5354,Z1680,Z1680⟩,⟨(R u15 Z2414 15),(R (R Z6706 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3094,(R (R Z7632 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3536,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1099,Z4646,Z1099,Z1099⟩,⟨Z1950,Z5529,Z1950,Z1950⟩,⟨Z2665,(R (R Z7008 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z424 65),Z3738,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1251 57),Z5109,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2121 121),Z5799,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2780 117),Z7207,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z696 78),Z4165,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1444 u91 91),Z5234,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2287,(R Z6309 u94 94),Z2287,Z2287⟩,⟨(R u121 Z2944 121),Z7486,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z926,(R Z4352 u91 91),Z926,Z926⟩,⟨(R Z1763 u106 106),Z5394,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2458,(R (R Z6792 u64 64) u128 128),Z2458,Z2458⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),(R (R Z7687 u64 64) u128 128),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,(R Z7739 u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4406,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z5427 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2501 u128 128),(R (R Z6855 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R Z249 u14 14),Z3591,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1152,Z4692,Z1152,Z1152⟩,⟨(R u103 Z2009 103),Z5573,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2697,(R Z7085 u94 94),Z2697,Z2697⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3799,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1312,Z5167,Z1312,Z1312⟩,⟨(R u42 Z2161 42),Z5832,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u117 Z2836 117),Z7284,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z720 15),Z4220,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1553,Z5298,Z1553,Z1553⟩,⟨(R Z2342 u125 125),(R (R Z6529 u64 64) u128 128),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u57 Z3010 57),(R Z7527 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3413,Z7789,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z4510,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R Z5478 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2582,Z6911,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z339 4),Z3651,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,Z5057,Z1177,Z1177⟩,⟨Z2042,Z5680,Z2042,Z2042⟩,⟨(R u53 Z2725 53),(R Z7128 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3841,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1344,Z5189,Z1344,Z1344⟩,⟨Z2222,Z5859,Z2222,Z2222⟩,⟨Z2895,Z7365,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z814 1),Z4282,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1637 96),(R Z5323 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 Z2388 126),Z6658,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3068,(R (R Z7565 u64 64) u128 128),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3479,(R (R Z7836 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1070,Z4624,Z1070,Z1070⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5499 u91 91),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2634,Z6943,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z378 68),Z3719,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1221,Z5087,Z1221,Z1221⟩,⟨(R u103 Z2065 103),Z5699,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2745 117),Z7183,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3884,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1398,(R Z5216 u91 91),Z1398,Z1398⟩,⟨(R u42 Z2245 42),(R (R Z6098 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2927 57),Z7439,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z897,(R Z4314 u91 91),Z897,Z897⟩,⟨(R u65 Z1698 65),Z5359,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u103 Z2429 103),Z6728,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3101 u128 128),(R Z7644 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3547,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1108,Z4656,Z1108,Z1108⟩,⟨Z1961,Z5553,Z1961,Z1961⟩,⟨Z2669,(R (R Z7026 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z431 65),Z3758,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5114,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z5808,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u117 Z2784 117) 126),(R (R Z7226 u64 64) u128 128),(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4174,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1464,Z5253,Z1464,Z1464⟩,⟨(R Z2292 u106 106),Z6378,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7501,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z935,(R Z4356 u91 91),Z935,Z935⟩,⟨Z1779,Z5400,Z1779,Z1779⟩,⟨Z2465,(R (R Z6805 u64 64) u128 128),Z2465,Z2465⟩,⟨(R Z3234 u64 64),(R Z7692 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3258 u125 125) u128 128),Z7708,(R u1 Z7 1)⟩,⟨Z944,(R Z4367 u91 91),Z944,Z944⟩,⟨(R u103 Z1792 103),Z5407,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R Z2477 u64 64),Z6827,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3570,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1123 u94 94),Z4664,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1969,Z5560,Z1969,Z1969⟩,⟨Z2678,(R (R Z7035 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R Z461 u14 14),Z3775,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1289,Z5133,Z1289,Z1289⟩,⟨(R u42 Z2141 42),Z5818,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u117 Z2789 117),(R Z7252 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z709 15),Z4190,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1473,Z5282,Z1473,Z1473⟩,⟨Z2300,Z6426,Z2300,Z2300⟩,⟨(R u126 (R u121 Z2973 121) 126),(R Z7512 u94 94),(R u126 (R u121 Z2973 121) 126),(R u126 (R u121 Z2973 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4480,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R Z5447 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6877 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z274 78),Z3601,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1157,Z4706,Z1157,Z1157⟩,⟨(R u103 Z2014 103),Z5580,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2706,Z7093,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z554 4),Z3823,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1328,Z5174,Z1328,Z1328⟩,⟨Z2198,Z5840,Z2198,Z2198⟩,⟨(R u117 Z2847 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z728 15),Z4236,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1568,Z5304,Z1568,Z1568⟩,⟨Z2348,(R Z6553 u94 94),Z2348,Z2348⟩,⟨(R u57 Z3015 57),Z7535,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3422,(R (R Z7802 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z4599,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1877 53),(R Z5485 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2602,Z6917,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z351 4),Z3690,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1183,Z5067,Z1183,Z1183⟩,⟨Z2050,Z5686,Z2050,Z2050⟩,⟨(R u53 Z2731 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3860,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1352,Z5200,Z1352,Z1352⟩,⟨Z2233,Z5870,Z2233,Z2233⟩,⟨(R Z2907 u128 128),Z7395,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4291,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5332,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2402,Z6682,Z2402,Z2402⟩,⟨Z3076,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3501,(R (R Z7847 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1082,Z4634,Z1082,Z1082⟩,⟨Z1937,(R Z5507 u91 91),Z1937,Z1937⟩,⟨Z2649,(R (R Z6970 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z392 1),Z3727,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5096 u91 91),Z1235,Z1235⟩,⟨Z2083,Z5789,Z2083,Z2083⟩,⟨Z2753,Z7191,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z682 78),Z4122,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1418,Z5226,Z1418,Z1418⟩,⟨Z2267,(R (R Z6166 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u121 Z2933 121),(R (R Z7460 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z914,(R Z4338 u91 91),Z914,Z914⟩,⟨(R u42 Z1726 42),Z5386,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u103 Z2438 103),Z6745,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7659 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3263 u125 125),(R (R Z7726 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z966,Z4386,Z966,Z966⟩,⟨Z1799,Z5414,Z1799,Z1799⟩,⟨Z2484,(R Z6839 u94 94),Z2484,Z2484⟩⟩,⟨⟨(R u65 Z212 65),Z3577,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1128 u94 94),Z4676,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1973,Z5565,Z1973,Z1973⟩,⟨Z2684,(R (R Z7052 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨Z493,Z3782,Z493,Z493⟩,⟨Z1296,Z5157,Z1296,Z1296⟩,⟨(R u42 Z2151 42),Z5823,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u53 Z2810 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4196 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5289,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2319,Z6477,Z2319,Z2319⟩,⟨(R u126 (R u121 Z2979 121) 126),Z7517,(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3373,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z4490,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R Z5451 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6896,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u15 Z295 15),Z3620,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1162,Z4711,Z1162,Z1162⟩,⟨(R u103 Z2024 103),Z5672,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2715,Z7119,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z561 4),Z3829,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1336 u94 94),Z5179,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2214,Z5846,Z2214,Z2214⟩,⟨Z2878,Z7305,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z767 15),Z4244,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u15 Z1572 15),(R Z5313 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u42 Z2359 42),Z6581,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u121 Z3028 121),Z7542,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3428,(R (R Z7816 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),Z4610,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1891 53),(R Z5490 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2608,Z6929,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z365 68),Z3707,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),Z5076,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2057 103),Z5690,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2736 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z613 15),Z3866,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1363,Z5205,Z1363,Z1363⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨(R u57 Z2914 57),(R Z7401 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z864,Z4302,Z864,Z864⟩,⟨Z1659,Z5336,Z1659,Z1659⟩,⟨(R u15 Z2408 15),(R (R Z6697 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3088,Z7619,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3530,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1090,Z4638,Z1090,Z1090⟩,⟨Z1946,Z5526,Z1946,Z1946⟩,⟨Z2661,(R Z6998 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z418 65),Z3733,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),Z5103,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5795,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u53 Z2759 53),Z7199,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z689 78),Z4142,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1433 96),Z5230,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2276,Z6270,Z2276,Z2276⟩,⟨(R u121 Z2938 121),Z7480,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z919,(R Z4344 u91 91),Z919,Z919⟩,⟨(R Z1760 u106 106),Z5391,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2450 u79 79),(R (R Z6778 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R Z7681 u64 64) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R Z7733 u94 94),(R u65 Z22 65)⟩,⟨Z970,Z4398,Z970,Z970⟩,⟨(R u103 Z1808 103),(R Z5423 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2491,(R Z6846 u94 94),Z2491,Z2491⟩⟩,⟨⟨(R u65 Z219 65),Z3585,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1141,Z4683,Z1141,Z1141⟩,⟨(R u103 Z2005 103),Z5569,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2693,Z7071,Z2693,Z2693⟩⟩,⟨⟨Z517,Z3787,Z517,Z517⟩,⟨Z1305,Z5164,Z1305,Z1305⟩,⟨(R u42 Z2158 42),Z5828,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u117 Z2833 117),Z7279,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z717 15),Z4200,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5294,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2325,Z6514,Z2325,Z2325⟩,⟨(R u57 Z3001 57),(R Z7523 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3380,(R (R Z7781 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z4502,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R Z5475 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2560,Z6902,Z2560,Z2560⟩⟩,⟨⟨(R Z328 u79 79),Z3642,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1167,Z4725,Z1167,Z1167⟩,⟨(R u103 Z2028 103),Z5676,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2721 53),Z7124,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3837,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1340 u94 94),Z5184,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2219,Z5853,Z2219,Z2219⟩,⟨(R Z2883 u64 64),(R (R Z7342 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4266,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1588 96),(R Z5320 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u126 Z2382 126),Z6646,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3050 u91 91),(R (R Z7556 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3471,(R (R Z7831 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),Z4621,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R Z5495 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2613,(R Z6936 u94 94),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z372 68),Z3713,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1216 96),Z5082,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2061 103),Z5695,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2741 117),Z7173,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3881,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1394,(R Z5213 u91 91),Z1394,Z1394⟩,⟨Z2241,(R (R Z6026 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 Z2921 57),(R (R Z7422 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z889,Z4310,Z889,Z889⟩,⟨(R u65 Z1689 65),Z5355,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2417 15),(R (R Z6710 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3098,(R Z7633 u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3538,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,Z4648,Z1101,Z1101⟩,⟨Z1955,Z5531,Z1955,Z1955⟩,⟨Z2666,(R (R Z7015 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),Z3739,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),Z5110,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),Z5801,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u117 Z2781 117) 126),(R (R Z7214 u64 64) u128 128),(R u126 (R u117 Z2781 117) 126),(R u126 (R u117 Z2781 117) 126)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4166,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1447,Z5250,Z1447,Z1447⟩,⟨(R Z2289 u106 106),(R (R Z6346 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7487 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z928,(R Z4353 u91 91),Z928,Z928⟩,⟨(R Z1764 u106 106),Z5396,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2459,Z6795,Z2459,Z2459⟩,⟨Z3211,(R Z7688 u94 94),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),Z4408,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z5428 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2503 u128 128),Z6857,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R Z250 u14 14),Z3593,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1153,Z4694,Z1153,Z1153⟩,⟨(R u103 Z2010 103),Z5574,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2698,Z7086,Z2698,Z2698⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3801,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1313,Z5168,Z1313,Z1313⟩,⟨(R u42 Z2162 42),Z5834,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u117 Z2843 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z721 15),Z4224,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1564,Z5299,Z1564,Z1564⟩,⟨(R Z2344 u125 125),(R (R Z6530 u64 64) u128 128),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u57 Z3011 57),(R Z7528 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨Z88,Z3415,(R (R Z7790 u64 64) u128 128),Z88⟩,⟨(R u68 Z1016 68),Z4511,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R Z5480 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2585,Z6912,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z341 4),Z3671,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1178,(R Z5058 u91 91),Z1178,Z1178⟩,⟨Z2044,Z5681,Z2044,Z2044⟩,⟨(R u53 Z2726 53),(R Z7131 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3854,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1346,Z5191,Z1346,Z1346⟩,⟨Z2224,Z5861,Z2224,Z2224⟩,⟨Z2898,(R (R Z7369 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z817 1),Z4284,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1638 96),(R Z5324 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u78 Z2389 78),Z6666,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3072,(R (R Z7566 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3489,(R (R Z7839 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1076,Z4626,Z1076,Z1076⟩,⟨(R u117 Z1914 117),(R Z5500 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,Z6944,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z379 68),Z3721,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1223 96),(R Z5088 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2066 103),Z5701,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2747 117),Z7185,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3885,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1403,(R Z5218 u91 91),Z1403,Z1403⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨(R u57 Z2928 57),Z7441,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z899,(R Z4316 u91 91),Z899,Z899⟩,⟨(R u65 Z1700 65),Z5360,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2430,(R (R Z6730 u64 64) u128 128),Z2430,Z2430⟩,⟨Z3102,(R Z7647 u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3550,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1114,Z4660,Z1114,Z1114⟩,⟨Z1963,Z5554,Z1963,Z1963⟩,⟨Z2671,Z7028,Z2671,Z2671⟩⟩,⟨⟨Z436,Z3760,Z436,Z436⟩,⟨(R u121 Z1279 121),Z5129,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),Z5811,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2785 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4175,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1469,Z5254,Z1469,Z1469⟩,⟨Z2293,Z6382,Z2293,Z2293⟩,⟨(R u57 Z2950 57),Z7507,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z938,(R Z4358 u91 91),Z938,Z938⟩,⟨(R Z1787 u39 39),Z5402,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2467,(R (R Z6817 u64 64) u128 128),Z2467,Z2467⟩,⟨(R Z3235 u64 64),(R Z7695 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3259 u125 125) u128 128),(R (R Z7711 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z947,(R Z4368 u91 91),Z947,Z947⟩,⟨Z1794,Z5408,Z1794,Z1794⟩,⟨(R Z2478 u64 64),(R (R Z6828 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3572,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1124 u94 94),Z4670,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1970,Z5561,Z1970,Z1970⟩,⟨Z2679,(R (R Z7036 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u78 Z472 78),Z3776,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1290,Z5134,Z1290,Z1290⟩,⟨(R u42 Z2145 42),Z5819,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2806,(R Z7254 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z710 15),(R Z4193 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1485,Z5285,Z1485,Z1485⟩,⟨Z2310,Z6429,Z2310,Z2310⟩,⟨(R u121 Z2974 121),Z7513,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z4482,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5448 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6880 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z277,Z3602,Z277,Z277⟩,⟨Z1158,Z4708,Z1158,Z1158⟩,⟨(R u103 Z2018 103),Z5581,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2707,(R (R Z7094 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u4 Z555 4),Z3826,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1330,Z5175,Z1330,Z1330⟩,⟨Z2207,Z5842,Z2207,Z2207⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7296,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u15 Z729 15),Z4238,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u15 Z1569 15),Z5307,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u42 Z2349 42),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3024,Z7536,Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3424,(R (R Z7807 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),Z4600,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),(R Z5487 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2605,Z6921,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z352 4),Z3691,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,Z5069,Z1186,Z1186⟩,⟨(R Z2052 u39 39),Z5687,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2732 53),Z7149,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3861,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1358,Z5201,Z1358,Z1358⟩,⟨Z2234,Z5958,Z2234,Z2234⟩,⟨(R Z2909 u128 128),(R (R Z7396 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4294,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5333,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2404,(R (R Z6685 u64 64) u128 128),Z2404,Z2404⟩,⟨(R Z3077 u64 64),Z7600,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3503,(R (R Z7848 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1084,Z4635,Z1084,Z1084⟩,⟨Z1939,Z5523,Z1939,Z1939⟩,⟨Z2658,(R (R Z6981 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z396 1),Z3729,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),(R Z5098 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5790,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u53 Z2754 53),(R Z7192 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z683 78),Z4126,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1419 u32 32),Z5227,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2273,Z6210,Z2273,Z2273⟩,⟨(R u121 Z2934 121),Z7465,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z915,(R Z4341 u91 91),Z915,Z915⟩,⟨(R u42 Z1729 42),Z5387,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2439,(R (R Z6747 u64 64) u128 128),Z2439,Z2439⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7666 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,(R (R Z7729 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z967 u91 91),Z4390,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z1802 103),Z5416,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2485,(R Z6840 u94 94),Z2485,Z2485⟩⟩,⟨⟨(R u65 Z213 65),Z3579,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,Z4678,Z1129,Z1129⟩,⟨Z1974,Z5566,Z1974,Z1974⟩,⟨Z2690,Z7063,Z2690,Z2690⟩⟩,⟨⟨(R u15 Z500 15),Z3783,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1299,Z5159,Z1299,Z1299⟩,⟨(R u42 Z2154 42),Z5824,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u53 Z2817 53),Z7267,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z714 15),Z4197,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5291,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2320,(R (R Z6490 u64 64) u128 128),Z2320,Z2320⟩,⟨(R u121 Z2981 121),Z7520,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3375,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z4496,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R Z5453 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6898,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z304 u39 39),Z3629,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1163,Z4712,Z1163,Z1163⟩,⟨(R u103 Z2025 103),Z5673,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2716,Z7120,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z563 4),Z3830,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1337 u94 94),Z5180,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2215,Z5847,Z2215,Z2215⟩,⟨(R Z2880 u64 64),(R (R Z7306 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4252,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1573 15),(R Z5315 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2376,(R (R Z6626 u64 64) u128 128),Z2376,Z2376⟩,⟨(R u121 Z3036 121),Z7544,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3465,(R (R Z7817 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u117 Z1058 117),Z4612,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5491 u91 91),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2609,(R (R Z6931 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z366 68),Z3708,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1210 96),Z5079,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2058 103),Z5692,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2737 117),Z7170,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z615 15),Z3868,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1364,Z5207,Z1364,Z1364⟩,⟨Z2238,Z6006,Z2238,Z2238⟩,⟨(R u57 Z2917 57),Z7403,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z882,Z4303,Z882,Z882⟩,⟨(R u1 Z1663 1),Z5337,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2411 15),(R (R Z6698 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3092,(R (R Z7626 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3531,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1093,Z4639,Z1093,Z1093⟩,⟨Z1948,Z5527,Z1948,Z1948⟩,⟨Z2662,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z421 65),Z3735,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5107,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5796,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2760 53),Z7200,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z691 78),Z4158,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1438 96),Z5231,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2278,Z6274,Z2278,Z2278⟩,⟨(R u121 Z2942 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z922,(R Z4346 u91 91),Z922,Z922⟩,⟨Z1761,Z5392,Z1761,Z1761⟩,⟨Z2454,Z6787,Z2454,Z2454⟩,⟨(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R Z7684 u64 64) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,(R Z7735 u94 94),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4402,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,(R Z5424 u91 91),Z1815,Z1815⟩,⟨Z2493,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2493,Z2493⟩⟩,⟨⟨Z225,Z3586,Z225,Z225⟩,⟨Z1146,Z4684,Z1146,Z1146⟩,⟨(R u103 Z2007 103),Z5571,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2694,(R Z7072 u94 94),Z2694,Z2694⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3789,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1310,Z5165,Z1310,Z1310⟩,⟨(R u42 Z2159 42),Z5829,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u117 Z2834 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z718 15),Z4206,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),Z5295,(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2334,Z6517,Z2334,Z2334⟩,⟨(R u57 Z3002 57),(R Z7525 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3382,(R (R Z7786 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z4504,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R Z5476 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2576,Z6906,Z2576,Z2576⟩⟩,⟨⟨Z334,Z3645,Z334,Z334⟩,⟨Z1169,Z4726,Z1169,Z1169⟩,⟨(R u103 Z2029 103),Z5677,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2722 53),Z7125,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3839,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1342,Z5186,Z1342,Z1342⟩,⟨Z2220,Z5856,Z2220,Z2220⟩,⟨(R Z2885 u64 64),(R (R Z7352 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4268,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1594,(R Z5321 u91 91),Z1594,Z1594⟩,⟨(R u78 Z2383 78),(R (R Z6650 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3052,(R (R Z7560 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3472,(R (R Z7832 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z4622,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5496 u91 91),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2622,Z6940,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z373 68),Z3716,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1217 96),Z5084,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2062 103),Z5697,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2742 117),Z7177,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3882,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1396,(R Z5214 u91 91),Z1396,Z1396⟩,⟨Z2242,Z6078,Z2242,Z2242⟩,⟨(R u57 Z2922 57),(R (R Z7433 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z890,Z4311,Z890,Z890⟩,⟨(R u65 Z1692 65),Z5356,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2420 15),Z6716,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3099 u128 128),Z7635,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3539,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1103,Z4651,Z1103,Z1103⟩,⟨Z1957,Z5551,Z1957,Z1957⟩,⟨Z2667,(R (R Z7021 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z428 65),Z3741,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5111,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z5806,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2782 117),Z7220,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4168,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1450,Z5251,Z1450,Z1450⟩,⟨(R Z2290 u106 106),Z6350,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2946,(R (R Z7488 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z930,(R Z4354 u91 91),Z930,Z930⟩,⟨Z1765,Z5397,Z1765,Z1765⟩,⟨Z2461,Z6801,Z2461,Z2461⟩,⟨(R Z3232 u64 64),(R Z7689 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3341,(R Z7744 u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4410,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R Z5430 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2504 u128 128),Z6861,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z253 u14 14),Z3594,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1154,Z4696,Z1154,Z1154⟩,⟨(R u103 Z2011 103),Z5576,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2700,Z7087,Z2700,Z2700⟩⟩,⟨⟨Z546,Z3803,Z546,Z546⟩,⟨Z1316,Z5169,Z1316,Z1316⟩,⟨Z2189,Z5836,Z2189,Z2189⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7289 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u15 Z722 15),Z4226,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1565 15),Z5300,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2345 u125 125),(R Z6533 u94 94),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u57 Z3012 57),(R Z7529 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3417,(R (R Z7793 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z4512,Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R Z5481 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2599,Z6914,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z345 4),Z3674,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1179,Z5059,Z1179,Z1179⟩,⟨Z2045,Z5682,Z2045,Z2045⟩,⟨(R u53 Z2727 53),(R Z7135 u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3856,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1347,(R Z5193 u91 91),Z1347,Z1347⟩,⟨Z2225,Z5863,Z2225,Z2225⟩,⟨Z2901,(R (R Z7387 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z833,Z4286,Z833,Z833⟩,⟨(R u96 Z1640 96),(R Z5326 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6670 u64 64) u128 128),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨(R Z3073 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3491,(R (R Z7842 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1077,Z4628,Z1077,Z1077⟩,⟨(R u117 Z1917 117),(R Z5502 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2639,(R (R Z6945 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z384,Z3722,Z384,Z384⟩,⟨(R u96 Z1226 96),(R Z5090 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2067,Z5702,Z2067,Z2067⟩,⟨(R u117 Z2748 117),Z7186,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z651 u79 79),Z3886,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1404,(R Z5219 u91 91),Z1404,Z1404⟩,⟨(R u42 Z2253 42),Z6146,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z2929 57),(R (R Z7443 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z908,(R Z4322 u91 91),Z908,Z908⟩,⟨Z1706,Z5362,Z1706,Z1706⟩,⟨(R u103 Z2432 103),Z6736,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3103 u128 128),(R Z7649 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3563,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1115,Z4661,Z1115,Z1115⟩,⟨Z1965,Z5555,Z1965,Z1965⟩,⟨Z2673,(R (R Z7030 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z440,Z3761,Z440,Z440⟩,⟨(R u121 Z1280 121),Z5130,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2137 42),Z5813,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u117 Z2786 117),Z7243,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z706 15),Z4178,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1470,Z5255,Z1470,Z1470⟩,⟨(R Z2294 u106 106),Z6394,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7509,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z940,(R Z4359 u91 91),Z940,Z940⟩,⟨(R Z1788 u39 39),Z5403,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2469,Z6818,Z2469,Z2469⟩,⟨Z3237,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3260 u125 125) u128 128),(R (R Z7722 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z956,Z4374,Z956,Z956⟩,⟨(R u103 Z1796 103),Z5409,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2479 u64 64),Z6831,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3574,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1126 u94 94),Z4671,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1971,Z5562,Z1971,Z1971⟩,⟨Z2680,Z7048,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z478 78),Z3778,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1291,Z5135,Z1291,Z1291⟩,⟨(R u42 Z2147 42),Z5820,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u53 Z2807 53),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4194 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5286,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2316,Z6430,Z2316,Z2316⟩,⟨(R u121 Z2976 121),Z7514,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4486,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),(R Z5449 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6882 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z281,Z3603,Z281,Z281⟩,⟨Z1160,Z4709,Z1160,Z1160⟩,⟨(R u103 Z2021 103),Z5583,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2713,(R (R Z7106 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z557 4),Z3827,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1334,Z5177,Z1334,Z1334⟩,⟨Z2210,Z5843,Z2210,Z2210⟩,⟨Z2859,Z7301,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z731 15),Z4240,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u15 Z1570 15),Z5309,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2350,(R (R (R Z6567 u64 64) u94 94) u128 128),Z2350,Z2350⟩,⟨(R u121 Z3026 121),(R (R Z7538 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3425,(R (R Z7811 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),Z4604,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1881 53),(R Z5488 u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2606,Z6926,Z2606,Z2606⟩⟩,⟨⟨(R u4 Z353 4),Z3692,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),(R Z5073 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2053 u39 39),Z5688,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2734 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z599,Z3862,Z599,Z599⟩,⟨Z1359,Z5202,Z1359,Z1359⟩,⟨Z2235,Z5974,Z2235,Z2235⟩,⟨(R Z2910 u128 128),(R (R Z7397 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4298,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5334,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u15 Z2405 15),(R (R Z6686 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3078 u64 64),(R (R Z7604 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3505,(R (R Z7850 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1087,Z4636,Z1087,Z1087⟩,⟨Z1942,Z5524,Z1942,Z1942⟩,⟨Z2659,Z6989,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),Z3730,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z5099 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5792,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u53 Z2756 53),Z7196,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4130 u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1420 u32 32),Z5228,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,Z6213,Z2274,Z2274⟩,⟨(R u121 Z2936 121),Z7471,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z916,(R Z4342 u91 91),Z916,Z916⟩,⟨Z1735,Z5389,Z1735,Z1735⟩,⟨(R u103 Z2441 103),Z6761,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u126 Z3201 126),(R (R Z7672 u64 64) u128 128),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R (R Z7731 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z968 u91 91),Z4393,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z1803 103),(R Z5419 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2487,(R Z6843 u94 94),Z2487,Z2487⟩⟩,⟨⟨(R u65 Z214 65),Z3582,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,Z4680,Z1134,Z1134⟩,⟨Z1975,Z5567,Z1975,Z1975⟩,⟨Z2691,(R (R Z7067 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨(R u15 Z506 15),Z3784,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1300,Z5161,Z1300,Z1300⟩,⟨(R u42 Z2156 42),Z5825,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u53 Z2819 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z715 15),Z4198,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1499 u125 125),Z5292,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2321,Z6506,Z2321,Z2321⟩,⟨Z2999,(R (R Z7521 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3376,Z7772,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z4498,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R Z5473 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6900 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u103 Z317 103),Z3637,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1164,Z4718,Z1164,Z1164⟩,⟨(R u103 Z2026 103),Z5674,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2717,Z7122,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z564 4),Z3833,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1338,Z5182,Z1338,Z1338⟩,⟨Z2216,Z5849,Z2216,Z2216⟩,⟨(R Z2881 u64 64),(R (R Z7319 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4254 u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1581 96),(R Z5318 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2377 126),Z6630,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u121 Z3037 121),(R (R Z7545 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3467,Z7819,(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),Z4618,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),(R Z5493 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2610,Z6933,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z367 68),Z3710,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1212,Z5080,Z1212,Z1212⟩,⟨(R u103 Z2059 103),Z5693,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2738 117),(R (R Z7171 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,⟨Z1366,(R Z5208 u91 91),Z1366,Z1366⟩,⟨Z2239,Z6010,Z2239,Z2239⟩,⟨(R u57 Z2918 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z885,Z4304,Z885,Z885⟩,⟨(R u1 Z1674 1),Z5339,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2413,(R (R Z6705 u64 64) u128 128),Z2413,Z2413⟩,⟨Z3093,(R (R Z7631 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3534,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1098,Z4640,Z1098,Z1098⟩,⟨Z1949,Z5528,Z1949,Z1949⟩,⟨Z2663,Z7004,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z422 65),Z3737,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),Z5108,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2097 57),Z5798,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2763 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z693 78),Z4162,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1439 96),Z5232,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2285,(R (R Z6290 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u121 Z2943 121),(R (R Z7485 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z924,(R Z4348 u91 91),Z924,Z924⟩,⟨(R Z1762 u106 106),Z5393,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2455,Z6790,Z2455,Z2455⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R Z7686 u64 64) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R Z7738 u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4404,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R Z5425 u91 91),Z1818,Z1818⟩,⟨Z2498,Z6853,Z2498,Z2498⟩⟩,⟨⟨Z228,Z3589,Z228,Z228⟩,⟨Z1151,Z4690,Z1151,Z1151⟩,⟨(R u103 Z2008 103),Z5572,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2695,Z7077,Z2695,Z2695⟩⟩,⟨⟨(R Z543 u91 91),Z3791,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1311,Z5166,Z1311,Z1311⟩,⟨(R u42 Z2160 42),Z5831,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7283,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u15 Z719 15),Z4208,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z5297,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2336,Z6526,Z2336,Z2336⟩,⟨(R u57 Z3003 57),(R Z7526 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3412,Z7788,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z4509,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R Z5477 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2581,(R Z6907 u94 94),Z2581,Z2581⟩⟩,⟨⟨(R u4 Z335 4),Z3647,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1172,Z4728,Z1172,Z1172⟩,⟨Z2030,Z5679,Z2030,Z2030⟩,⟨(R u53 Z2724 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3840,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1343,Z5187,Z1343,Z1343⟩,⟨Z2221,Z5857,Z2221,Z2221⟩,⟨Z2892,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z811,Z4278,Z811,Z811⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5322 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6654,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3061,(R (R Z7563 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3477,Z7835,(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z4623,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5498 u91 91),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2623,Z6941,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z377 68),Z3718,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1219 96),Z5085,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2064 103),Z5698,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2744 117),Z7182,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3883,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1397,(R Z5215 u91 91),Z1397,Z1397⟩,⟨(R u42 Z2243 42),Z6082,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z2926 57),(R Z7434 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z895,Z4312,Z895,Z895⟩,⟨(R u65 Z1694 65),Z5357,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,Z6725,Z2428,Z2428⟩,⟨(R Z3100 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3540,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1105,Z4652,Z1105,Z1105⟩,⟨Z1959,Z5552,Z1959,Z1959⟩,⟨Z2668,Z7023,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z3756,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5112,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z5807,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2783 117),Z7222,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4173,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1453,Z5252,Z1453,Z1453⟩,⟨(R Z2291 u106 106),Z6358,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2948 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z932,(R Z4355 u91 91),Z932,Z932⟩,⟨Z1773,Z5399,Z1773,Z1773⟩,⟨Z2463,Z6803,Z2463,Z2463⟩,⟨(R Z3233 u64 64),(R Z7691 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3351,(R Z7746 u94 94),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4412,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R Z5445 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2505 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z254 u14 14),Z3595,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1155,Z4698,Z1155,Z1155⟩,⟨(R u103 Z2012 103),Z5577,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2701,Z7089,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z548 4),Z3806,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,Z5171,Z1317,Z1317⟩,⟨Z2194,Z5838,Z2194,Z2194⟩,⟨(R u117 Z2845 117),Z7290,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z723 15),Z4228,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1566,Z5302,Z1566,Z1566⟩,⟨(R Z2346 u125 125),(R Z6545 u94 94),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u57 Z3013 57),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3418,(R (R Z7795 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z4592,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),(R Z5482 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2600,Z6915,Z2600,Z2600⟩⟩,⟨⟨(R u4 Z346 4),Z3675,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,Z5061,Z1181,Z1181⟩,⟨Z2046,Z5683,Z2046,Z2046⟩,⟨(R u53 Z2728 53),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3858,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1348,Z5194,Z1348,Z1348⟩,⟨Z2228,Z5865,Z2228,Z2228⟩,⟨Z2904,(R (R Z7391 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z840 65),Z4289,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1649 96),Z5328,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6674,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨(R Z3074 u64 64),(R (R Z7587 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3493,Z7844,(R u68 Z162 68)⟩,⟨Z1079,Z4632,Z1079,Z1079⟩,⟨Z1924,(R Z5503 u91 91),Z1924,Z1924⟩,⟨Z2645,(R (R Z6958 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z387,Z3725,Z387,Z387⟩,⟨(R u96 Z1228 96),(R Z5094 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2071,Z5704,Z2071,Z2071⟩,⟨(R u117 Z2751 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z679 78),(R Z3914 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1410,(R Z5221 u91 91),Z1410,Z1410⟩,⟨(R u42 Z2254 42),Z6150,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2930 121),(R Z7450 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z911,(R Z4324 u91 91),Z911,Z911⟩,⟨Z1712,Z5382,Z1712,Z1712⟩,⟨Z2433,(R Z6738 u94 94),Z2433,Z2433⟩,⟨(R Z3104 u128 128),(R Z7650 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3566,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,Z4662,Z1118,Z1118⟩,⟨Z1967,Z5556,Z1967,Z1967⟩,⟨Z2674,(R (R Z7033 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u42 Z450 42),Z3762,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1282 u91 91),Z5131,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u42 Z2138 42),Z5815,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u126 (R u117 Z2787 117) 126),Z7245,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨(R u15 Z707 15),Z4186,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1471,Z5257,Z1471,Z1471⟩,⟨Z2295,Z6406,Z2295,Z2295⟩,⟨(R u57 Z2955 57),Z7510,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z941,(R Z4360 u91 91),Z941,Z941⟩,⟨(R Z1790 u39 39),Z5404,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2472,Z6824,Z2472,Z2472⟩,⟨Z3256,(R (R Z7704 u64 64) u128 128),Z3256,Z3256⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36765 ok36765)
