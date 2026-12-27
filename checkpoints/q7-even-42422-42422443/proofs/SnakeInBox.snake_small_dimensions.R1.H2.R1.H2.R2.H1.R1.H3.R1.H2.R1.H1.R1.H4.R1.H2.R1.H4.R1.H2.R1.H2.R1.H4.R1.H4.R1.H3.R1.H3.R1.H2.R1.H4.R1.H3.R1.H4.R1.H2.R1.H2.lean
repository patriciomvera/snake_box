import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s26200 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112155286667271) (lf 90117) (lf 90117)) (node (lf 105015240155303) (lf 7896044233139708969014) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948557) (lf 1022438076188426328) (lf 16174948557) (lf 16174948557)) (node (lf 958547) (lf 8191210142822503530532) (lf 958547) (lf 958547))) (node (node (lf 13758472331) (lf 1080966174210916410) (lf 13758472331) (lf 13758472331)) (node (lf 1405154423445192728) (lf 8412697194487219961932) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 104576584816600607743361050) (lf 1153043559793541132) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 68727329366109) (lf 1153024871048380472) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1810587) (lf 139646432870444) (lf 1810587) (lf 1810587)) (node (lf 140750240579768) (lf 140754333827084) (lf 140750240579768) (lf 140750240579768)) (node (lf 128108474179749) (lf 1153018271696814102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277083) (lf 1153042465382170712) (lf 3277083) (lf 3277083))) (node (node (lf 127005875364007) (lf 7896125293534955274286) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 1022435873675477028) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 891809487940616224) (lf 1859755) (lf 1859755)) (lf 3490135))) (node (node (node (lf 106663500660870) (lf 837765197262700590) (lf 106663500660870) (lf 106663500660870)) (node (lf 11216124826914660876304) (lf 8855401025763917086774) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777875) (lf 7674485122781442850828) (lf 1777875) (lf 1777875)) (node (lf 1859795) (lf 7969840207837843128358) (lf 1859795) (lf 1859795))) (node (node (lf 1140973581) (lf 1080981567373705302) (lf 1140973581) (lf 1140973581)) (node (lf 9224218816401005428890) (lf 9298140915524447191126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353229) (lf 140747018076174) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 1153043562746331192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966841495) (lf 1144016568389681196) (lf 14966841495) (lf 14966841495)) (node (lf 13490495683) (lf 140747018821646) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266394278) (lf 8117540252421261557782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522861)) (node (node (lf 7046897705) (lf 8855473078959908634670) (lf 7046897705) (lf 7046897705)) (node (lf 59928551661581) (lf 1022435874480783408) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980517101) (lf 972880879511109664) (lf 16980517101) (lf 16980517101)) (lf 3424613))) (node (node (node (lf 598023) (lf 102263641554996) (lf 598023) (lf 598023)) (node (lf 33538930286629) (lf 9372080996614564446262) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 990868890009731084) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 8117396151526836600880) (lf 2023639) (lf 2023639))) (node (node (lf 936845489248256140) (lf 1144039658738401380) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 69823216672815) (lf 9298194960918998990938) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089183) (lf 7969849201842958352398) (lf 2089183) (lf 2089183)) (node (lf 3162371) (lf 1153043563014766652) (lf 3162371) (lf 3162371))) (node (node (lf 12013854883) (lf 1035953265466703916) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 1022424877887946778) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 1153012774407028762) (lf 132506789404841) (lf 132506789404841)) (lf 3277113)) (node (node (lf 3959775243) (lf 981886979388424244) (lf 3959775243) (lf 3959775243)) (node (lf 8117504253868195217548) (lf 1022435875286089788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 972891874627551264) (lf 17114718439) (lf 17114718439)) (lf 3457393))) (node (node (node (lf 1006739467) (lf 1135007169977434119) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091735) (lf 9371927876426256826426) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 7969840193544191967244) (lf 1777753) (lf 1777753)) (node (lf 15638143161) (lf 7969885249331675054128) (lf 15638143161) (lf 15638143161))) (node (node (lf 50031738707987) (lf 837765192095219756) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325103) (lf 1022401787203895308) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 8117261029244364079126) (lf 827491) (lf 827491)) (node (lf 3293453) (lf 8191345268403510935620) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 1144009971319865390) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 124809334456352) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 747687700647411744) (lf 909387) (lf 909387)) (lf 3293509)) (node (node (lf 90673421184014633310388236) (lf 1144031961552699444) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966907023) (lf 140752723673156) (lf 14966907023) (lf 14966907023)) (node (lf 132507057856721) (lf 1153012775078117412) (lf 132507057856721) (lf 132507057856721)) (lf 3359103)))) (node (node (node (node (lf 548871) (lf 126450682658823) (lf 548871) (lf 548871)) (node (lf 105015105872015) (lf 8855274924974350483510) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579089) (lf 1044959922616074328) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 8560280132286187012132) (lf 974899) (lf 974899))) (node (node (lf 1215980696489771014) (lf 1144016568994218042) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12416639145) (lf 8855464088253328293964) (lf 12416639145) (lf 12416639145)) (node (lf 9224362949183415074970) (lf 1153003977508569102) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020088513050138345532) (lf 1153025970560024632) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1810573) (lf 981884780365135916) (lf 1810573) (lf 1810573)) (node (lf 1597507) (lf 1022408384407977998) (lf 1597507) (lf 1597507)) (node (lf 1044961022799544484) (lf 7969840199041750106134) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277089) (lf 1153049062720471132) (lf 3277089) (lf 3277089))) (node (node (lf 8486322024707362447494) (lf 8043744282121173909550) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1794251) (lf 140754334023716) (lf 1794251) (lf 1794251)) (node (lf 9224444023323630321834) (lf 999895880608120864) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3440987))) (node (node (node (lf 1105927) (lf 981880382318559239) (lf 1105927) (lf 1105927)) (node (lf 16174686377) (lf 8486484158687564480566) (lf 16174686377) (lf 16174686377)) (node (lf 1777861) (lf 7969669056758351577100) (lf 1777861) (lf 1777861)) (node (lf 8389566565) (lf 8191210143922015158310) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214731789) (lf 1144031962157006934) (lf 2214731789) (lf 2214731789)) (node (lf 68723570860085) (lf 9298185951520720978006) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 8117315068041846112270) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 1153025970828460092) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122058542629014) (lf 1080976068271767596) (lf 122058542629014) (lf 122058542629014)) (node (lf 125907840344261) (lf 1022418280549646358) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 1153042460952985622) (lf 1908841) (lf 1908841)) (lf 3260721)) (node (node (lf 15637749927) (lf 9372026949020989390894) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939107644646129676) (lf 140754334122032) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484301) (lf 936853181466918944) (lf 16980484301) (lf 16980484301)) (lf 3457383))) (node (node (node (lf 335897) (lf 126452897726516) (lf 335897) (lf 335897)) (node (lf 11363716799950764785700) (lf 8486421110491804434490) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804250415255) (lf 7969732107153134878732) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783927) (lf 7010609521500759752752) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777027746147745798) (lf 1144040757645852679) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1432213954964668462) (lf 9372081016405773746266) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 6376071249) (lf 8117459183229922230286) (lf 6376071249) (lf 6376071249)) (node (lf 3514795) (lf 7969930293024530235454) (lf 3514795) (lf 3514795))) (node (node (lf 29140078338083) (lf 1080990361923141676) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503909063) (lf 124805575901216) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388489) (lf 8117396139432208695322) (lf 132506789388489) (lf 132506789388489)) (lf 3440955)) (node (node (lf 12550758563) (lf 1135009369000722484) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 1022424880303865918) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 140751447654432) (lf 17114718383) (lf 17114718383)) (lf 3424627))) (node (node (node (lf 10403029131) (lf 918836583665713157) (lf 10403029131) (lf 10403029131)) (node (lf 135802505322647) (lf 9371972912422530613306) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384969) (lf 8117423153333391573004) (lf 14564384969) (lf 14564384969)) (node (lf 135255501242552) (lf 8191291214212866113584) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1270064576834265106) (lf 1026916379263352876) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 17114325175) (lf 1022413881831981068) (lf 17114325175) (lf 17114325175)) (node (lf 1892579) (lf 972859988789952534) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 1153042464174211142) (lf 3244303) (lf 3244303))) (node (node (lf 88858040197222780681601030) (lf 8043600166933097791534) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 127558583386144) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 972867685371379744) (lf 614443) (lf 614443)) (lf 3260743)) (node (node (lf 1433647) (lf 1135026961187029044) (lf 1433647) (lf 1433647)) (node (lf 999913480043151502) (lf 1022438074980466758) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057660081) (lf 7674638258362913259556) (lf 132507057660081) (lf 132507057660081)) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 138546786959365) (lf 286739) (lf 286739)) (node (lf 8781505959783715651726) (lf 8043699250522946633782) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586579) (lf 1044959922884509788) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 7674638259462424887334) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11745239183) (lf 1035940073541779532) (lf 11745239183) (lf 11745239183)) (node (lf 33539064487979) (lf 9298194953222417596492) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 747675606019473422) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606779068) (lf 1153035866164822072) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10403111055) (lf 1144014369366392876) (lf 10403111055) (lf 10403111055)) (node (lf 14161600707) (lf 1022424877082640398) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 8191210135125922136086) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861)) (node (node (lf 3288670247) (lf 9371909855430677545006) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 1022421580158320678) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 936849882931986464) (lf 7584194637) (lf 7584194637)) (lf 3318163))) (node (node (node (lf 581639) (lf 1080959575597105159) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 8486529194683838267446) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 6493947545257412608012) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 7969930279830390702118) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 1135026961925505114) (lf 5436088337) (lf 5436088337)) (node (lf 1548475) (lf 9371981935014948159574) (lf 1548475) (lf 1548475)) (node (lf 69825364451415) (lf 7969786151448175050766) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067261) (lf 8117504244514963456060) (lf 17249067261) (lf 17249067261))) (node (node (lf 158331889188880) (lf 1026938369496236076) (lf 158331889188880) (lf 158331889188880)) (node (lf 1630279) (lf 1022435872735952918) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 990876586591125530) (lf 62129454227497) (lf 62129454227497)) (lf 3473717)) (node (node (lf 12416589993) (lf 981884780365135924) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 1022435875017654328) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584210991) (lf 140750239547424) (lf 7584210991) (lf 7584210991)) (lf 3309929))) (node (node (node (lf 1187975) (lf 138547525812276) (lf 1187975) (lf 1187975)) (node (lf 31339772698647) (lf 8043744288718243676218) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 1153012773467504652) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249001689) (lf 8560136023695180660784) (lf 17249001689) (lf 17249001689))) (node (node (lf 117659959222406) (lf 1144046255204073477) (lf 117659959222406) (lf 117659959222406)) (node (lf 12819292335) (lf 9372026978707803340900) (lf 12819292335) (lf 12819292335)) (node (lf 6241853473) (lf 8117504219226196017166) (lf 6241853473) (lf 6241853473)) (node (lf 3211529) (lf 8117540274411494113342) (lf 3211529) (lf 3211529))) (node (node (lf 88253503491431971867082756) (lf 1144046255204073516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 124807186710560) (lf 5436416071) (lf 5436416071)) (node (lf 16175145161) (lf 8117459189826991996954) (lf 16175145161) (lf 16175145161)) (lf 3244349)) (node (node (lf 33538124898317) (lf 1026932871938015284) (lf 33538124898317) (lf 33538124898317)) (node (lf 14966988999) (lf 140752723623998) (lf 14966988999) (lf 14966988999)) (node (lf 62129454063665) (lf 140751984590880) (lf 62129454063665) (lf 62129454063665)) (lf 3219847))) (node (node (node (lf 11476787339) (lf 981886979388424199) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 9298239979323086733370) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52233044189259) (lf 8117459182130410602508) (lf 52233044189259) (lf 52233044189259)) (node (lf 1040507) (lf 8191327243009885143088) (lf 1040507) (lf 1040507))) (node (node (lf 1794203) (lf 100059182432300) (lf 1794203) (lf 1794203)) (node (lf 12819308721) (lf 1022424876948422668) (lf 12819308721) (lf 12819308721)) (node (lf 64328477483045) (lf 7969732112650693017622) (lf 64328477483045) (lf 64328477483045)) (node (lf 3211543) (lf 8560262142076933308496) (lf 3211543) (lf 3211543))) (node (node (lf 100616656707747) (lf 9371765740242601426990) (lf 100616656707747) (lf 100616656707747)) (node (lf 15638077641) (lf 1022408385884373028) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 936839987327189024) (lf 2056429) (lf 2056429)) (lf 3391821)) (node (node (lf 34637770711055) (lf 1144039658134208564) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978770662473870) (lf 1022435876628267088) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9445818464107210014928) (lf 7969822192339821985828) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 102263641554949)))) (node (node (node (node (lf 1138823) (lf 95666571739182) (lf 1138823) (lf 1138823)) (node (lf 62125695688749) (lf 9371864823832450269238) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 140753059471464) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 7674674288259443916838) (lf 2023603) (lf 2023603))) (node (node (lf 1171595) (lf 1144026464598868044) (lf 1171595) (lf 1171595)) (node (lf 94905178124557991190806554) (lf 9372081008709192351820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353243) (lf 936826793187606542) (lf 16980353243) (lf 16980353243)) (node (lf 69826975227967) (lf 8191345261806441168952) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14966546575) (lf 1026922976333217836) (lf 14966546575) (lf 14966546575)) (node (lf 97926681079912863791333380) (lf 1022438071222370318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1153030366324899862) (lf 128108608413863) (lf 128108608413863)) (lf 3309863)) (node (node (lf 3825541157) (lf 8486529190285791756334) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140421) (lf 140754334040102) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 855787287454646304) (lf 8389501005) (lf 8389501005)) (lf 3490145))) (node (node (node (lf 1630343) (lf 1144009971924451374) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 9298194941127789690934) (lf 12282388643) (lf 12282388643)) (node (lf 65426780905495) (lf 846753699786391564) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798647) (lf 8191345251910836518950) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940559) (lf 1080989262411497479) (lf 14026940559) (lf 14026940559)) (node (lf 1564735) (lf 8855464095949909688410) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 7010609502809062080526) (lf 17114587355) (lf 17114587355)) (node (lf 17249050865) (lf 8191327249606954909756) (lf 17249050865) (lf 17249050865))) (node (node (lf 11208532131) (lf 1026940568519524396) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504451858438) (lf 140752723296278) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257893) (lf 1153011674895384602) (lf 15638257893) (lf 15638257893)) (lf 3522871)) (node (node (lf 1400875) (lf 1135007169977434164) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 140754334187576) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 936857579513495584) (lf 16175194343) (lf 16175194343)) (lf 3285391))) (node (node (node (lf 1646737) (lf 981884783385329718) (lf 1646737) (lf 1646737)) (node (lf 93696104730988573316399126) (lf 9371909862027747311674) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 8560081960708442816524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577667257) (lf 7674728336952530599984) (lf 16577667257) (lf 16577667257))) (node (node (lf 3825475609) (lf 1144052852273938439) (lf 3825475609) (lf 3825475609)) (node (lf 17114325167) (lf 9372081023002843512934) (lf 17114325167) (lf 17114325167)) (node (lf 1585318752055656480) (lf 1153040261392826382) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3326217) (lf 1153042463637340222) (lf 3326217) (lf 3326217))) (node (node (lf 125355601207458) (lf 981880382318608430) (lf 125355601207458) (lf 125355601207458)) (node (lf 5973286981) (lf 124808529051680) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 8117540254620284813338) (lf 893003) (lf 893003)) (lf 3547567)) (node (node (lf 33538124849165) (lf 1144026463994478644) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040730767) (lf 1022435875822960708) (lf 16040730767) (lf 16040730767)) (node (lf 13577312604388730732592) (lf 1044957166320730144) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3441021))) (node (node (node (lf 1155085) (lf 1035930175722176517) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 8486466156383682871372) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 8117540246923703418892) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089211) (lf 1153042462697816112) (lf 2089211) (lf 2089211))) (node (node (lf 14698111115) (lf 125351036878892) (lf 14698111115) (lf 14698111115)) (node (lf 17248526521) (lf 1022438071088152588) (lf 17248526521) (lf 17248526521)) (node (lf 107598382910851810972958756) (lf 8191102048734865047574) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326231) (lf 1153042464845299792) (lf 3326231) (lf 3326231))) (node (node (lf 127005875314855) (lf 8486340039101441851438) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107537483) (lf 1022421580024102948) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 140748628738080) (lf 2056431) (lf 2056431)) (lf 3211601)) (node (node (lf 91277957943850287122169870) (lf 1135039055815114804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965257) (lf 1022439175163199568) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464106941382832) (lf 7010609514903689986084) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3490021383))))) (node (node (node (node (node (lf 155653) (lf 117656804573228) (lf 155653) (lf 155653)) (node (lf 97318524477583) (lf 8043618185729653817398) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 1130524467245318232) (lf 14027432081) (lf 14027432081)) (node (lf 958515) (lf 1153025969217847332) (lf 958515) (lf 958515))) (node (node (lf 13758505101) (lf 1135009369000722437) (lf 13758505101) (lf 13758505101)) (node (lf 1405154423310975000) (lf 8855419052257054507084) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 104576584825607806998102042) (lf 675618011578810382) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675347548) (lf 7674701319752812838968) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684845197) (lf 837769590141796396) (lf 12684845197) (lf 12684845197)) (node (lf 140750240579760) (lf 1022399588314824718) (lf 140750240579760) (lf 140750240579760)) (node (lf 1062977070778040516) (lf 7674674279463350894614) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178785) (lf 1153043564893814872) (lf 3178785) (lf 3178785))) (node (node (lf 6715398561535624495238) (lf 8043699246124900122670) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698520779) (lf 1022438072698765348) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 936845484885409824) (lf 2056395) (lf 2056395)) (lf 3277145))) (node (node (node (lf 106501) (lf 918829990555516974) (lf 106501) (lf 106501)) (node (lf 11879702697) (lf 9298122883533751631926) (lf 11879702697) (lf 11879702697)) (node (lf 1728709) (lf 7969633027961332547596) (lf 1728709) (lf 1728709)) (node (lf 1859763) (lf 1153024869840420902) (lf 1859763) (lf 1859763))) (node (node (lf 2214731791) (lf 1135024762902249558) (lf 2214731791) (lf 2214731791)) (node (lf 9224227823600260169882) (lf 9371927891819419615318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810637) (lf 7969732108252646506510) (lf 1810637) (lf 1810637)) (node (lf 14093884496544365527102) (lf 7969849227131725791292) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966841487) (lf 963882476215304236) (lf 14966841487) (lf 14966841487)) (node (lf 13758931139) (lf 140754333843470) (lf 13758931139) (lf 13758931139)) (node (lf 8781695141208057757862) (lf 8191327228716233981974) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440943)) (node (node (lf 11342766245) (lf 9298194936729743179822) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947140) (lf 1022438073504071728) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177933) (lf 990895278289027104) (lf 16175177933) (lf 16175177933)) (lf 3457381))) (node (node (node (lf 204817) (lf 112159246352436) (lf 204817) (lf 204817)) (node (lf 64325255864357) (lf 7896125300132025040954) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881991) (lf 999876089398689804) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023607) (lf 8191183127821809025072) (lf 2023607) (lf 2023607))) (node (node (lf 1812127763) (lf 1080990361923141639) (lf 1812127763) (lf 1812127763)) (node (lf 1432179320012849198) (lf 9371981937213971415130) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 6376104025) (lf 8117423154432903200782) (lf 6376104025) (lf 6376104025)) (node (lf 3293443) (lf 1153029269497610302) (lf 3293443) (lf 3293443))) (node (node (lf 12013887651) (lf 1080989262411497516) (lf 12013887651) (lf 12013887651)) (node (lf 14430036163) (lf 1022431474957811738) (lf 14430036163) (lf 14430036163)) (node (lf 15638257865) (lf 6936768489915630878746) (lf 15638257865) (lf 15638257865)) (lf 3309881)) (node (node (lf 11745452195) (lf 1026922976333217844) (lf 11745452195) (lf 11745452195)) (node (lf 8707800064226900869260) (lf 1044959920737026108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 990906273405468704) (lf 1958119) (lf 1958119)) (lf 3482023))) (node (node (node (lf 1812045835) (lf 1144014369366392837) (lf 1812045835) (lf 1812045835)) (node (lf 101717107859607) (lf 8486529196882861523002) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 8117414146134136815628) (lf 5973401673) (lf 5973401673)) (node (lf 140753999036632) (lf 1153030368069730352) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 50031738707979) (lf 918829986595848236) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325179) (lf 124803965255692) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 738672804677025814) (lf 843875) (lf 843875)) (node (lf 3326221) (lf 7969930297422576746566) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 6863008546213539004462) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 138003473989664) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 792723697592205344) (lf 909355) (lf 909355)) (lf 3342661)) (node (node (lf 90673421238059478307651596) (lf 1026940568519524404) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040648847) (lf 140754334285892) (lf 16040648847) (lf 16040648847)) (node (lf 132507057856689) (lf 6789194542823244169252) (lf 132507057856689) (lf 132507057856689)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 126452897726508) (lf 155659) (lf 155659)) (node (lf 7010555477762724118670) (lf 9297996782744185028662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1080978823225868432) (lf 140752723837016) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 811091) (lf 1153042461892509732) (lf 811091) (lf 811091))) (node (node (lf 9961448974183116652550) (lf 981896878013235276) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1515689) (lf 9298185946023162839116) (lf 1515689) (lf 1515689)) (node (lf 9224371956382669815962) (lf 8117261024846317568014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852565098911132447113276) (lf 1153030368606601272) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1810621) (lf 1026920777309929516) (lf 1810621) (lf 1810621)) (node (lf 4765294659) (lf 1022413881966198798) (lf 4765294659) (lf 4765294659)) (node (lf 1062975421309026468) (lf 8191201127926667378710) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522851) (lf 1153049062854688862) (lf 3522851) (lf 3522851))) (node (node (lf 8486322024707295297670) (lf 8412679163596036030510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663115) (lf 1022413883576811558) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 1044931877552914464) (lf 1941613) (lf 1941613)) (lf 3473755))) (node (node (node (lf 122887) (lf 981880385338818606) (lf 122887) (lf 122887)) (node (lf 16174686353) (lf 8855419040162426601526) (lf 16174686353) (lf 16174686353)) (node (lf 1810629) (lf 8117243009348296425484) (lf 1810629) (lf 1810629)) (node (lf 8389566517) (lf 1153025969352065062) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473613) (lf 1026940570868416602) (lf 3288473613) (lf 3288473613)) (node (lf 68723570860077) (lf 9371972927815693402198) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376087639) (lf 1153012773601722382) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099733975230) (lf 1153029269363392572) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122058542629006) (lf 1135019264605519916) (lf 122058542629006) (lf 122058542629006)) (node (lf 15369576645) (lf 1022420479572934678) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243941) (lf 8560289131788860375062) (lf 62129454243941) (lf 62129454243941)) (lf 3309873)) (node (node (lf 11879653541) (lf 9372080992216517935150) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114897932) (lf 1022420481854636088) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 972881979022753824) (lf 1957999) (lf 1957999)) (lf 3539303))) (node (node (node (lf 598041) (lf 131950455947316) (lf 598041) (lf 598041)) (node (lf 1499191) (lf 8855355991966666555450) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 8117306059743079727116) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 7674692308155511570480) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 1144040758250029158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819325111) (lf 9298194966416557129828) (lf 12819325111) (lf 12819325111)) (node (lf 6376071201) (lf 8191246159524894654478) (lf 6376071201) (lf 6376071201)) (node (lf 3547567) (lf 8117504245614475083838) (lf 3547567) (lf 3547567))) (node (node (lf 55528894275619) (lf 1135033558256893996) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466154191170060422) (lf 124805710135328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 1153022670011826202) (lf 132506789388457) (lf 132506789388457)) (lf 3473723)) (node (node (lf 12550758539) (lf 1144016568389681204) (lf 12550758539) (lf 12550758539)) (node (lf 14027415751) (lf 1022431477373730878) (lf 14027415751) (lf 14027415751)) (node (lf 1958063) (lf 990910671452045344) (lf 1958063) (lf 1958063)) (lf 3252619))) (node (node (node (lf 11476770955) (lf 918836587625283642) (lf 11476770955) (lf 11476770955)) (node (lf 135801968320663) (lf 8855473085556978401338) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777879) (lf 1153025967607234572) (lf 1777879) (lf 1777879)) (node (lf 140753059381432) (lf 8560226095687728234544) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1270064576834265098) (lf 1080959575597105196) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12819341497) (lf 1022418279878557708) (lf 12819341497) (lf 12819341497)) (node (lf 1859779) (lf 990874387567869974) (lf 1859779) (lf 1859779)) (node (lf 3260687) (lf 1153043563685855302) (lf 3260687) (lf 3260687))) (node (node (lf 88859811084653856798556166) (lf 8412535048407959912494) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 17180680224) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 990882084149297184) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3293511)) (node (node (lf 34637904994343) (lf 1144034160575987764) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074081079438) (lf 1044959921408114758) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 141303419314385) (lf 7969786163542802956324) (lf 141303419314385) (lf 141303419314385)) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 138547525812268) (lf 548883) (lf 548883)) (node (lf 8781505959783715618958) (lf 8412634131997808754742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761491) (lf 140752723869788) (lf 1761491) (lf 1761491)) (node (lf 2056439) (lf 8117360117232259432486) (lf 2056439) (lf 2056439))) (node (node (lf 1187983) (lf 1080976068271767559) (lf 1187983) (lf 1187983)) (node (lf 94905178124558541550665770) (lf 9371981929517390020684) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605901) (lf 792711602964267022) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513899808129212) (lf 8117540271112959230008) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12819062935) (lf 918836583665713196) (lf 12819062935) (lf 12819062935)) (node (lf 8338874188302428700867) (lf 1022425976594284558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1153025968278323222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162407)) (node (node (lf 3825541159) (lf 8855419035764380090414) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921869) (lf 1022424878693253158) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 972878680487821344) (lf 7584194605) (lf 7584194605)) (lf 3375457))) (node (node (node (lf 1171591) (lf 1080959577141149742) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 9298185933928534933558) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1153006176397639692) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 1153035864956862502) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 1144034160575987719) (lf 5436219409) (lf 5436219409)) (node (lf 16980091067) (lf 9298239994716249522262) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 8117360104038119899150) (lf 14967070935) (lf 14967070935)) (node (lf 17249067249) (lf 8191291220809935880252) (lf 17249067249) (lf 17249067249))) (node (node (lf 1335331) (lf 1080981565829988396) (lf 1335331) (lf 1335331)) (node (lf 12027664485213765386246) (lf 1022439171270885398) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282128667113555558440) (lf 140747823382554) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522869)) (node (node (lf 15637815465) (lf 1026920777309929524) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323589) (lf 1022438074040942648) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 990899676335603744) (lf 8523735143) (lf 8523735143)) (lf 3359083))) (node (node (node (lf 1384583) (lf 139646432870407) (lf 1384583) (lf 1384583)) (node (lf 34638307581975) (lf 8486466146488078221370) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 7674638245168773726220) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001657) (lf 1153024870511509552) (lf 17249001657) (lf 17249001657))) (node (node (lf 2214797335) (lf 1144046255204073479) (lf 2214797335) (lf 2214797335)) (node (lf 1564855) (lf 9372081021903331885156) (lf 1564855) (lf 1564855)) (node (lf 6241787937) (lf 1153035863346249742) (lf 6241787937) (lf 6241787937)) (node (lf 3227913) (lf 8191327250706466537534) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 1144052852273938476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 124807320944672) (lf 5973286983) (lf 5973286983)) (node (lf 16175145129) (lf 7969930273233320935450) (lf 16175145129) (lf 16175145129)) (lf 3162431)) (node (node (lf 33538393350181) (lf 1035940071326974004) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027382927) (lf 140754334236734) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510992464) (lf 999920069864292384) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3375485))) (node (node (node (lf 11476885643) (lf 981886982408585274) (lf 11476885643) (lf 11476885643)) (node (lf 9076626847213796245654) (lf 9372026955618059157562) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189211) (lf 7969930265536739541004) (lf 52233044189211) (lf 52233044189211)) (node (lf 1007707) (lf 8560262124484747264048) (lf 1007707) (lf 1007707))) (node (node (lf 12550627467) (lf 112155286732844) (lf 12550627467) (lf 12550627467)) (node (lf 17248542905) (lf 1022425976460066828) (lf 17248542905) (lf 17248542905)) (node (lf 57731139018789) (lf 8191093041535610290198) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 1153040265822011472) (lf 3227927) (lf 3227927))) (node (node (lf 127004935774371) (lf 7896044228741662457902) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638143177) (lf 1022413883442593828) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 972868784883023904) (lf 1941707) (lf 1941707)) (lf 3457357)) (node (node (lf 91276186993368266130636814) (lf 1080990361923141684) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 1130522267685158992) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014896) (lf 8117396144929766834212) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 126452897726469)))) (node (node (node (node (lf 1335431) (lf 819750793317302279) (lf 1335431) (lf 1335431)) (node (lf 62125695688745) (lf 8043744286519220420662) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134467) (lf 140754334580840) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 8560118003799113007142) (lf 2056419) (lf 2056419))) (node (node (lf 11745222795) (lf 981902375571374166) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150620029098) (lf 8412697199984778100822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810651) (lf 972855590743441422) (lf 1810651) (lf 1810651)) (node (lf 69826438225983) (lf 8560280143281303289912) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966841499) (lf 1035930175722176556) (lf 14966841499) (lf 14966841499)) (node (lf 11953940559313576148996) (lf 1044959917650018318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 8117504223624242528278) (lf 131407143297191) (lf 131407143297191)) (lf 3440941)) (node (node (lf 7046766629) (lf 8855464071760653877294) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1022418282294476848) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 882808885621522464) (lf 8389500973) (lf 8389500973)) (lf 3514795))) (node (node (node (lf 139271) (lf 100064618266676) (lf 139271) (lf 139271)) (node (lf 12550824099) (lf 9371981917422762115126) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 855760899175350284) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1153042462026727462) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 1135032458745249797) (lf 11879456909) (lf 11879456909)) (node (lf 34638576148527) (lf 9298185953719744233562) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587351) (lf 7969840194643703595022) (lf 17114587351) (lf 17114587351)) (node (lf 2105597) (lf 1153040264479834172) (lf 2105597) (lf 2105597))) (node (node (lf 11476967587) (lf 1080983764853276716) (lf 11476967587) (lf 11476967587)) (node (lf 13490512067) (lf 140754333909014) (lf 13490512067) (lf 13490512067)) (node (lf 128108608659625) (lf 6936723453919357091866) (lf 128108608659625) (lf 128108608659625)) (lf 3178809)) (node (node (lf 3154485291) (lf 1144014369366392884) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 1022421581634715708) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 972886377069330464) (lf 17114734831) (lf 17114734831)) (lf 3375473))) (node (node (node (lf 1646761) (lf 1035927978913873974) (lf 1646761) (lf 1646761)) (node (lf 101717107957927) (lf 8486484160886587736122) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 1153018271025725452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248887001) (lf 7969876242132420296752) (lf 17248887001) (lf 17248887001))) (node (node (lf 5972959257) (lf 1144052852877934716) (lf 5972959257) (lf 5972959257)) (node (lf 2089151) (lf 9372081028500401651824) (lf 2089151) (lf 2089151)) (node (lf 1585318752055590944) (lf 8191345238716696985614) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3178765) (lf 1153043563148984382) (lf 3178765) (lf 3178765))) (node (node (lf 125355601207458) (lf 1026916379263402030) (lf 125355601207458) (lf 125355601207458)) (node (lf 7047028805) (lf 138002668584992) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 8191327230915257237530) (lf 892971) (lf 892971)) (lf 3178821)) (node (node (lf 59927477723173) (lf 981902372551442484) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966939847) (lf 1022438074846249028) (lf 14966939847) (lf 14966939847)) (node (lf 132507192074449) (lf 140752387293216) (lf 132507192074449) (lf 132507192074449)) (lf 3473789))) (node (node (node (lf 9887652990688889487364) (lf 1035930175722176519) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772813337) (lf 8855401037858544992332) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961290) (lf 8191327223218675843084) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056411) (lf 1153043562209460272) (lf 2056411) (lf 2056411))) (node (node (lf 14698373275) (lf 126450682724396) (lf 14698373275) (lf 14698373275)) (node (lf 17248526513) (lf 1022439170599796748) (lf 17248526513) (lf 17248526513)) (node (lf 107598678076771388835266596) (lf 1153012774138593302) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162395) (lf 1153043564356943952) (lf 3162395) (lf 3162395))) (node (node (lf 100617059360931) (lf 8855274920576303972398) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107521091) (lf 1022424878559035428) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 828759092217905184) (lf 1958091) (lf 1958091)) (lf 3408215)) (node (node (lf 91277957943850287122137102) (lf 1144046255204073524) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965201) (lf 1130525566220091472) (lf 7583965201) (lf 7583965201)) (node (lf 9445818463007429755056) (lf 7969840206738331500580) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 9060122668))))) (node (node (node (node (node (lf 90119) (lf 125351036813319) (lf 90119) (lf 90119)) (node (lf 105015240155279) (lf 8412553067204515938358) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948553) (lf 1022439175700070488) (lf 16174948553) (lf 16174948553)) (node (lf 974947) (lf 1153035864822644772) (lf 974947) (lf 974947))) (node (node (lf 112159850864778) (lf 1135009369739460666) (lf 112159850864778) (lf 112159850864778)) (node (lf 12416639145) (lf 9298140910026889052236) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675210) (lf 8117243010447808053262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050675347516) (lf 8117423177522647384120) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832607387) (lf 918834384642424876) (lf 14832607387) (lf 14832607387)) (node (lf 140750240546992) (lf 124804099473422) (lf 140750240546992) (lf 140750240546992)) (node (lf 1062977070778040484) (lf 8117396137233185439766) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211553) (lf 8560289170271767347292) (lf 3211553) (lf 3211553))) (node (node (lf 8486285992611741450374) (lf 9298077843139431333934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 1044959919126413348) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 972874282441244704) (lf 2056363) (lf 2056363)) (lf 3359067))) (node (node (node (lf 303109) (lf 963865983540641799) (lf 303109) (lf 303109)) (node (lf 11879702673) (lf 9371909859828724056118) (lf 11879702673) (lf 11879702673)) (node (lf 14832836805) (lf 8117206980551277395980) (lf 14832836805) (lf 14832836805)) (node (lf 1728691) (lf 7674701309857208188966) (lf 1728691) (lf 1728691))) (node (node (lf 3288473615) (lf 1144031961552699397) (lf 3288473615) (lf 3288473615)) (node (lf 1548349) (lf 8486529212276024311894) (lf 1548349) (lf 1548349)) (node (lf 2072797) (lf 1153011674090078222) (lf 2072797) (lf 2072797)) (node (lf 115457101795695841518534718) (lf 8117423179721670639676) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 104463940632718) (lf 981896874993221676) (lf 104463940632718) (lf 104463940632718)) (node (lf 15369543875) (lf 124804636344342) (lf 15369543875) (lf 15369543875)) (node (lf 9076843046387410583718) (lf 1153040261929697302) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457327)) (node (node (lf 11879653543) (lf 9371981913024715604014) (lf 11879653543) (lf 11879653543)) (node (lf 100344237589254090412032012) (lf 1044959919931719728) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484325) (lf 999902477677985824) (lf 16980484325) (lf 16980484325)) (lf 3408231))) (node (node (node (lf 335889) (lf 119855827861556) (lf 335889) (lf 335889)) (node (lf 93091568025198314593337380) (lf 8043699252721969889338) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 140746883858444) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 8560118009296671146032) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 1080990363466727526) (lf 1237015) (lf 1237015)) (node (lf 1432213954964701238) (lf 9298239996915272777818) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 6376104017) (lf 1153025967741452302) (lf 6376104017) (lf 6376104017)) (node (lf 3326211) (lf 8191246185913173721150) (lf 3326211) (lf 3326211))) (node (node (lf 8338730055520019054755) (lf 1135032458745249836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 1022435873004388378) (lf 15503777987) (lf 15503777987)) (node (lf 15638257833) (lf 8117360110635189665818) (lf 15638257833) (lf 15638257833)) (lf 3359035)) (node (node (lf 12550791339) (lf 1035930175722176564) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132620) (lf 140752723607612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 999913472794427424) (lf 16040911023) (lf 16040911023)) (lf 3359091))) (node (node (node (lf 1812062219) (lf 1144014369366392839) (lf 1812062219) (lf 1812062219)) (node (lf 135802102669463) (lf 8855464078357723643962) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 1153024868095590412) (lf 5973401625) (lf 5973401625)) (node (lf 140753999036600) (lf 7969930285327948841008) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1270046982567772170) (lf 963865983540641836) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12819292335) (lf 1022407284762116108) (lf 12819292335) (lf 12819292335)) (node (lf 811043) (lf 792716001010778134) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 1153040265150922822) (lf 3162383) (lf 3162383))) (node (node (lf 30239724199971) (lf 7527091332868290822190) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027399367) (lf 124809468690464) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 828752495148040224) (lf 811083) (lf 811083)) (lf 3162439)) (node (node (lf 90673421238057828838834188) (lf 1035947767908483124) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845455) (lf 1022431477910601798) (lf 16040845455) (lf 16040845455)) (node (lf 141303419347153) (lf 6936768495413189017636) (lf 141303419347153) (lf 141303419347153)) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 131948911886341) (lf 286731) (lf 286731)) (node (lf 8781505959783715651750) (lf 9371783759039157452854) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 140754334449752) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 6789194543922755797030) (lf 811059) (lf 811059))) (node (node (lf 1215997189231337478) (lf 1026932871938015239) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 1531963) (lf 9371972922318135263308) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1153006176531857422) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 8117504242315940200504) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14832607373) (lf 1035927976698888236) (lf 14832607373) (lf 14832607373)) (node (lf 5570650179) (lf 1022418280012775438) (lf 5570650179) (lf 5570650179)) (node (lf 1892455) (lf 1153024868766679062) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 1384489) (lf 8855401021365870575662) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 1022418281623388198) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 140749299908640) (lf 7584194661) (lf 7584194661)) (lf 3490139))) (node (node (node (lf 188423) (lf 1026916381612605486) (lf 188423) (lf 188423)) (node (lf 1080961229026295952) (lf 9298140897932261146678) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 120960776290500) (lf 8191029985643268849676) (lf 120960776290500) (lf 120960776290500)) (node (lf 7852564533) (lf 1153029267886997542) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 1035947770123173978) (lf 5435957261) (lf 5435957261)) (node (lf 68723570810925) (lf 8855473100950141190230) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523604059) (lf 6936768483318561112078) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099197104318) (lf 1153030368875036732) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 122058542596238) (lf 1144026463994478636) (lf 122058542596238) (lf 122058542596238)) (node (lf 15369609413) (lf 1022424877619511318) (lf 15369609413) (lf 15369609413)) (node (lf 57731273498697) (lf 936833390257373210) (lf 57731273498697) (lf 57731273498697)) (lf 3375413)) (node (node (lf 12416524453) (lf 837769590141796404) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 1022421581366280248) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 990896377800671264) (lf 7584211047) (lf 7584211047)) (lf 3211625))) (node (node (node (lf 598057) (lf 138546787024901) (lf 598057) (lf 598057)) (node (lf 34638441930791) (lf 9298077849736501100602) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 1153011673955860492) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 7969840213335401267248) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238889312262) (lf 1135039055815114757) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325103) (lf 9371981942711529554020) (lf 12819325103) (lf 12819325103)) (node (lf 6376005665) (lf 1153030365788028942) (lf 6376005665) (lf 6376005665)) (node (lf 3383707) (lf 8191291221909447508030) (lf 3383707) (lf 3383707))) (node (node (lf 29140078370853) (lf 1144040757645852716) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 124806381305888) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 1153024869035114522) (lf 15638241481) (lf 15638241481)) (lf 3506491)) (node (node (lf 837765199679471754) (lf 963882476215304244) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966989003) (lf 1022435875420307518) (lf 14966989003) (lf 14966989003)) (node (lf 1974385) (lf 999917870841004064) (lf 1974385) (lf 1974385)) (lf 3449251))) (node (node (node (lf 13624254603) (lf 963872580610506759) (lf 13624254603) (lf 13624254603)) (node (lf 7010591510958326464662) (lf 9298194943326812946490) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777865) (lf 8117450174931155845132) (lf 1777865) (lf 1777865)) (node (lf 2056315) (lf 1153035865627951152) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 1135002771930857516) (lf 1269899) (lf 1269899)) (node (lf 12819341489) (lf 1022420478901846028) (lf 12819341489) (lf 12819341489)) (node (lf 1859747) (lf 999881586956828694) (lf 1859747) (lf 1859747)) (node (lf 3293455) (lf 8117540284307098763344) (lf 3293455) (lf 3293455))) (node (node (lf 88859811120682653817520134) (lf 8855256906177794457646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 17181728800) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 140748494503968) (lf 1958125) (lf 1958125)) (lf 3342663)) (node (node (lf 26941189316623) (lf 1080989262411497524) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159822) (lf 140752723689542) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132506789224625) (lf 8560081973902582349860) (lf 132506789224625) (lf 132506789224625)) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 139646432804871) (lf 548899) (lf 548899)) (node (lf 8781505959233624260750) (lf 8486421108292781178934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794259) (lf 140754334482524) (lf 1794259) (lf 1794259)) (node (lf 2023651) (lf 8560081975002093977638) (lf 2023651) (lf 2023651))) (node (node (lf 11745239183) (lf 1135019264605519877) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550600218) (lf 9298239989218691383372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 846754799298019342) (lf 8389369933) (lf 8389369933)) (node (lf 1139548160517701820) (lf 8191327247407931654200) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14966546583) (lf 963872580610506796) (lf 14966546583) (lf 14966546583)) (node (lf 1613893) (lf 1022431474152505358) (lf 1613893) (lf 1613893)) (node (lf 108202919607636519910162470) (lf 8191237156723686408214) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3227943)) (node (node (lf 7046766631) (lf 9298140893534214635566) (lf 7046766631) (lf 7046766631)) (node (lf 51132458688581) (lf 1044959919260631078) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501029) (lf 990893079265738784) (lf 8389501029) (lf 8389501029)) (lf 3408225))) (node (node (node (lf 1237127) (lf 1135002772669693998) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 9371972910223507357750) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 738667307118886924) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 8117540261217354580006) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731956877) (lf 1144034161180262490) (lf 9731956877) (lf 9731956877)) (node (lf 16980091067) (lf 9372026971011221946454) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 1153018271159943182) (lf 14967070935) (lf 14967070935)) (node (lf 2105599) (lf 1153035866433257532) (lf 2105599) (lf 2105599))) (node (node (lf 2617548835) (lf 1135024762163740716) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 1130525562327777302) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960214593576) (lf 6493992588950267789338) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3424567)) (node (node (lf 15637881001) (lf 1035927976698888244) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 1044959920468590648) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 999906875724562464) (lf 7449927727) (lf 7449927727)) (lf 3391851))) (node (node (node (lf 1646727) (lf 139647037456436) (lf 1646727) (lf 1646727)) (node (lf 93696104730989123407855654) (lf 8855401027962940342330) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 7969786150348663422988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577798361) (lf 8117423173124600873008) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825410071) (lf 1144046255808168048) (lf 3825410071) (lf 3825410071)) (node (lf 17114325175) (lf 9298240003512342544486) (lf 17114325175) (lf 17114325175)) (node (lf 5973352481) (lf 8117540248023215046670) (lf 5973352481) (lf 5973352481)) (node (lf 3260681) (lf 1153040264614051902) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 837765192095268910) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 124807723647008) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 8117504225823265783834) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309887)) (node (node (lf 26941055082509) (lf 1080976068271767604) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845521) (lf 1022425980218163268) (lf 16040845521) (lf 16040845521)) (node (lf 13577312605488510992432) (lf 1044956066809085984) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3391869))) (node (node (node (lf 13624369291) (lf 1026922976333217797) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 9372080998813587701818) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 8117504218126684389388) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007675) (lf 1153040263674527792) (lf 1007675) (lf 1007675))) (node (node (lf 14698373275) (lf 117653515960364) (lf 14698373275) (lf 14698373275)) (node (lf 17248542897) (lf 1022431474018287628) (lf 17248542897) (lf 17248542897)) (node (lf 107598678076773038304280644) (lf 1153011674626949142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 8191345275000580702288) (lf 3277079) (lf 3277079))) (node (node (lf 100617059377319) (lf 8043618181331607306286) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769540) (lf 1022418281489170468) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941675) (lf 990883183660941344) (lf 1941675) (lf 1941675)) (lf 3490125)) (node (node (lf 91277957943850287122169894) (lf 1135033558256894004) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965261) (lf 1022438075651555408) (lf 7583965261) (lf 7583965261)) (node (lf 8892402629997261095088) (lf 8560118002699601379364) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 138547525812229)))) (node (node (node (node (lf 1597579) (lf 819750798753185838) (lf 1597579) (lf 1597579)) (node (lf 62125695688721) (lf 8412679167994082541622) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698569923) (lf 639588115048153100) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 1153022670817132582) (lf 2056403) (lf 2056403))) (node (node (lf 1433743) (lf 1035945571099918422) (lf 1433743) (lf 1433743)) (node (lf 9224227824150620029082) (lf 8486484176279750525014) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 990869989521358862) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529118) (lf 1153042463234687032) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819030159) (lf 1080966172666970156) (lf 12819030159) (lf 12819030159)) (node (lf 11953940561512800755716) (lf 140747018625038) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805189808295) (lf 8191291199919214952470) (lf 135805189808295) (lf 135805189808295)) (lf 3457325)) (node (node (lf 3825606697) (lf 9298185929530488422446) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 1022420481317765168) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 891816085010481184) (lf 7315497005) (lf 7315497005)) (lf 3375461))) (node (node (node (lf 204807) (lf 102258474123269) (lf 204807) (lf 204807)) (node (lf 102266796662946) (lf 9298239977124063477814) (lf 102266796662946) (lf 102266796662946)) (node (lf 103367511432038939215151126) (lf 936825693675978764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089207) (lf 1153043561538371622) (lf 2089207) (lf 2089207))) (node (node (lf 14026940557) (lf 1135032459483644004) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705591) (lf 9371972930014716657754) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827031) (lf 8117414147233648443406) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 8191345264005464424508) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013838499) (lf 1135026961187029036) (lf 12013838499) (lf 12013838499)) (node (lf 14430052551) (lf 124804904779802) (lf 14430052551) (lf 14430052551)) (node (lf 16175145191) (lf 8117315074638915878938) (lf 16175145191) (lf 16175145191)) (lf 3211577)) (node (node (lf 3959791659) (lf 918836583665713204) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629901) (lf 1022424880169648188) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974511) (lf 999907975236206624) (lf 1974511) (lf 1974511)) (lf 3408241))) (node (node (node (lf 109962438246534) (lf 1080963973643681799) (lf 109962438246534) (lf 109962438246534)) (node (lf 101717107957911) (lf 8855419042361449857082) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 7969822179145682452492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248886969) (lf 8560172052492199690288) (lf 17248886969) (lf 17248886969))) (node (node (lf 5973155865) (lf 95661001654316) (lf 5973155865) (lf 5973155865)) (node (lf 105015911309487) (lf 1022395190134030348) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585318751787155488) (lf 1153042460416114702) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3195149) (lf 8191291225207982391364) (lf 3195149) (lf 3195149))) (node (node (lf 15302172834) (lf 1080959575597154350) (lf 15302172834) (lf 15302172834)) (node (lf 5973352521) (lf 124809065988128) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 8191345245313766752282) (lf 909411) (lf 909411)) (lf 3195205)) (node (node (lf 90671650296583557193433100) (lf 1080981565829988404) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13624729743) (lf 1022439174357893188) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363505) (lf 140753058463776) (lf 141303419363505) (lf 141303419363505)) (lf 3506557))) (node (node (node (lf 9887797105876965343236) (lf 1035930177937129530) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11511025036863824265240) (lf 9298122895628379537484) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357961242) (lf 1153040261258608652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056379) (lf 1153049059767681072) (lf 2056379) (lf 2056379))) (node (node (lf 1269901) (lf 131948911951916) (lf 1269901) (lf 1269901)) (node (lf 17248493745) (lf 1044959917515800588) (lf 17248493745) (lf 17248493745)) (node (lf 130307766132933) (lf 7969786155846221561878) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195163) (lf 8191345279398627213400) (lf 3195163) (lf 3195163))) (node (node (lf 127005338427555) (lf 9297996778346138517550) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107521035) (lf 1022425978070679588) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 846773490995822624) (lf 1958059) (lf 1958059)) (lf 3424599)) (node (node (lf 91277957943849737030778894) (lf 1144052852273938484) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716465226405969936) (lf 1044959922079203408) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974965) (lf 8117414159328276348964) (lf 974965) (lf 974965)) (lf 102258474057733))))) (node (node (node (node (node (lf 155655) (lf 125353386082348) (lf 155655) (lf 155655)) (node (lf 96218744414351) (lf 8486340043499488362550) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948497) (lf 1130525566756962392) (lf 16174948497) (lf 16174948497)) (node (lf 974931) (lf 8191345250811324891172) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 1144016568389681159) (lf 1171471) (lf 1171471)) (node (lf 1515703) (lf 9371927886321861476428) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029609626) (lf 8191029986742780477454) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050675216444) (lf 8191210153817619808312) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1548429) (lf 963870381587218476) (lf 1548429) (lf 1548429)) (node (lf 140750106329264) (lf 1022407284896333838) (lf 140750106329264) (lf 140750106329264)) (node (lf 8707908163813707907236) (lf 1153022669743390742) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244321) (lf 1153043565162250332) (lf 3244321) (lf 3244321))) (node (node (lf 8486322021408760414342) (lf 9371864819434403758126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 140752723410980) (lf 1663171) (lf 1663171)) (node (lf 1663147) (lf 990888681219162144) (lf 1663147) (lf 1663147)) (lf 3391835))) (node (node (node (lf 565253) (lf 963865986829303854) (lf 565253) (lf 565253)) (node (lf 16174686383) (lf 8412697182392592056374) (lf 16174686383) (lf 16174686383)) (node (lf 1810649) (lf 1152999579327774732) (lf 1810649) (lf 1810649)) (node (lf 1126035161941164210) (lf 8117423167627042734118) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5435957263) (lf 1144031961552699399) (lf 5435957263) (lf 5435957263)) (node (lf 33539064504365) (lf 8855464093750886432854) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353229) (lf 6936723447322287325198) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106334) (lf 8191210156016643063868) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122056126677134) (lf 1026932871938015276) (lf 122056126677134) (lf 122056126677134)) (node (lf 13758963909) (lf 1022408384944848918) (lf 13758963909) (lf 13758963909)) (node (lf 9076870067985174806694) (lf 8191345243114743496726) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522863)) (node (node (lf 12416524455) (lf 9298239972726016966702) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 140752723509296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 140750105313312) (lf 15906676941) (lf 15906676941)) (lf 3424615))) (node (node (node (lf 598033) (lf 125353386082356) (lf 598033) (lf 598033)) (node (lf 11363716799950966136882) (lf 8412634134196832010298) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311441649815) (lf 7231862344203410636812) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 1153022671488221232) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256632912558071889926) (lf 1135033558995271782) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1432213954964701230) (lf 9372026973210245202010) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 6376103969) (lf 1153029266276384782) (lf 6376103969) (lf 6376103969)) (node (lf 3416479) (lf 1153030369009254462) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 1144039658134208556) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 1044959918455324698) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145189) (lf 1153018271965249562) (lf 16175145189) (lf 16175145189)) (lf 3391803)) (node (node (lf 11745452171) (lf 1080966172666970164) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 140754334220348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2089199) (lf 1044949469739221024) (lf 2089199) (lf 2089199)) (lf 3391859))) (node (node (node (lf 9597722763) (lf 1144014369970962486) (lf 9597722763) (lf 9597722763)) (node (lf 100617327796375) (lf 9298185936127558189114) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549287205854838808) (lf 7969849200743446724620) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140753998905528) (lf 8117504237917893689392) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1270064574753816586) (lf 981880382318559276) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 140200551833775) (lf 1022408384273760268) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876195) (lf 936831191234117654) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 8191345269503022563398) (lf 3211535) (lf 3211535))) (node (node (lf 56628540203047) (lf 7896026214343152943150) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 138003608223776) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 936838887815544864) (lf 811051) (lf 811051)) (lf 3211591)) (node (node (lf 90673421238059478307602444) (lf 1080983764853276724) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071978771065159878) (lf 1022435875957178438) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303419347121) (lf 7231916400593078714404) (lf 141303419347121) (lf 141303419347121)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 131948911886343) (lf 548875) (lf 548875)) (node (lf 8781442908838841073806) (lf 7896125297933001785398) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 1130525567025397852) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 6936768496512700645414) (lf 679987) (lf 679987))) (node (node (lf 96216999387275) (lf 1026932874287022156) (lf 96216999387275) (lf 96216999387275)) (node (lf 34638710399003) (lf 8855473095452583051340) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869901) (lf 738668406630514702) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606910140) (lf 8191291218610912624696) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 120958896783500) (lf 1135007169977434156) (lf 120958896783500) (lf 120958896783500)) (node (lf 13356277955) (lf 1022420479036063758) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7674701301061115166742) (lf 57731273252903) (lf 57731273252903)) (lf 3227941)) (node (node (lf 2751782949) (lf 9298122879135705120814) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 1022420480646676518) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 846777889042399264) (lf 8389533805) (lf 8389533805)) (lf 3539291))) (node (node (node (lf 319495) (lf 1035923578652311559) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 9371927874227233570870) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1153003977374351372) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8191246172719034187814) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 1080983766396960858) (lf 3288604689) (lf 3288604689)) (node (lf 1423171021246464044) (lf 9298194958719975735382) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8523604055) (lf 7674638246268285353998) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 7969930291925018607676) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581216882830) (lf 981902372551442476) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1026932878649893058) (lf 1022425977131155478) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129454227529) (lf 972862187813208090) (lf 62129454227529) (lf 62129454227529)) (lf 3424565)) (node (node (lf 15637749925) (lf 918834384642424884) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 1022424879901212728) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751535) (lf 999903577189629984) (lf 8523751535) (lf 8523751535)) (lf 3228009))) (node (node (node (lf 79791760605869320014184452) (lf 138546787024903) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34638441930775) (lf 9371864826031473524794) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976533143) (lf 6494001588452941152268) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 8117414165925346115632) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 1135039056553410672) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 9298240002412830916708) (lf 1564859) (lf 1564859)) (node (lf 6241853521) (lf 7969930266636251168782) (lf 6241853521) (lf 6241853521)) (node (lf 3178761) (lf 1153035866567475262) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 1135039055815114796) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 124806918242336) (lf 4899528773) (lf 4899528773)) (node (lf 15638241449) (lf 1153025968546758682) (lf 15638241449) (lf 15638241449)) (lf 3522875)) (node (node (lf 33538124898341) (lf 981896874993221684) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027415695) (lf 1044959920871243838) (lf 14027415695) (lf 14027415695)) (node (lf 62129856913457) (lf 1044953867785797664) (lf 62129856913457) (lf 62129856913457)) (lf 3187075))) (node (node (node (lf 10403045515) (lf 963872583899070522) (lf 10403045515) (lf 10403045515)) (node (lf 9076653869361651925158) (lf 9371981919621785370682) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 8191237151226128269324) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 8117540266714912718896) (lf 1024123) (lf 1024123))) (node (node (lf 1532059) (lf 1144009971319816236) (lf 1532059) (lf 1532059)) (node (lf 17248542909) (lf 1022421578413490188) (lf 17248542909) (lf 17248542909)) (node (lf 1876069) (lf 140747554947094) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 8191327260602071187536) (lf 3162391) (lf 3162391))) (node (node (lf 96218610196643) (lf 9297978763947629002798) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564335817) (lf 17181925408) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 792724797103849504) (lf 1941731) (lf 1941731)) (lf 3375437)) (node (node (lf 34637904994319) (lf 1135032458745249844) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065127054) (lf 140754334302278) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 141303419117745) (lf 1153018272636338212) (lf 141303419117745) (lf 141303419117745)) (lf 9060122629)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 9298077847537477845046) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 140754334498910) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 1153018272770555942) (lf 2023635) (lf 2023635))) (node (node (lf 11745222795) (lf 1135019265344110668) (lf 11745222795) (lf 11745222795)) (node (lf 94905178115550791936065562) (lf 9372026965513663807564) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853197) (lf 855761998686978062) (lf 14832853197) (lf 14832853197)) (node (lf 2089087) (lf 1153040264211398712) (lf 2089087) (lf 2089087))) (node (node (lf 12819062927) (lf 981886979388424236) (lf 12819062927) (lf 12819062927)) (node (lf 11953832472922519257092) (lf 1022435872199081998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 8191246163922941165590) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260711)) (node (node (lf 3288670245) (lf 9371927869829187059758) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 140752723427366) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 140749836845088) (lf 7315693613) (lf 7315693613)) (lf 3440993))) (node (node (node (lf 1368199) (lf 1144009971319816199) (lf 1368199) (lf 1368199)) (node (lf 12550856883) (lf 8855473083357955145782) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 792710503452639244) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 8191327237512327004198) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456911) (lf 1035953267681312868) (lf 11879456911) (lf 11879456911)) (node (lf 2072765) (lf 9372081014206750490710) (lf 2072765) (lf 2072765)) (node (lf 1827035) (lf 1153022669206519822) (lf 1827035) (lf 1827035)) (node (lf 17249067249) (lf 8117540273311982485564) (lf 17249067249) (lf 17249067249))) (node (node (lf 87650737709102135901454371) (lf 1144031961552699436) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821732469624815622) (lf 1044959918186889238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404901) (lf 7969732114849716273178) (lf 132506789404901) (lf 132506789404901)) (lf 3473719)) (node (node (lf 8560118009301034123428) (lf 1080963973643681844) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301325) (lf 140752723574840) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 140750642249760) (lf 8523735087) (lf 8523735087)) (lf 3457387))) (node (node (node (lf 1384593) (lf 837769590141796359) (lf 1384593) (lf 1384593)) (node (lf 93696104730989123407855638) (lf 9298122885732774887482) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 8117360102938608271372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577798329) (lf 1153025970023153712) (lf 16577798329) (lf 16577798329))) (node (node (lf 5972893719) (lf 1144052852273938437) (lf 5972893719) (lf 5972893719)) (node (lf 1564847) (lf 9372026979807314968678) (lf 1564847) (lf 1564847)) (node (lf 1585318752055656528) (lf 8191327224318187470862) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3293449) (lf 8191345265104976052286) (lf 3293449) (lf 3293449))) (node (node (lf 11275640994) (lf 963865983540690990) (lf 11275640994) (lf 11275640994)) (node (lf 5436416069) (lf 124807857881120) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 1153035864151556122) (lf 909421) (lf 909421)) (lf 3350935)) (node (node (lf 33538393350157) (lf 1135019264605519924) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966988943) (lf 1022431477776384068) (lf 14966988943) (lf 14966988943)) (node (lf 13577312605488510795824) (lf 140752253059104) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3416479))) (node (node (node (lf 7453250302387237781643) (lf 1026922978682372154) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 8043744298613848326220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 8191291194421656813580) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072827) (lf 8191345257408394657840) (lf 2072827) (lf 2072827))) (node (node (lf 12550627467) (lf 119852807651372) (lf 12550627467) (lf 12550627467)) (node (lf 12685090993) (lf 1022435872064864268) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076773038304280612) (lf 7674593214670058078230) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 8560280156475442823248) (lf 3293463) (lf 3293463))) (node (node (lf 127005338443943) (lf 8412553062806469427246) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 1022420480512458788) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 999890383049900064) (lf 1958115) (lf 1958115)) (lf 3178833)) (node (node (lf 91277957880799342247591950) (lf 1144040757645852724) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843418129) (lf 1130524466708447312) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464107209818288) (lf 1153022670682914852) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3490021381)))) (node (node (node (node (lf 1597603) (lf 837765192095219719) (lf 1597603) (lf 1597603)) (node (lf 11215841098488869093392) (lf 8486466144289054965814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564352197) (lf 6493893502061884063756) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 7010609516003201613862) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 1080981565829988359) (lf 1187857) (lf 1187857)) (node (lf 9224227824150619963546) (lf 8855419057754612645974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 999877188910317582) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902529086) (lf 8560289150480558047288) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966513807) (lf 1135009369000722476) (lf 14966513807) (lf 14966513807)) (node (lf 112713432342723) (lf 140752723230734) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394310) (lf 1153035863883120662) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506477)) (node (node (lf 7046832169) (lf 9371972905825460846638) (lf 7046832169) (lf 7046832169)) (node (lf 51132458639373) (lf 1022424879364341808) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177957) (lf 936852081955274784) (lf 16175177957) (lf 16175177957)) (lf 3391845))) (node (node (node (lf 335879) (lf 102258474123271) (lf 335879) (lf 335879)) (node (lf 31339638579237) (lf 9372026953419035902006) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 972854491231813644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023655) (lf 1153049059096592422) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 1144039658134208519) (lf 14027202705) (lf 14027202705)) (node (lf 69823216705583) (lf 8855473103149164445786) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587351) (lf 1153024868229808142) (lf 17114587351) (lf 17114587351)) (node (lf 2105585) (lf 1153042463503122492) (lf 2105585) (lf 2105585))) (node (node (lf 11476983971) (lf 1144034160575987756) (lf 11476983971) (lf 11476983971)) (node (lf 15503794375) (lf 1022420479841370138) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 8191102050933888303130) (lf 132506789404873) (lf 132506789404873)) (lf 3227961)) (node (node (lf 3959808043) (lf 963872580610506804) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132676) (lf 1022431477239513148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194287) (lf 140750776483872) (lf 16175194287) (lf 16175194287)) (lf 3441009))) (node (node (node (lf 1138699) (lf 1080963975187660854) (lf 1138699) (lf 1138699)) (node (lf 105015777091751) (lf 9298140900131284402234) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 8117396131735627300876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248755897) (lf 1153029268558086192) (lf 17248755897) (lf 17248755897))) (node (node (lf 1269787) (lf 819750793317302316) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 1022399588180606988) (lf 12819325111) (lf 12819325111)) (node (lf 1859683) (lf 1153043559927758862) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 1153040265016705092) (lf 3244301) (lf 3244301))) (node (node (lf 15302197413) (lf 1135002771930906670) (lf 15302197413) (lf 15302197413)) (node (lf 7047094345) (lf 138003205521440) (lf 7047094345) (lf 7047094345)) (node (lf 1007727) (lf 1153042461221421082) (lf 1007727) (lf 1007727)) (lf 3227973)) (node (node (lf 90673421238059478307651620) (lf 1135024762163740724) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966939791) (lf 1044959921273897028) (lf 14966939791) (lf 14966939791)) (node (lf 132507191877809) (lf 7969741127546529169444) (lf 132507191877809) (lf 132507191877809)) (lf 3539325))) (node (node (node (lf 9887797121270329483268) (lf 1080966172666970119) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11511025036863824265240) (lf 9371909871923351961676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357895706) (lf 8191345237617185357836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 7969840217733447778360) (lf 2072701) (lf 2072701))) (node (node (lf 1548443) (lf 138546787024940) (lf 1548443) (lf 1548443)) (node (lf 104466222612656) (lf 140752723214348) (lf 104466222612656) (lf 104466222612656)) (node (lf 130307766132901) (lf 8191147084731138834454) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244315) (lf 8560280160873489334360) (lf 3244315) (lf 3244315))) (node (node (lf 127005875298467) (lf 9371783754641110941742) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679563) (lf 1022431475628900388) (lf 1679563) (lf 1679563)) (node (lf 1859787) (lf 882802288551657504) (lf 1859787) (lf 1859787)) (lf 3473751)) (node (node (lf 97318524510375) (lf 7527109351664846848054) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432137) (lf 140752723771472) (lf 14027432137) (lf 14027432137)) (node (lf 958563) (lf 1153024869706203172) (lf 958563) (lf 958563)) (lf 112155286667269))))))
set_option maxRecDepth 524288 in
private def p26200 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4006115822900b93ffe33b84a50d293ff6188830f08593fee33a82bd1f713c7626d8f1d0f093c9e33b8f268efb1f343be4f0d882a3c327fcc0bf00b93fde3ac874e9feb1cdc3d4c7c30f513dc633a82bd1ee13fce04e812c9fe30d2428f47e18fc21d1434fc6710d3e18241494fef9e721f4a7f6c40f095611ea7f5c7d70f293fa61588fc89fcf18c42d9869c9fcb15fc31084889f2f1e1c7cb4fe3847610b47f0c32300413f7e2d086bd0d1d3f7620083ea9fb70dfc1df4fd986da0172789c383082a125c2444f118cfa3c441508f1304760e32348c67d0d211bee3e786fa9faf1c2436ac6d5009d3c4633e85870392072c7884fd58e0e1cfe3e5873e9f870ac47e14fd3856203bc7e447438f221d0a7e8c40f08793f3e2d185f09f9b16bc7e047b78b5e1a722b5c7b70ad53f2e32386a68d8f1b1c3ea4f898ce60de42cc8f888d9b1b343e986849f9319f40e282cd053d3f1e04e83ec9f8b0cb41df4fc18ce61e1c7e08f969f8703bc7da4fc18f0a1a7436685fd0fa61a0a7dfc7e30f093e5e339847f08fa15847cb46a38ce21a8a7dec3491e1d3eee2de85f08d5b16ec3564fb98c6a1a823c3c66f0fc21f9436686c70fa61e1c7dc46c98d921e627dcc47f08fa156430086829f6f16bc31a869c9ee719f411b8f729f6b19f411b82df05393ea62cd8fa90d393ece20b80209f6319f417186ae88bb193c067827688af117430b84569f5f16dc338863505821a7a7d6c6710c6216cc34f451789c6145a7d5c4e90b860d2432585269f533df43444fa78352068c2824fa589d213b40c24fa39e321a723d9c6cd0f6615aa7d0c7750f361c7a3c6c6c90f193e7e3eb87869f3b04e40d18156871f0e2c1c38020871b0e3c1c680209f370e141c08020955b2ab43c34f998a56144a3d3c7a70fcd3e5e303869c896b13ac27680208833106425a848a9f2b1f6c3b9c7c30ee53e4e07b80209f2317547c7c7d50fae1ef27c6cf150f753e2e1bc86711f131f9436387870fc21b343e984930d06180423d4f878b5e3e16338869e9f07050411b818a9f0302740e282e104213dfe32780cf04e13df67b387e08e4f189422f46cb8d961c9a7bdc7230f4f1f343d34f79837e07d27bbc1bb043207d23dac7b50ad53dd63528f6503e93dce16f829a9ee308d41494f6f837e08d414c469d8ce21a727b6c3f30ba53dae23d83a70f0a1f8c3b74f698f0a3d9e3f187d28e4b1f0c3924f658e4a1f0c3f44f638c860a1c3344f618502013c3a086d58f721b527aec1a31eb93d7e01b81a50402060a075c7d10e0903a6075800b01d103960548130800f001400380e49e1f19347874f578a320da47ab4f5d827205627adc13f03990f6e1ed8f5b06960f4418783be9eb70d8c1b283be9eaf00dc7ab4f59801a00040cc81509eaf061c00f834a9eab00e41b4805c8e1b1f443864f53806e01727a8c1a3006e04e40c34f4f806e069c02e4f4d806e06940c447658f9e1d927a5c6790c7a172416c86a89e930a2c02e4f47850e0b441804f4586e201727a1c46109b13d062e583f09e7f03e40104f398fc61d1279bc239050a05c41374f258ce208d431a82991e561a7a791cf3909ad3c763f18792955b1b1c3f24a8f868600824a4c09d04210a5633882bf0b6e06fc3518f2b05291a6e270862d0b2e3c9224fc67b09361a6a24ec67b093a1a6a243c49f01e219dc243469b81e2121e25b8389090d1a664a4869915aa129434d4a3789ce140a34dc9490d321a6c56a48c58c9e189a34dc2b71e6d1a6634c86cd0fa62b5c3388f2f13e51a6656b86710e8a1e143f08a8f15aa3cfc34d8699118a29ac0de82ab1e460afc15c89a11e7a037c7a0860f052d2316338867d118a0b3c077829c8d3712b42578abf155a19ec0788f1c8d332b5c56a82a51e7e19c434d86070c6618d45568a37019e1a6435182b902523d0606f80f1157e124423e46998c6a28dc3198aad019e182433885630b6e1a644d0829305ca027453580ef025d1a6e79f86710d421a7415c85b71342027434d8abf1e3f03c4095469b8ce21a742b086a10572124423d8f1f081e29ac34d8aac9e7f19c425484b7157e124425e8aad0c66103c79f4f3d813a04aa791c67105260a5430480df0d4212a425684af157e2ab433d8f1c951f0adc2528677151e2afc07886950cee15cc7914a8f8cee2b5c79e8a8f0b521a5279fc69d0ac211ea79ec4ad0fc21e14338848f06f211ec23f8607081e2ab435082b91e3e29ac25e828f1d793cee25286909e733c543c94f378cee1aec34844b38cf61064259838909093cd633d841909660e242454f3389ce0cb42854f318946043a797c62b0b360ab43424f2d8ce21a8435185fd0aae1a12795c7e50e8f1f5c3a34f2984660a4a793c4a50d193c960a784fa9e4710542444f218ce21e143c386cd0d8e1f4c3f286830aae1a7278fc67d0ce21a7446285610b6e11fc4d080df038a0a8a78ec3890832122a78dc6710b6e06ec34f8f198ad61f943dac7d70f693c5e11a82968d37183c25e85b7134202742b1855f0d360a6406f82d702551a6e25e85b7134202742b0855f05721a6c15e8a37019e04bc06f849108fd3c563f187e0918b08dc51b863504762314350869d05720b042d589a1038a027410a8211034a061a789c4890c4a0a82788c489083a0082787c4e90b8a060429346498c921aba786c4990909) (q (ReplayFast.packedGroup 6 0x1e443d8472b8f221d5238cc7910e551c4e3c887188e231e44388470b8fa21d7237ec7d10df91b063e786c08db31f3c3a946d78f9e1c4a308c7c50c2104de3858136809f1b6402746d18dae013a367c6d1009d1b16367804e802f1b1400b46c38d86005a3a7c74f0eb21fb435246a98b5a138c7cc42938cea0a4a14cc67505310a5e33a82968d0719bc341468b8cde1a2a344c66f0d111a9633886a488ff19cc23f44838ce6120a23dc67308f511f6339847c890319cc24044f789c213da27cc4e109f113ee27084fa8cf319e4354501789d2405a33bc5a320790e8633b83a08d5b19e43564fdf8cee3f7a7e5c6791f953e0e01b8f829e7719dc79d4fa789ce3e9a7c0c5cb1f01106633d84189eaf06a47ab4183806e060a0c2c0370309061e01b8186831700dc0c5434b80720d2a355c6790d551a9e33c86a68d5f19e435746498cf219220c4c03703110a8e33e82a2891719ec24544858cf61212244c67b09113c3633d8f0c828b13b40a2431389d60c4a293c4e90a4d034601a80d08a0b139c282450989ce1422292c4e90a49148e27485228a4313a4290451f89d2147a14dc67d05350a7633e829c853f19f414f42a18cfa0a82797c66f1e5d141e27385068a17139c28546958cee1a52349c6770d251a3e33b868e8d1b19dc34650578cde415a828c66f20a13c4e33d8f128a07167c2814fe58cf63f927d2c0371f493d2e35a8f4aa0cb1d0c140506383ae074c62646c18d82005a188c34b09d60c4431350618836008282fcda71d6a135475d505d8b0215fc03b84b4a0b716cc2895059806600dc107503589d2060481a50578ce619d452f50558a8e198a829c597029e077a828c6730ce22b227f8c6410b7a13a429e8ff0a09f13842718acaa09b18c43198aaea09733140f68e2aa09319042358666a08f16dc2d989a2a08b0e2c04c8076a087105431350418512017281fc0530036056a13bc035006e09da81ec5bd080217da81dc46d0cc5404e2de90128d9b19bc36650399e2a1e7280ec4e30b6a18e481c4feb8c8640723eacfeb0fa940e60b385128fc319bc3f04f7b9ef607d281bc6290b2a1a1633786848d5318f435447318e621c763e1871c8d0f19bc3434f29837e3ca281ac53d0c7e405a7b3c40f096211f23f0c6851ece1f823a2c4b10d391b363668744a06719d40df82bb052540c612287a38f461f0c398502f83be40b63d087cd0e3540ae2be85f6a0531c943a55027829e2dda812c4f31831408e0c78b94a01b40340275021809e403403f501f850e0b2c13746a98b761aa280ec28705a609ba80dc28705a60c1280cc5bd0be5405e2dc85208f0b1e143f1879309ad30362df82270be52fbe1438bd38c861992281c4e70a8e140a416c46b08a9202e3e187a28dcb00ac3e786e501111b4e2d985108c3b1f2c369804e874320b41d085530af218742fb880b045601725dcc7a10f9a1f625ccc20103091bbe3e786ee8f8f1f5c3e386108c3b0e8441684070c391fee15482ab0ff518763098bb90cce17b430e8f4896772f4c379461d981a2ea430e86130b0a15e401a8033006e00e459d8b231732083c5f7845b03da10cc413501592020aa4490500d90ee1b425dcc4070cc217b42a9805d0af200cc2c28037041e00d4309861f04e62ee45d48b3b16462e6412881ed10391b7609880eb81d61b72804c34f1ec1400e160897c908f282c4238a409bf308cc11a89b88e6b1f3439a4c1b8c5a1f263e687c90c21305e3818be38f9e1b925e9c7cb0e0d2c0631885b308b6116425483310d4a1e9c2884a8185762902405c5830af2202a43bc7d10db9216e05b805c90930af4423c2bf12dd202e019803907d50e861d0882d0c36184c2bc85f30be219940d880bf101601747a780390a4221dc463480b817e184c33281b10cf2186c2bc867d00ba3d3c00d80390a420bdc14382f1108e21dc43e88cb1092216c405814f05520af46fc487798362e642878bee874320b430d86130af20e842a385f30be2199428281b1017e017400d88478362055a1d0c82d0af22a041d081b10aa617ca416c6130af215442f8879986de198a1d0ca8107421e64580867d178e08ac4234799874215e433e85f720122f1c4168799138520b6154882c908f3d2443b82a9108d2a061d086130cca15445404b01917a4002540cbc7150220b415382a912892a0633e8bd3060d20b64f782ab11f11e66156891887432dbc309882d0cca199c80690030af22ee480a83a10bee184c33285510aa6160c2bc822b00ba3d5401983ea8743036429e85510aa617b45d4819d015e2a0460a84610cf611ac2128be3074212bc336c4ad15350e860138c1507e60a94336867d182e135c1eb83d10f3210045918bef0f3600ac1a787dd0fd604347b086891fce2c047fd83a114912a0633d84911156102424a8a80a02b19e48068613105a19942a98551201e23042bc90012027101c2fb48ab915601725e9c877200120b680a8551036a40342bc82eb05ee2f4c2fb84070cf2403c33e8f49202621dc15f882ca02b15e417b85f2a02716142bc8f4f00ba404601982148e1f1f2c387500f91820172806c6130af2151c2f9900b85ee1992802c0b900b9400e80185790c26401433285530aa2402417685f6a01322f4803c40700b9401617590038cf22b4c33e8a6717a60ae415e82bf1466267414382270609) (ReplayFast.packedGroup 6 0xd2432584548e8b18cc3a2516d87e614a42e944a189421a528b5c6bb094d45a67fb87ed1f09115e25e80cf08ad459e7c28563052516ee2dd8fcaa2cb06bc0af51638a7219a28b0c78d0fba1a228afc5af0b220fd42e9515d837a0a4a8adc4ad1fcd45661968502a2af14a47b751558272060a3e7c5af095a1f3c34e51538b4e0efc1e38a37017a153c2a6805ca2a310b48a7c6170cd1453678a869ca29718ac1548684a2933e3434e40f581ea3c4a784c50f1e111ce63d5873904b1421e2a290870a4d451e2a9805ca28b102c05c83f0a28707c40b45141814604c289fc6610cb214841e4c26301a10f060e1817d0b8a08321dec3c90ae60f021d7c3bd075e162289ec23b03920a82002c00500f944ee37780c6a273008c05686c49a2f15d42c383c48df317842ed858887df1d5437c43e987d20fba40fc031005a345a2e0c5c10d5d206e41b881f057a206a89bc4d51e0544d618b87570dc544ce05f840a876f0edc2055131818e00440b4503d870640f2897c56d0af60f12372c0650dc9443e2c7910ea25b0d5430e47278c9e033c393845ca25719342e281810a4109d61d683b90b1109b613a861904d944a60218045224f1d0c13f441f883e189a892c37f0789099605a910684bb099412e8626a2470f441e9812ca24311cc88e511f84a204d40b646e780c21b9a88dc06101151b9e044911b0dcd447606180e701921bcc37f511b90ee01f234fcf151e721a7a88cc6230c2a09ca306c6050c1a445e7c291159e560a4a245c389096e122a889d061151e1152888c1ab02b5443e7c88682a21b06b40ac510b8c8609ba85cc491095a42e2884c0d321f6030c37486f30191441e0338084a20b12b44c451039d723abc2668da0a203182414950ff8186031a87ec0a50146360a87dc065011143e605880a7192543de37980c6a1eb1b443a98534a1e7361c73784d51ccd43c631284589e2f0d8c78b50ef826a0542336c66d15550ca651b83291e2d43b62cd8688918b19f411b88c4a1d73df434450e98b8605fc29350e78b6e1a92123c72f048d43960cd86d488cf1b54233478381be0a82233c78308cd438e31986a0a1c3166434450df8c0e158423d50dd8fd61f7486dc6a30d42155c86cc5fd0d051f8e2db87e2a1af170c32583490a3d43560a7862d09ed434e165828705620c02868c2a90f85433e2db86a2a193190c86450cd815201fa865c14f048924a62cc8928a1930a1c33350c78b2a166c4a150c587e60faa861caad08fd43063418f7d0d4142762e1909ca17f159423d50bb8c56166c85d46ab8d6a18f435550678c7e149a4d0c5b713413e5e2cc90669e4318ac7908f969253166c49450bd8f4e40727fac63902ce40747fa8254a1770ab434550b98f0e1a8285bc1cb053d42d62948520a16718ac34350b181623f5e7eb8130a15f09e482450ad834e0622855c1671c3d42a6191842ca14f171c35750a5868a0082838d0710d5d428e17d820c85b30b643574f1181ea3c42850c1bd04660a5a84fc5950c521a0a292c63f0a4942761a483e6a13714e47b7506d859a41b284ccf2108f615642b086831efa1a7284bd05b012a0842846c7950f261b1c78a86830aae1a727d3cf1508f6158434e45258a72147c292856d0b8a3e9c8468182a12b105421650939efa1a12848c13d02ad423e05c8210a11b04e42824fa99f521f72845c4130859023e0e3808f04210c663b3870b063142260d48182a10f05040c15085894a10b2841cf9f08f5420618b8757009d41fe2d2868ca0fb128c1df507b9ba236fc2198cee8653169c1948a36a0f31f1c3f2507788da199a83ac66320e706d42aa50718afa0a7a837c2110426070c0c3506d838a0a6a835d06708fd41a66b9850f1b9d419e7b4868a890b0e2420a849b09093cee15b8f3a9f8b169c7e2505b844a088c02e5043891e0de43d7503d892e10542424f8b891e3e2a810c495203f16643414f6f8b4e3dba7f6c59909263e647dccf690d053ea636484d6894f16a4253868c9f33103c2498f8b86f211ea7bbc1ab02bd3dd60d985549edf0cb451b47198da21c641104f6b8b2a1a2a7b3c1bf05313ca60d581569e4b1df421d43e98af60fa278bc30f06951a9e2e386a6960319c45804b99804640823f1c6711ee91f5e3398f6a8fa319bc7d447cf8b1e3e2a1edc03907b51f3615e8f248f97138c82d47c58cf6410a3e1c6751e511b4e27186d28f8300dc5cc47b9846e407a3d8c6711ecd1ebe3398fec8f4316c47bb479f85763dba3cdc6711f711456271851489eb138427a451189c614420a9c02502a50556012815482a300940a84319804e0c6218bc027062d0c6e013831a80f7008c03d407d804601f203fc02300fd032e01680ca819300b406440cd805a0332063c02d018d022e015808a811300ac044408d805602320b5c02f02d505b6017816c82d300bc0b4431d804e0c723c8c6751e2d0cd60188334866f00c419b433380620cca19cc03106711a8633886a08a27138c28947718fae1dc23c0c7d70f3d18463f186108e2f1ee438b47298f721ca2375c7b90dd51da63dc87688ebf1f2c3d747598f961d7a38ac7cb0e291bce3e586f2826f1d6409b47398eb21ce2399c7590e651c863ac87208eeb1e6c3c0476d8f361dd22b5c7c30ad51d8e3e187c08e5f1f34397475d8f9a1e823abc7570ec51d563ab876c8ea7))) (q (ReplayFast.packedGroup 6 0x71c0e18020a4c70e247e35261862a01e41de525f8106497604880c0a4b718dc3e450b58e4a1d8c0fa85d50e23058485a46c38e221b0a173c5c905ce19221c9c3930bad496605d8084a4af071414f52558ada15ec1df52538b621752928c539249f18fc290434780720d1c010524d8a562b62925c0ef0539142e285917f02ad49263d4851685bf08dc16f82a29f8f172c7e35083838a0b8415147378e8a103c25890830fc909560df823502ce09540fa87250e6d491e29485d4a48b024c1f444f78b2a18a427b524382fe0512874c349213a43a41c74f7b82ce3dec91052418376414a835c379092641aa3c0c58d0a561e04910523f855a06ec10c8f2f20a648ee39087dea127424c7c25239a2963fbc86852218a5640728aec233054e45728e7c4e3239d45e635f9178a28f15448a35113897a444a580c4e316013f8e3128fe29e3319c478c51cd8b1e48e28e5c34f2399421e30c9086862300e418847d786f21f5a8b4c63522d11b9e05086e6a383034c8e0513f895a44fa8c5c0d922810ca62d383288c1b15743065177846a48ea272c5af22ed0cd61ad8334875b035c1d6413789ca04da8aac1af2441441e05a9106a2370db48e550ef831e43ba874c64d21d143f6050911aa1f3029c87e50c7816643e2494c58f12511f2e2c790c68f8318c43e546d38c621b4a3dcc1a50f811e7e32187b88c8b19d43cf45c183464552226c02b08990ba6174918a8b5319142e044a18b5212821d0c571074148f62e5809d042945a615e91691ee148ee0de82bd05253c662718f191f5948e68499176a46f3fdc3ef8686a46b0adc7ef52338aae156c88b52318a8e48be35f8beea45b1934293522b83620172914c32f003a0212224c44901a11106131844101a1489e2118626a44b00b406b861c82a70654279813502a5488e2e583eaa44314040ad521f81ba1872004c0270eb218740048316a43b15f42c383f081d703ac072520390ee4802373c39f0dcd1ca63948708a37b02f49014075836646f2039c07500e6162290dc0bf036617b41165219803e056290bc59906f2124c1d1521581e612d2909cf8f0bad084e5f186ef0112002c063420b842615f4105521189c616b43d9520f8a7244aa906c7ed0d45482e25a830f0c4e08ec0105209846e0b2c1438270a40f163c8a55205837e1f32901c3b501091d4e3a98532a40301849004f338b4e3cca900c0a100f947fe2d38504a3fb04d40b446e58dca1c0a8fdc36700b947e601180b123a3034c8e85135873644d48f951f789de0c6a065c0cb07de0cda8fac30b066544ee89d8130a3e702b41cd807ca3e3018c03e44bb8c8e12ec85351ef836a01728f6c49b23d7105424451e981aa068406382810e871d0c37b51e781421b9a8f2c061014202228f1c54723c3167c2f951df82623f5414051dd8e0a04c28edc6b30cf147661cc8316a3af0974068512d806244b28eac01900b9004e009800b073e44d403e51d3873e01f28e8c02d1fad473e3e387a50a2d4736018830b210101b62e1852080d701ac0368588a397140419751c983e2022a8e3c70702610cd6185850f06694716209845ea20f0ee488343cf879e0f642c44767869e0c2c19983170e161d9a8e1c3dd07c61622161c28f05850eb621980c883cf02f41d6806d010907760ee855b03cd05b6389816ca1cb009406b802d06c243928e0c199049e09f28dfc389091105560c7813502a946f605f8f44a2130194045478189ee1e043d24bcd95ea135457b4bcb979a13545e5406f80de12d25a2c0a322112d0e5a284d5168546ee01a8037223146e601a91b781da12d258ac0a3162946b63b1878aa04746b48118b84a36b00440a851b38daa1d0414151b18152018c03d51af89ce13b48884bbf977e13545e051ad833606545b851ab804e00945bd51a9815202c457a4bfd97fa13546044c05980a2e940c88b94980b067c0ca8b8a88870d9c2214bf997f22d745b284c916b12fe66028bf109962fe2602c4d5099a30128d3d1990e092fd65fa85d1174544ee89d8702a21b139c276910ca34b13cc5aa51a381a60322597c031005a2cba8d0c6150c42116c1e88458a33f024c1f64c01a33e13542698c00a33f2fd42688bf0a33b139c276919b835e056a23ec4ab081e11f23a9c7530da1110e27484eb08860d2a8ccc87700f5302e6058bff09aa2db21d8c3b1232f0dac197431d809e1d5c18e519586d602f41da840aa3272dd42798bae876f02f41db47998c2a0dc43cc40f981f212d28c8c62d09e609128c7c1a50309463603484b4a317171c2608648a27f12bc528444d805a1134644451b8ada15d4108444d806200bc6668cab089a146428d851d0cc61994223913ea30b099c58fc141047911360178cab0062333401a8b23163e4614135826704c611340188ccd164641dc1885189888e03428c2d1851941113622684530c4d461e0d38186a30b00c466680d1089e111c66f84cb19b1460e09c81569c1f07c4707495b8c5618a44ad51818476072414d50898a4e422428f517f8a1606bc51b517d860217bc17f517b8bd2177c2c44483881e120a8bccf4900ba154c33551778c6a3e120afc1ad02bd1c063758700a2eb190c13845fb8c66103c2fd4f979f32124c7cb5173a1261a722fdc491213117e62fd856d0bf1005e3ab80168c2308c431d8610a2e31f6c3b185d2a2df) (q (ReplayFast.packedGroup 6 0x432450387cf14c618a42ca90c105720b044bc85bf044e4b6c18284051e911f3e35f90c9140e151c8ac859f149230342cc8979138a0b0431590c08a07246c53685bb14de03e452984af10f621e443e87cf0f261eec3e984db213e298c3a98a6b0d7e140c2a385f9065640023a9c5af0b1e175c2e9819f015e1d4a48dca6d07e61f3c3e9909f14c6246c81e8a6a8d5729b42dd8a6f01f2294c31984af0d5629ac3db87e50fd61b1c364909f09ae298c1f9903d87ea29242d3832d06fe41f2355ca6d0b7629bc07c8a530c6612bc35584d707e61f3c3e9909f1236298a793c1a1151f03647eb491b8b3e0fcc35f85471f751f3e2dd8a6f01f2294c31984af1f7e3c5434e85610b6e1ebc4bc924314b51aae3c9908d1e2a18a434e8a630b5616dc35f91e3044e25e22ddc2db05b31304355417185b6476a07cc87d097a05c4503841305b229b42dd8a6b097629bc31a864108d6116422a8343123629243e78a5b1e6a3cfc54780f90f8a044c3e9814302823c5491e8faf12f12a3e8539020923712f40b882d914da16ec53584bb14de281c31a858f207a296c24884ad0f6e1f9436390a70d0516ee25e891b0b7629ba48dc171140e16f443e891b0fca3ebc54789789e1b190423586bf20a9246e16c8a6d25a6296c24886c7213e298c8ac8a49214e407a393c491213d0b6691a82d888bb168479342d994d611741bf8a490712296c1bb8171140e12ec537863508260b642c884ad07ea123c34e87e90fd61dcc36483a309ae0c54230908488bb12f45358171097629bc16c891b140e18d47868a5b095a1a743f487630b2611744bc82190bae0fd48b58a4888bb45ac2e582d71f8e4ca496a836522664b6c205417185a6033c25e887d02e21c9c22e812f868608e40974171819e193c25e887d238a069c0b88f7f0c4a117c1a1812f80420264076812ea38b033c32784bd238a033c43e84bd067a04b499fc09300b94cf606784bd013a0b94096533b86e241ca853c62b13893f2e16d90a68d6f104c235845885b31adc53585af0b6229bc16c89788d6f16ac99d89790b6e29bc25f86b71f954cee2d5887d151f12f404e822705ae0844105813f038e2a3c90e5339813a0faa0ffc1a5027e07fc0c15337a1ae2802898c63d0d5d1bce37987152261128615a84a0a66b0dfc999c401077d4b9685d82ad029e4b943ec4fcf880216f47e7529b8f1a4a6a998c4f71772427a997c35906ba485a956c3790ad517ee25685fa89731adc25c52638c624ab2925c2cf2495490e25b9262a41708e492150d58b2e4352818c03924150e9e1bc848f074d1ab62cb90d5029e40c225cc2db09721ab2996c2a712a54cae1a290888b771adc2dd5329813a3d02993c79509ad4c962d685d2a6470aec4b044bb85b612ea819c23520654c860df8292a63f12b4562531d97721a0a98dc30f065d4c6604980c0a62f16f41f55315813a0492989c60b1f153cf616b84bd1e794c461fa85910bad4c3e07882d7256d4c360548fd6a6171644495530986fe0f1a492c491092a2492394c72902614c1e256849121811b0e16b82fe82ab00943618154a60b00bc0168258a2ab04e48aa53038ad611e43e45301897a45ba97fc60b08f24bf633a81bd0b2615aa97dc59713d94be61b0861ca5ef12b47c552d985ae4b62976c5bd0b4610042f882fb0be94bae11a82bd24661a1497592eca5eb15cc2bd85f2a5e70c1c7af8300a40b16dc90245c9866217242eb52f181da025c09552ef810203b408745858b0a0842976d23321254bae3e985631e723dc2974c1bf25cf0a4c7f7868aa39b16bc8e652e58e5e0912323c29f0afa191a971c58f0d054b861a18312a5bf00d40198124848f091c3ec50ab858242aa96ec1bd22d14b5635e85a1044e16fc2f9809d25a94b6625e809d25b14b6e02b809120dd42fe3ec87d30f923efc85f524981e2122a3bfd2490efd4b662e590d706923d0490e83e906fe08441b8822722654b5e2df8c0d25ab082c0d4906ea5a703c479a52d1a4b61f623d8c7b1155a1d12967c58d04324354966d02d20a549f6326927ca59708cc12452c9842e09e418252c7829e4354962c7a30491445e15f85b7037e445a961c2d31efd4b063e4878908f54afe04e85cb1f8e4af62c38210a5773ce43ce52b981e24ade25b8f3ca56b089c1054b3b96760332792cf250fcd4ace2cf8a3682f705ec13752a181e24a82958c7d31e2a3ce48b352af891a12ca925c2b124954ab62d9851689130afc2444fb185523ec2955c58d0ad54aa60d2822ca54f1f2c34152a585aa12ea951c23900414a861c491eaa53f0d2432585c321113c662d98f18a53b16dc849529b8fba407a94cc09d04154a5e2548f3ca52b059c28b52938b7a10042fa529197c60232244c5b71f0910767f2841d09114a3e32690168c1b1e9c28b45678ace183291bc08703f910262048f4e9f6348dc3e146478c8e12fc7d8441d883a49942c4528d8b461004892528b89a63992944c4c1214d4a1e1a39088a50b31e48f38cd48b930fcc1f442d98c8e172425f82d8a5071dcc1d152818c9a09ba93fc6870e671ccc3ef46a98c6e1aa293ec5c30a3d49ee1af861ca4f3172c1f65277928e14ac4a652758c7e147a939c6190cd149c601b80390a4d49be0b487170de949b60a38144a4d70de41d3526982ce1e82933c1390309496e271925aa4cb) (ReplayFast.packedGroup 6 0x13b413887b922313ffe8d28b48977f2efc5a842cb891e2b220acc4e709d205648c782cb0a522fbc35d879fa49a2b4a165c28709ce13b49b8879f176a0b2c0ae8b8504820adc5e142cb850e1e7c9b8918f0c2a188c27382cb04de3d749b48b848597463c3cf82cb14ea3ffc1778c189fff463c3cf9371265a2f0a3cfd371050e463c0ac86150c46139c2b7919d26d609bc3cf82d1259e3ffc9baca7526d2254c9b9c2a716ed4b3e27382a5056e254c56992cf13554dae14391bb26d6196c9b95371a6e20adc8c789fca6e3463c4fe936f8ade3ffa9b4cad3029e254a8c7c287231d4b1e27384e926d149de24684911e7e2af27b6c7631ed9463e93b918f09ce27c431591bb096a3d8c213842908d63cfc3668aab157a2a342558feca4ef463c27389f1237605642c786150c464dbc32d937304de1e7c15c82d1258d463e8dd9277231e4dbc32d9370a6e7463c25a862103523e947ec842d0202042404d905ca6e312d42bf86210b02188c7f580ed03523e947ec8097085a042403b536f8c464dac7f55277a4ee46ec25a8f63084e10a479f8c110d9a4db62488495150d1b362bf856f0d9949de8dd84b50c5205642bf856f09d249dc2958427085211ac79f8ab1158612ac7f686cd15253cfe27684eb1e7d4da64f8852b13ed4c7698e84f4a58f267c91c8a68a4ef14a47b15193970e2e9c0ea8afea31f139c274909780b2015c2aa4f3f9e7e3f92804c4e709d249da5fac0ff020e4172468c2b501f11cc62e88ba68a5b2fd46084515829e2e1a122c2330c5a06f40a790530e6209120acc24b0b0214547b98a732012056414384e715a2234446984e915ae4da45d58b51173a2f0c0d080d9015e14b47b04159a01218540ac909705e20bd433241598b0214547b98a7309ce2b44276822302b225444fd82a7204d425e27486150c4613b4143918f04dd40262c085151ee64b1c5394bf98cce0dcc7ba451585a613a42738515050e18542bb85810c4609c4137936b0352196c17d85551f4a0dc4108811f17f1145614385149e27053c4a84515975a145402d836706de235430a85770afe188c169826f1f4a12d404b83ea975b1854334451591aa15dc2c08515175a3e94168909700b92eb630a862304de0bbc3324515854a0b4c0c684e715a2234446984e915ae092c30a862309d609c4137816102ea068c0d289a9060a16d435d8adb0b2a18a481b87db10161c943d485150a5a40241628bad23262e6c212832f03de2ecc586811109223c4c563500989ce2b445a484f308522d52162c0d91ec20a0405180af0e7607cc0fb86d9037e0b1228acbb516d22e9427a851501b202bc804536b8c2a139c27481a90cce0dcc2aa52c78a52139c56889510b2e27ec3168233054e4b1a9b4c951054e27ea860c5c321814b3e0dd92ce85bf072c07b82de88b3116422d84a906621e9a931c36f20091e9e7f387a724c54d9e8f381f69df3375c77c84cd1e0d4d966eb8f0109aa3be2462c41311894d8e26984d11de5091e123868aa6c311ac3315347856e3ffa993c491264e3e7c3638f8b0c024d1a7eec5bd007200cc1bf8fdca6bf14ac07c535d8b7a15cc1e685f0a6b70d9c1b783e69f8f3f1c9a29328a6b314f493a5357a08629743e78a608e671ccc1245355895e12b454f5353806a00e422f441981e210629a8c4c91b511f1632187c4a3af111421091d6a3f700e48fd534f86fe0c8c97047398fce1cbc11982a70c5a07ee0a7824883e707ec2b181f28a2f1ce428b534d8b6a40a29a5c2ab037a0afc9a4c5b70fc14d1e249901ea4f30dfc93c534586ca0d2a9a1c2330c564b9a9a0c6030d094bae31886a4a55705fc916526b871602641f8511589c24aaa366c081078d0eae3e98688852f1b3414b43a5875615641d24f858b32124c93547e18fc23e1430191149f0b3e142fe87e090f34ca443c923ca5ab0af427252438b1e1a128b3c63522cd47be249868aa3b71234950448b882a122a814c2bb2066059c81481f4a38b3ca417f5159a27a0a7414f86190aea15f40e5850b21120c3c0105127847607241515101829e2de284cc40f096218cc84c50dd864a142a860c3492459429e201919ea14b1334764508d9fde4c82388c5b10b1e1a0c3ed872504321e84388910ea10b04ec0e6410d877e04341e1507d8b0e0efa82ace5f09e637ba81ec1e50156077a7dcc19909ed3e9e7d384db015e02a40f14fa7816602b40f14a6fa24e1bda536cfbf1f4d0d0e1a183e684fb3f5413e4a6b931e44ac5114a639efa1a8a3c8c1bd0f21296e15f86a294a71a8c350856322010f762c383dd04291dfe31a86a4887f1dfc21f4a498a56443a1fbc21d07ee175a503c5af0d452716295932492f3170c0bf83ed07ce0264852491b8c6a4baa43ec7d50d0d21ee1a1845e90f30cc40b092628d630d9c1a546ab8c8219a2353c599091e181c2fe8fb91f1518f635d8f3a8a07123c7c490dd0d421e3430392f6890f0dc48f740f981f248d428140f994d6140c07c848714b503e6355850301f2294c821878d0fd61f3c53784c10c7a1ac435347cf895e1d4e31987b68d5729248b5850394da140c24a84911492127452d450394da16ec53780f914a618cc257887b10f21aac230846308ca246c28187cf14d61edc3f487e50fd61d8c36386c9213e1d4c26d47cf94da16ec53780f914a618cc257887d0d7e)))) (q (q (ReplayFast.packedGroup 6 0x3e436584e909ce2b3427689f7129a057488047ab8b02188c17a82fb05351b2e177911884ab09547ea900904aa06fc11a84e909da05640f4818b048a16d40b3901d171a2e443d287ab05ea1d1c3658b8b16960a640fe80af0dcb1b948c5500984aa08d480482a526421d2c3d4901d1fa9402612283070ade1a3c12a81bf051a13a4276815903d2062c2738217235e3f542da816720524da45b84fd589ce13a4566894d257627da56bcb7109ce4da45c742558c2a0914294866503d2139c27486bb0d7e4e6c56b816704aa2b3256bc4e909da05640c58245171a2e440d082f505de2e2c5a58b8f015e0364154851585063f5409842558b2a48e44fb424582b24e3c12282f32012095428a82bb15ae2e4212ac2550c46091417c858105e60a6c27384e914d203e42958fdf8d7e29ca56bd0090c46091417c858105e60a6c2bb82fd02b24e3c10684e90a2a2cdc5dd85152012059c2748577048a0bf42c08159271e0bcc106862305f20a6c16682551fbe2b5c35d938b05524b1a7efc24505e613a42bb82fd0b0205649c7820d0c460be414d85152012059c1668fdf15b20aa44fb500984aa09140ac84e709d228d451d852b168f1afc51f4b3785760b3228ac2550aee091417e858102b24e3c179820d0d7e4e5a166c0f902ce25fa12ac623048a0be42c082f3053615dc17e8159271e083428a8b9517862e945e781eb12fe25c41478253168e46e459b42458a2a30640ac938f0a2a15dc273856f09d2402412282550be62b5c51f8167221a3c4c5b84255848a40249c9827902b2160431184e9042e0bc414d82cd15ae28fc53986390b6a0aec12a42cd83624e5431193930b020bc414d82170ade1a3c28a82790aee139c2f8822b06de400480788db102e4d0c9bf4245a0120b3431193930b020bc414d82170ade1a3c13c84e7235e4dd49af8ad114e627ec154824512a14d7e2b793950a2a15dc2f88c0d04560dbc41c8f48859b40242b793930d1e05649c785150aee139c27685f3273626a414582cd02b627ec53982a91e262dda804d39302b24e3c2e69009272e0b342b7868f27324e2a804d2c709ce15bc9c9868f2716160431184e920120bc414d939d05524d7c534539da7262f129ccd015178940268049399055a2e729c9c515183205649c7939305d60bdc28a9379272e4e165cb938517a14e6e9c58adaa7330864804539789ce13a44d289a90a56267a9cac5150c2a198a9c9c5770b020bdc175820c859b15dc2c0862320da0b3417b820ca7234e445ab4c0986aa0d4c60443b189ce13ac1d853919696143c5b44bed97da30629c7c4e909da461a5f6cb970a1e2fb2841d21521054e3643388cb02ce20e29c5c4e709d21e7a9c4cc1917c213cc5c353879ffe2da2789cad11e2627ea88cc5810c464462991d32313954e0e52089bb055228329bac4e726ea27f299dc22b228d416608d82a08a2b145432e866109d2056427681b5030e15dc2c084e726760bc482c820f181602e41b8914720e54cee274815909da06d40c385770b02139c1069383044e4cea9c2c1eb174d145632e919d0a2a467432e84e902b213b40da818709ce4e145cb8b8702ce4e069c0899ea70b05642738a350cba46744dd8b87029e244228ac4e709d22b344fb851512994e0e32e866118154e064b08395829e23ba0acc159246a0e5295dd0d5257645729bfc855048a22229becb4d03a62d421cac28707294dee3639036a6f315dc2b782f705f217ca9b4d01526d227f280ad01526870ab415589caa4ef20e490a522f95c62d340ea8b48a377205c90a50d1835206127b9cb49169e09045a844dfa6f22e921cad1a5245e3dcc1ca84df2686056486882a52376139c158937b05720bbc93b851514d149de315859b046606f48ae92e70e96202c86a9276a6f74dcc0ac534389be05647b990d1072a48bc2738ad321aa1e7479c82b114ea457415c937289bf137c4fe50d18c2a188c17690d104dd137e1ca84df1ee52bae5cd8b7503aa2baa999c199033a2dca868c4e909da4cca26fd34302b2137c9bd896089bf188c30a826f0562272c0de84e913ee166c15291bb02b207a42da8fa509be08a44ec840121a14d0e15889cb037a13a44fb859b054a46ec0ac85770ade0bb417782d10bee25842da84df0802276226fc4e713e218a433784df092a1a2c3ed856b06f227ac24d8f3e872b24047b982b112a6056430a862309d213b41ca82b904de1afc18293338452089c0c250d18aee15bc35f85f6872b18ac3378f73054a48bc0ac857f09be139c2b784e9128e2534490859526fa23bc2da90d1037e1d2c9a1880b0ad6123427a8315072a4ccc496537d85a24dee11393738d7e0c127b9d1bb245e056430a86210b02188c2738f7326f608a4113822b1f4a09bc15c9373128e254c48088ef124216540df82a926862f0c800848d1fb20dcc21653738c4618540ac937b044e08a47d2826f05ea0ae42c08f73234a4dcc4fe89cb05562f129bdc2d305fd4dce273937b14ea4da49b9537b89ce3cbc15687d316ee3ce40a7915d14d14de65da8b85178609040e98900a6ef185433485eb0ccd08860ce80af044148be0ac8529245d4dc60ba81b6a6d70ed41974be597d2134c5f252cf89d213ac223834aa4ef139c93b524d8b32125434451a589ce13b40ae518f855a409a88cd215054109c630a862309d2) (q (ReplayFast.packedGroup 6 0x3b45a080c3223a0324378887709ee2bc4054848f00f913de13e87ab088a2cb421784b501da2d040338b4516210b7e310842c859b04045a084f716a909f63d5857f0c42160427384e909da09ec01a811501a2048408f84b516aa2d0412582df17922c4403b8109020e2ef414780f9085a05742218b7b17aa0b341318baf01b2462c0cc824104f90b3630a8623172609bc287866117bd09ee5968277059a2d0213bc7ab0c2a188c36580ed023612d45888bc9006e09dc3d28b9304f6094c40e42cd8f562d5427b8bdb059a2cdc2698bd6966f2c3c27b8bdb09d21eac1e88bd50496034c01684d117b22f8432d865f17be2ebc1aa81a104a22e4c7eb8f5123552c3e06980c322752c2e3778fd4859b02c405182cd17ad13de069810b02122ef457880a909ee1b748d84a258bde44ca38bc0d504a20b1414087170e81218e08f845a8f571eac5ed8bdd098e2d523d5c42717ba2f642658b548d9700cc037451389d213ac9a244f783b2075c5bd91af173d137e0d282031f490e5603180ab00f50b361eb8b10858b064c128816884f713a427681e903e2062c5c942558c5a18ac4a2421f8e52087a122c0a3015e2c2a106c287271d056627384ed02b20954162815d059a07a410682c70db21c0c12284df072a40a480889cb14d2248427b827b029e2dcc5a480af0261137e16681e90d960a945c54245841a0b341628255057209142bb85810c460584129824d042a13dc59481110545083616686cb058a095415c824502b215dc2c0828d15ae1eac0b0824d041a2eac17d8513203a137a3d5c6cb051a2b5c12a82b9059a05642bb8581072a40a44a44395859a095415c824502b215dc2c0820d171e0bec289901d17290b3627684e702ba0b1412a815909d2062c3d58b71059a0a3415d839526451eae27684e702ba0b1412a8245049a2dd49c084e902b24e341628255057216043118b37242a0a8a166c2cd09d213b40ac818b09ce0574162825516e20ac499187ab029e2482166c4e909da05640c586cb058a095415c85810c460a6c56b82cd171d1eae53482bb133d144e2bb85811776428c28947a58aee1604019803704291b2e2b793468a2715dc2c08bbb041a089c5fc44f79242139c534824509da057436589ca89bf2ed41268b94858b05641628911235e137c17d87ab0a26283415389ba89bf05642738a3509ee24442cb84df058a085c2b7868f054a0acc84189bb141a43540de902e89ef05644dd81590f4a25c41628a4110c624440dd8b0f054a085c2738a35048a18540a790530e361d7480784f690c7056452082c505f61eac5068911235e0aac28947a582b20b141138911235e1e9417d87ab2706144a3d2c2c5048a2fe2289c15909ce3d8451a44df82b213a451d84e7146a091430a85290a5628fc35c8664858b137c0ac8b4702b2218c52082c509d228ec2738a35048a185429587a50a2618dc512886788d619a23d2c2c5174a095415c81590aee16041068b9503d625c2289c15909d228ec2d684e7146a14ac0b08f510a26409c3d282a526f5218e35d84de858b137c0ac82c50d762902162d10102b2139c51a86290b2a15dc12a82b90b022eec10689710a52137c15290370fb6202c392876309ee13d435f815909d228ec2da8bbb0a52218c4328255048a28fc2ea85d3032e07ac1ab8b8d058a2d2a26fc15904aa0ae427484ed09be062c9c2897089bf091412a82b902b218542bb8581041a2eec332425582b213a412a8a3b10ce139c51a8bb717a2290435f8a3f0a562f2c5e782ef09be051c998848d09223cfc5174bcb82b213a412a8a3b176e1afc51f85ad09ce28d42958bd11482196c7b6910096a72f2c5a95101a33a409a7b6c595054a0bbc81b8b5317963db43ed502782b2139c8808a349ec3409c4dd4bd18d762ede0ac84e704aa28d4122861517a219942949119176e0acc48889bb257628325dbc25517a205645208bb702b21854122866510ce15bc8099146976f0564273825517a244641528615048a1994333837309d2218c4328a3f0aaa06348b88ba7176e2db45ff80af01b20fe47b0517182b213a451d85ad09ce28d42ca852907e645c481b5119848a0c1a880c911231e26ea841c15909ce28d4488814f13752f4612a8b0f05da2f42836c66526762fe2587c1590ade1a3c5208bc512220ab44dd4255961e095417682fb17a12fe630a84e709d22fe4332502989d213b40d28186a02340a401b85770b020b8480890298c46420a12ac2550aee160416b8948a03b091430a900f8a5219925bcc1bd25cd09568d2825511de139c4cf8b0f0aee15bc158897f12c20e5495d8b790a524e5c17785f2872b0e544cf4bbb89d213b45c8c1a9030d2c3e12a8b91161e2eea804c0a316573f7c0454b0f961e0b5c4b04b0f82b213a42768b0f171e0b5c0c54b0f848a2eac13d82511656044c08e8b3f16a22c3c05191091fbf2f8c7eac70302612e4612a936f171716043118ad720da49dc1504ad7a02a29d499689fc89bf09145e782f509bd1b2e0a78b7484ab13a4276815903d2062c3658b9704aa0ac4274815903d24e3488c42558d96095427484ed02b207a40c582cd172d1b2e12a84e909da05640f4818b09ce1aec365816717220bd41778b8b14d229d456b8629028e1e047ef4b8b971e2e2c2c08623054203f457381d723751b2e12a84e91196) (ReplayFast.packedGroup 6 0x80c67f81590ba206161e98d1c82b3217446982bd1f0221fa04ac02b190e056404a81850056321c40f8b351666470a0c2c02b190e056405b8cff0172347405a8c2d00ae00bc67c881f0afa04fc0c285191a5617d40aa880f02db3e740ea8cf282b3207c0158c87166a00bc67c81591666470c09f827102da00a402e415582aa174467f4271903e00bc67c82710a3234ac59a802b190e05641a4851d1666470c0dc83e307a634740d2817919fe17d42e88831113e217431d82a31f96234a151c02b005e0b042db81fd1eca1a92138c81f005e33e40ac8b350056321c59991c3027e0f8c1e98d1d006206140c581a503520ba467f85f51a56174446187a711a505b602d833f030905660158c87005e33e440f8b351666081c8e141558b9a00ac643802f19f2032e05b81a5040608b2021c4210c4d00460378b25002201bc0218b59014e032a021c06f002213b4273815922222d2407e8b3d0186188c2c0810705422d442b781090d2a2d8401d805f062a13a457b938708122c14032804316ae0c2c1388b6d02da2d2c9c8813501f20aa40aa427189ce13a42768acb024a1ee49c8404380de010c28983d1085e44845b2416da0520bf41384159802201bc5a680a501971024582401180de05640558b4d05be0a8c8d0851300de017c18a84e709d22bdc18d8011049640a45928b5d16d24e445ab8433154a44347ff401182b20284037801109be2c12008c2df15ee0a8c8d0851300de010c023804500be0fbc5ae8b4b27222d5c1858433066e032c3b5801102d90fbe0378b2486370b7c57b82a317590b7e16f81588547056415182df815a01bc5ac42a382b202ac050806f160a2d341eb83d300de2bdc26f939116d22d5c0198b2500be0c5430a862109ce13a45b2845f086e2a947ff81ab24c5091602f831505bd0566571806f808e017c05480a3048a0c6c8d48add15ee137c57e8ae707a62bcc185850f00de2b7c3658ae10186056419b83ef234505661e98af3086e0f5c57d406f81520c6c0518add006601bc18d80a9048a028c56e84df15ce46a457b8afd07a62bcc28785810c4613a4570815915da0a8407c828f023a2bba0acc07f063602a412280a315ba137c57391a915ee2bf41e98af30a1e017c8d78ae509e60bb430a85770b02188c27384e915de0a8c07c811f012e1abc0ac899886370c6c2048af08637017c051840915f22c4c185824515ee2c6c27684e722222c1c2798047013e2c0c01a8b0d06de017418d81a50eb62c243b283349623069402e4b0d8146102458b84d102122c62581c0a31626017c1228af7163613cc30a862109ce13a42768b03161a01541b78b1708b610cc552850f16121ee48db8124961b028c1228af71636028c581805f09e60914022809f09ce13a45888b09066a143c3b588b70e2648ac88f8b0c962300dc814922b04e12be6204836507a2042401c805f062a188457c92cf08592be68c6812695ef0dc458846dda4de031a122c24517561026019806709690cbe0cf81a103360cbc5cd40c98dba480202fc0c90852017a1d8c3510da90cbe8868b7280bf0324215805e859b067c0cb819d170a44345da425f836a3f620c3c5770b0213a427681a7030a061c7a7825f017e423a03fc0350969017e1d880c900be0b34600405f80be13ac06484e706da0cbc1d8857f0ade0f14588807f174213445d1407f95f2032402f836d09ce13ac197919d0ade15fc1e2840915ee0ec45888bab072213a48d08b311e2e2c545c081d501d601fa204cb1109ce13a40c69333032e06442aa8b7508122dc258acb1503aa13445c14b15965e2e641a984d117d12bde57b83b080bf03245c582cd00be2be627584ed006a00848dc809920b9017e5c584e709da017c0ae83b109d203248d08f17173e2cc459782cd15ee03241668b2d0762028c27384eb06d60cbc1c8806124021b7c36d861d17c62c540f4808a80bf2e2c1d880c9059a13a48d08f17173e2bdc5c983b10152008c27480c906d6468478b8b2f09ce13ac1978391059a13b401980b90042017402f818d15f12eae05780a915d12be659886cf10ee01f457bcaf709a22be25cfcc0917ce0d845f54b3181b6034c5984b93962e134458c4b8b98020ec25bdc0d917612cb6012802315c92c560c68fa520452bc60588b148777124447b43b1877603245828af108520ec2578c42916ba2d642158b7a87630ec45b08b5d09860f5c5b243bb8192139c2758af116ae0d8c197839107760b348f38ae28777139c2758363065e021c2bb857f16b20fb42218b5d165a0eec5bdc4cf16c12cb62bf856f08560f12578c0c915e22cb25aac7130dd92d1e239843722392d062bb857f07d52c4627384e916212cde1a9921e965b139c2758b5906d60b341978ae30722479a588c5ed1ee92bc619880870aee15fc86247f385561a2a3d5c5cd0aa91cc660c873117fd1e9612791e8859b139c275836b26d5056615f815884fb18a42ca931c84f715fc2bb83ec84ef480c38240c98f5609f4064827704f60b340808109023e4172166c0c905bd09de30a8621006a00e422d40c984fa10bc3d584e9088611145ea8b2f165a0b34019803716222e4c5aa80d301461e945ef83550a1e06543f986c504ee1bbc5a080c301911e9632d8be0859b0b345aa44f7924a24aa166c4b500be09f43d58445165a0b345ed842f01a6))) (q (q (ReplayFast.packedGroup 6 0x170c938927d255648b40d483e70a7e0e3c99f83f087cf49f42e1922d0352193493885c706fe2cd47a283e68b8f49f42e192ab0c9a49c41c783e706e245121f6c37108150f7632685c324e243041a490d702fe06a41ee9061071642741f8837120090f7686b90c1035205fc1a4864d0b8649c48748455071e498c1f84185895a12ac25485c70c9a170c9388185132243041a480cf02fe49ac830845e830b19342e1927122563c3c0c08fbd068a0b940c2809d07ba01d41f645c7934a4cf4558459d8b8e19220b4cb2d16aa05a22a6cf1707d513e610c9252875319cc956438187020c4a1d2c251161d0ade15282b1056e0e943fb8bbb0ff90e9601180250b360e945cf883c874b166c3238023004a009c85d87db0fb21dcc38e872f03ca2e8c2b487f110ea15341d48868856f0ac415b82a50046009401387f51106213440881bd09f2079438d871f0eba1db427d88bb0a9a1ffc44a880d074a151c2cf83f31f7513e6152855b0b261674466889509f24bb25ddc62b24fe2e8a27cc023004a009c29485471176165c27c902d03c92ee62c790eb0f9d2036011802517711ffe01180250d7e1ffc4068bb99106233440881bd0b222e4c7d081e4901b008c01280270b321a243ed87730e3a0ea42b481e5172620323ffc023004a22543ff886912522e7e0de8b9f0d112e8e3158ba2976f151c2f84b938046009c5c9454f86f21cda2a6c023004e3dbc19684a30a9e1534636808300b92e6e01280270b2a2e6a5cfd23b03c9191e2ca8b9f0c8d2ec605d822c975f3d248244bab8cc20c1a5d1c02505524b2a5d0d2c50d3513ee01280270c5a13ea5cfcbb9004a009c5cdc62909f52e4e1fa83a497170b048e64395815606448068394970b035458a4b7998ca07546ff46478c523daa171c0ef05c6191a5bac4e10c5a08c43e34a6394c6490a5b2c36f1ff10ec601883b08dd7094c3754831846620c259bc031166d1c5e0c987168a0712b42814b578c564b920bec4bd02f905660de81588fe7166c3f94b3586fe429a1eec5cb07b90ece1a791f481370e2c04d42dd85ba0eca599c18f23f92cb605191088837106c970422388364d3a01fc02d007d05d6168822302ea082a58dc673217d2c662d68f7a8d5b18b43564b178c563ec258ac02723950ec605883b096270e6c5704b0d8d8e1d1c119914b0ab60a4a584c03300722c0c9a34b07807200d4320846b160b104c22d4b038ada15cc1f54afb873636ca57cc037006600d4168826d05fa082a579c4cf1b891bae0f581910de50cce37587690112003c1994af1834e050411e8fe903052bbe1ab8027016203643674ae786164762144c289221520b632186688a4f104c320882c82fb172c32583490a4e4ca40be838e944b0dbc5124ae1815247c23a1c19304a20a043a180cc95bf07bc0f68e2695bb32cc65481eb19852b2e3209360954b164c0dd821903bd26661538233029e18b439948d381ae035474948c38c3218949a992e10041026e0e3809b00ed22e602e922b0366199244fc0bf00ea48ac332489381fe0492446c03500b921fe053808c90bb324c0f88d6e906318ac15492e8903f0864920480f8c564b8a404c6192495201615d92389003394c62d81d91bdd1f860df934c8f7318b486547a78466445a3b5c2a90d5f0afc35747658c6612bc8b945b98b724d62357c1bf2691178e15587e08b5308c418d451d8f6e13fe7be92e282ab089c35f82d102a913f6067826c89bf16bc2ea44218a721422204c62920410fbe06f931487c70de42498736876707140c0923c875f464434d43378c0e1eda18dc4e118350b9e78e904285bf163c34442a38b3241aa10fc09d243a48f2101c59b16f1061604e85cb05ca0844105858703023f1a0acd0d5054e4b320aac2870609025601b80330b0e15ec10a403f805e00ac40f8cf9190e025401f8159185a06142d185a71eba05b46798d2b040633fc0ea880f100a05542798d1d07663452101c0b72551061604a881f030a167c15182031a3a00bc67c8095030a167c7ae8cf302b230b41cd8801111a07542798cff0bc634aa101c02f19f202540c2859f1eba33cc0ac8c2d103e0d942f485e1263633fc6958d1503aa13cc40241858056321c40f8185040634ac0aa821e8407080c0ac8c2d007e02540158c87005e33e40d484fd09fe3454679839b1002075467f80b70459087e0ac8c2d11260e6c1ce8d151a4e109469184d519d9080e0ac8c2d005e33e440f8f5d02da33cc69581551172224c279821f263634520b6c1a906d214642aa4159903e00ac64383d31a3a02542ba856d166a2ccc13283af1a4e134c676403f82b200fc616415982b200ac643802f19f2080c0b68cfe807f041c01f421f86ca0d8c68e839b1a2900fe685803f19d905660178cf902b206041738031102a1e9c404403f805e33e40158c87040633fc01f80950056321c0178cf903a6075c6798c2d1eba169c132403f8056321c0178cf9040633fc0f4803b007a00fc10f4159805e33e40ac8f5119e600ac643820319fe0b7c0ea81d3185a041c68542df82b200ac643802f19f2082404a856d10120b7c898881485bf00bc01887a682b300bc67c802b190e080c67f8095103e146469581590b46167c7ae826519e630b40ea880509e60a8e68a827186c64c6a0acc81f005e33e428c8d2b0056321c10485a91a22) (ReplayFast.packedGroup 6 0x1b12371c7550dc51a062e593388943172c41e434b89421a02188c3110dd60d2a47ccc991ae207b46c148e9818647a2434c233046a26ea408c811122e239c434890891c3238425684af125d238649f84ab126d237e31a86310c66287a468c9af046a26f2466c2bb057e2862340c681124122ee10c87e0912b29642558a6091070dfc2e183ea90eb00d401b826c90d306fc8b4484d806e06a402e483d813a41ba408c5af0b6e23aa406cf23140d04f609e815c867b19041a4833d20e9201e25684af13b51ffe4f584ab13c10ebe15383ae8ffb44dc77d47b9938e0af44db47a38f721e8c34d47f783b21fd6279825480b3016402d822c8d6f190435b47f183aa31823eac09d0a351f2e26684cb1de51ece1fa8a728d0323841608902894312843404771804e00940118c46875f08cc95d915d0a521d2c3a4866b10161cbc13c83ae8dd7007c11e46bb869e4742348c4f306b643d2347ca0d0462272a340c911057623ba250c2bf057a237a24ccf49060911fe1bc848f08fd0ace2ac86010d0211ea12ac2b312320b3c12a42b38c7a0aca1f3c17d0f1a4bda159c94504aa16ec4a382d30566242a12bc62b0552246a12ac63d128a095424a8491124e127449c4255893224641f3863d0b76251c12b8807254224e425682550fca022c7f382bf128206044744255928a1b1c47c825505521a1a24ccfc304ad0f9e246863d04ae0f9c47c85bb128e250c4a287cb04aa13fc4988fc312321dac99e88e887cf123431e89450b76251c12b83e7056223e40aa891911d2122e15f8b1687cf1afc1f3825784ae122c35d89448917122c24f89388917095c2dd8947121618d424884ad0d7e250c3db87e50d8e1dc4953425784ae3cec4a24257921616ec4a3825712320ace3d987711235095e159894504ae128424a86eb1271095e12b893901f703ec2454257856625142dd8947121618d424c80df11f208c412a909912622b2c347808b260e1f9c3e587350a7a095c4a0468f8b76251c16087d4893316ec4a384ad0c6a3c8447c42b38b76251c4858635246a0acc8b5868f12861a444938575091a126414f893901be12b41bc90c30f6d1f567f488e88f670aa447c44a18922123c4a284a1124d1dc631588f88e9b172c4a4471f89b61f5434446f38c4e10b418a805e8dd703d449346dd8a564352349c5b5252917662c883f50bb119b67e491588c9316c43d9464788ca118c7eb45c78b220fd499245ab8b32458482145a5857620c200bc017062d168647b82ab138113fe27f87ce8b3b08cc18d455d895e12b4550446981b63f5a10ac0d3026106060c0821488bf16cc2d789a087e34c8c15e82c112a90e4e37591c6871716443b183930ad50b961548b0c85bb15842ae92c085ab030c073408b895a05f435086a30f1a437a006c1a11f71002e0c886f30dd2022c005800d0db908562e1922d068a0274172926504290ad615f90e684af18d4320846b2092104c56582790a52095c0628b0082fb12b43f586a1095a1fac0be86a2850b18fc29c866482fb0e2c25687eb030a281c34b82b5050a1a6431f85ab24e218cc31a817d1f7a2acc256838b0fd606145038697056a0a1434c85b70ac618cc31a86090e9a0b7416a829307e20a94153845e871712b43f58185140e1a5c15a82850d3216dc3198635131a25b425e83dc856b1fac3ee84ad0922436a142c7eb095a1a8c15a82850fd612b4350879b0c6611a215ac2b5050a12b43f581850f3628e215ac2b50716092c14287eb095a167429e90e314d516761c58285095a1fac82686a087170a1425687eb030a3fc415a933d13450ad625687eb219d0a1635e85a1050a12b43f581850e9a1a4c1528a5311a212b43f5874d050a1a8c35086330b421a4c1528a530f36281c15a838a890318fc2a1903a850b129424684ad0fd6281c3ee84810b3a169435086a30bfa155c2db8683050a11a45598fbd1479169625687eb21c5167625687eb0f3514ee31f85b90a7a0cc433184610875120625687eb0f3612b43f590e3095a1fac351848d0fd61f742568557090243643504481895a1fac0c28aaf095a1fac0c29047267a28e2234c5b70a7a3fc453543e7850e0f9a22fc6bb1e8e23aa1f8cfbd13b90f9e169830087170f9c1c542d585aa25ea1f3c53d206a4cda1c5c5b712e63fc44bd42d594123ef452a417d82fa2882142c98f1fe2269a0c2c5b325d504be254812f05aa1672097c4ad095612a40c28ab11196033c169838b025e0a1402e833d08d2115a097c2d3019e193c46592c30c4a04bc22f438b812604b2137c1a324cd06160c284ad095612a41ee838b156a09bc53f8937095219342e1927107ba0f9c16985b1067e06ec10c859107ea0de424784ab095a12a4339846f0bae1ef47cf87710d8e1ed41d184e10c1617fc18a866d0902407c06f8ab70b4a04ac8bf933e84df061425484ad07ba12ac1c58ab507ce0cfc2e18b350c9a49c4169805d050a05e4290826f0a5214ec4f082371556296449b821902b10e2e1f3833f0c9a170c93883f107162cd402e438b87e20f9c19f864d0b8649c41c5805d0a7f101c8cf453780d602121f8c1790a824a3a1e5c0ed20890e2e32685c324e20e2c80b817f071d0e2e32685c324e20f9c1a2838b25460f2c2c3857307ba29fc247833f0a52146429b8aab200217dc35e8ab7071e49b499843e78c9a)) (q (ReplayFast.packedGroup 6 0x1d0c6b74b4581a6030c5ec4ae190ee2b82573c0c32345298e10c8920917729d44a988bb15b121a66eb8d291abe2d1466e468f8b5e298a29fc8690d1d14062de853e89f3164c27c4443869e2b9a103c18f223d01c6038820684f7110c13d441b835e14021c3c38708353d7e2d890b4913f0dbc44f42478c56091a325c64b250d3d1e33e90309df712f48744e159aea385409a8d6a9df303e42958a669b6f36fc3b38db69ccf02bc0588e6699673be477d84c71e8d1e9606187a493472f5462b8cb31346361a7aec1130609321e72b8d01049e391a5aacb55190d3d6e25e83e89ea3068468742d580ca0b527a2c19d1a1d3a3e7478f449e8f376c2628dc89df7376c2698efa9e8b32848f38c449e8332748f38c409e7f15745644d2b8b9634aa20ed2bd083914ce1af85329dc3028c0578cb298df31bc77a8c7f07363b8276ec1d50695081e1038f5a9bb33e1c7c684de98ef09940874c6f9bb231bc1cc8c769bb30e741cf8edc9b8b37646c485d11b893c8695192809e3b3c7405880af1cd13c766c480b31b89341606c80d31a092cae5ea8cdb1cee31fc74c8dd301b22caa61ac1d303ae30d277fc0d3195139161bf8e449def0ab41538a4c9de7220c2a64cc383563e748488fea871b0e348f54afb95f63102634ccc323ce31a24e9c9d10a56274a649c03900da0d146494ef18b5e237c74fd1490bad3a6e2c6859304a915361bf912f0a9a0ef2747cc45073e36da5fccc371ac635fc6be87f71b152f565ea8bf89d130954295894a9d0704ec2c44e6b814602a46134e5d892a123c4ca4e599b2e33bc1288d78830704fc0c14e45a4aa0faa721c37f244538967128e7c8777390c15483ba9c87124448b4bd5815e2f52713c0d301b2341a712ce170a1e398a600c083021d002660080089c37094c1288e88849b344c67d824d1a0d386644b848f116133de247893c91d333dc4744e159b0e33ac64e8d751b2a07b438b4e13833a3f5a706d0551cf9342e1b7840a917302dc45c4adf8a8a017256ecadf15ba342c72a45ab892216aa704c37f1f890e1606a800a80d301a40424077870a01da1dfc56f0afe0efa6ffc56f0afe0f1a6f1cf9b1fc234724a3d181128d342e0f88e12801709440054c879a16321c6f1819b1c8937d606c8b14968306cc42d4adf95be2b72221c443168132460f581ef192137ce27084e3159937b643a937100b936ce4eb8491139d34d624789e89a5708442c383ea9a3b00847d9831284cf099c0a0818a9a2b163c2c9930a8d5303e452b86a914cd344631592429a1f03648ef4d0381a62c52056c0ad1a05342e64384f2800b0e7c00240ad815e02b2681c0ad016602ac61e4b73a70e48bc12a4ae980be2ba45ce8ba50fee2dca641cc83033206847044cf799ee3a0c68782511c4933de6858d03049a33da685c24f04a6386267fc24f161d33e62ba907c99e7034c06c8d0292af09044ab4ca980ca2f3a649c141004130060578c00801300246004bd99616468a59dc0d3167604c2004c0b317b100160048005001d321e0cf8197033a2d546fa4c1781ca305c8f24b2b80c20394595870504324662007c0270c3a1b7c1cf91d3001e420260ecc871839001636f800489e72d54279413d827a0574276862696ab06348c18b54990f0d5c1af8e5c89e706640d08dec863b0094279835b0639320e6f9819b1d3530c60168c30962300dc5884c6d886210cc73d8c4787c2398a4a1c9431a85268e0308bce8ffb133426a8e708f971f2c3fe445b9346116a618c02b19052f2e0d08bca985b02549114c0d81623032610c3572269216e019885a9627351c62d8b131cbd307e8ea8084983b39ac1ad8e58858b04d4162427f84a209fa056c0ad015202c462940ad986e02b46c14c1b871e3d025fccbf91926028461b4c0f981e306c05680a71839306e61e80a11931303e05480b101463082606c0a319a5302676c84d31d9d300687c90c7195d2fee5fd928b1cdd2fee26a84d11ccd2fe605480a3183d2fce7ca921697c3134c7364583a612102a1e2c5710b060f125efc5c524e12f762e391ad20852f6e1fa921697b3029464c436380720d8c02e4bd797ae134c26a8efe97af3bdc2688ef08727034c1c947f583aa1fd25eac0a5015630725e8d2910e052f3e7ef8088928302e44a04bcb86c246ca5e4c0bd08152ef62d1933496bf3034113851a96b72d6c5af84cb099a2ef42138bf296bf2d6c5fd84d509a6301c2138c0e96b72d6c5b38b5f098a109c5b147ff900e1ffa5dec4cd098e2fda5ddc28f01f1112615e82bf12d109a6134844896bf2d9c2648b5e973f02b45bcc6c517c647925aacb5516f2067c0c88e1a96f32d5470681951c892d560c981a1033a385209cc1391ebd2c3613080d0960335d40c98d94943f068493d49a3822a11524d0c1a50305255e0cc824f23821cec39e86ef0e1a46d40634949937e278415f8956928f42dc01049459c863a3c2e88e9e8cdb0a7414f866d0c3215f4938415984660a9c0ac92c90d59002e0f6800a8e8703543a149439a6a076461848019002418c5bc4649837e19224a0c36b081524e615581bd0b364d0414945e3837a178a498cf391e2a08d415e9166924f166c9a54919a17a3eba485c67307ea0de42eb87bd1f3e4c4c3da483d8066498a3aac36b226504ee09d81568a03140490c911a8dd700b410980890002) (ReplayFast.packedGroup 6 0x85c1f98ad700ea2c444168f6f0a4631547e282a7055a29c2471c21707e601d402e905b16223dbc0d8826d0a460d2c6cc8ad7077631544a7451f86fe16f45de822906c60faa110d07b1b6d087e80682fe811b03bc0468af32046238c4c18eb71a0a4a84110811702220f4c768851f03ae287c2f780cb043e3a8a50fce771cde132c6c3451f91c2374c77e8d271dce02a42198937122a0af459d4221811a2bcc81188e313063adc68292a10442044c50f81d715ba0bf428f4add8aba39da50fc8e11ba63bf466d80a901b601844d1d1a7026108864c18d05025a0bcc17a88d30442075c4d1498398fe31e42658c408443315c4708dd31d3239dc595822091c7023475b92a1124a03bc06047559886134463d40c19f061d52046d2a101de046c08a8119011a3bbc7588ec901fa303c06082fd1176234c6258d951b8631047a08dcb193a30c41ae8afb004647943748b9f143e06645808bd722aa35aa45dc9251d5e1d563aa82a71a6a275a3aac983091e2932060cec91d620bfc06087551baa0a2c1438f49069634ac2e5833f20dd1d565fd89251b8e075c61e46538386172c108408d8232045408d80ef0952037c81183d107aa023432980bf07a2046408a811b0a3e0bf40d8805d0dcf0d34199465381be12a4077811b022a046481183d107aa023405f851f05fa06c402e836b0dce1344747451fa2fa1d52046c30305fe22ec329828b0cba0a1c28f906f03122b74471808d1882361c0eb8da2811b023406d80d31a4102365ea89a302621c0c5f1901d011a075c61248e391ce238c47688ef0d4e239c1a590b911d922ee18182ff07e617ac7dd8653051619741438d150a3e41bc394892504323bc456b936d11762902492c92519ee13da625c8d3181e04c43818be31896135468d8cd11ed63a32625cc7323ca33524abcc5f1896318c4ab8c2a81d703ac8664c5d98ba319c1278c28987f30fc8f38c9a9b7741a46dd43339bae3c0466e8d291dd2036c051813108660ccc38446138c2619a2814c0ef0abb157481487ff05522252803c405200d3d9e15f8f668eab1d54816c07522a140a689f855d05521ffa806c40307fe3d22768ced12019405e7e68ed8987b133c2688c3c97f72fec87990171b050a2605f921b045a49cc0d2828891f323e45fd84d11c6207b46675017899e361246fc8df0d393f6648e82ad138d3b267648fd9099e13446d44dd5a1e6371c0eb90171881373e2ba850a9b8f31cc0eb8dc698e731cc61f84d318f1371e5fd8d8497af2f5c6e38dd5099e373a6f5c0750cd5315674d8ef09893312462a81d91bd531260eb81d3189132c681480af014632c2814cd85014a326a813c0a3179d3b4676884cb098636b2768ced1098e36aa5e5c0dd1795408e05e80688d47117c3514ea380b244ca6cccd991d4613447524c7d81b2002a373ccd918fa1b9c76f436586d60d9418945eb880e101435f85ea9f1b166c7c6501f8b1201ac8424ec99fb23b242698daa8bcf08ac2f345eb9e9219ac2f585ed060d060e0d381829d5f3e0c757501d98c643f465e501191da243c48c894a9fb33b4476584d51b593e0e24a89139f0626f415689129f070aa415588f282df070c0b74eb9a1123e0a579caf31fb1167633a859c9d633abc7584eb79d723ada806cdaf1da6134476b5005a12e0fb2781cd7b1d7d3bbe77793649a0b3c0c80649398e8e1b1c49c48d39a0a234c6754eb79d6e368c2658ebc9d633adc6d184d51d613f7e30b86629fb33f6480884cb099a3bb27eccdcb1ba613246e14af3a00a2bca75ccfdf1d713abe7ec84d109a63aba348c19b0d21405e26a8c74a0233bd426a8efca01b375c78084cb1e0d3f3676a84d11b610976068825d10593bbe9b18dd1099e3722579ceef15e63732781cfcd1e05401626184c7098a3702777c4d109a63bba2f2c2650bca3c046af8cdd01b6399e0518ca88bcb09942f28eff013e399c2f3c5e70a6d3bfe7ff8d5919aa3bfc6904fff81b613546aa8ca919a117962f28ff9817a14da7fbc62922e53fc66c68fe189a239d2781cddb09a23c0a79fd0430f1a05f22aec55d1e7e2ada7efc4c3098e36827eccda1099e367a75ccda509a23ae279fc4ab1e7d3f3626184c71ba135ee75d84d11b4d1d0e67287431af53f2e2668fc789a63b5a5bec5730af617da18ec05f063a2c545be4a8193562a0453a48cd930e23345274f0b859e04a257ac05f073e0e6457a4eeb8e5e07ea72eceeb1e16143c71e4983948a125452f47299cba260c248898484431ca41104d7f8b3606f414b4b859af636046728b851afd3f164fc849113cd3eee7dd8a9509222a0a7decc8903da33ea7ddc48f092a2b1262bcc571b0e02ac6204c57815e02a462b420f86e60dbc2fc416f82de083a7dcc05f06b60d3c5f54fb19fee48327d2c03300720fa2784c17f004138ee7748f091c751a1e7f880f885671a2415986869f4319c431890791fcd3e6e7c48fe68b47168c94945018a0215cc8094f9594da1e4a7c8cf2b05693e362ca825490fb12442568f7d10fa1e4c30085fd14d921f6248887d1ef93e0652e82bd14553df6256849109ad3dee53882bd14793dd653882bf134d2fb65f688b6993330f48f38c98917300cc45c4f6d81fe04a27b5c24f04253d962c78f9105bd3d862c78fcc9adf163c90982de97b3412c0f581ef195502e605c8d0a8e87))))) (q (q (q (ReplayFast.packedGroup 6 0x2600480d105a6030614382fe811308840048121023e023408780d10176092c060825d1dde3ac476481a901d60bf413a808900ca356409e8d30811303ac1938d311b86372c6ca80a701ba022437486ed0e7e1cac14082c3031a07a4116432781462f3c7ff80d91d2509d605d85dd0a3e179a12ec0d11f6a043c09083d100ea01c493e82fd04c638ec80b8f031776357a060c08d254200240688fb50442043c05d811f01823bbc17e82750a3e0c9c309825c864f06cc7aa8e43045909de05186e484eb22ec75840c18176048403882fd245635ec1ff80c080e345f403842218012048417f828701a103ae0758cd483532d8c0d48bf6827b13546aa400b9e0234a42198ee88013023408780091a0a2bcc00585ef05fa01c68ca902c80170234004812900123414179808d00162bcc1e98f0b00e2287c0048d0505e6234c0468f0b1d6e4a8409e855d1ba504f605781310e061bbc2ae8d5d1dfa349c13b8ee680e3002c0048af307b20f4c046810f1d6e4a8409e8391076a1574211875504ea01c411084d1015e3a546ad8d23074a38da110cdcd19da36f46da84330ecd04f6005808d18ed002e0468127001302340878009024a4c541eb80b501320f841f28eef1d92002c17e925904420c9c065822d027a06cc5eb835d09aa34c467587a51b290d766aa8d1b11d23a3209eceed1b9634846ac813d066702c45874221821e496477782fd016a0c9c065822d03662f5c9398523053a088426784d11a5a339c4748d9084432f5c7648eb104420ccc26980f9051e34ba193c32717790cce5eb8ec91d6208842698dba864f0c9c80042219aa63b8c718828f0a1e03e47f1829c83531354601400b8012023409283d71dde0f8404c810f016a0bfc0058084827b34841298e34801719747a4832706e90026950808d059e048c16982d7027a3bbc75882f305ea2fec004800b044230049778333035230c41dc835d0b823d5c5eb83bb099e36446b3802504822f2a1aec13f1ffa0d7401043b9977a168c78b854106c506a61bf8bfb1d62220c1f585bd077217040c481a917ae0eec2678db919ce36446b3843303a6090447a43bb9b82364c6b485d104823f121dcc13f1bc60d76099835d099e35c467387171b210d766748d930e2e35ca199c4d319e613446a98ca9199d002e4698eff1a62370c6e58ceb1b2a32741ae819d001643ec6ba86e90b8248940128d6a84433ac495088ba827f2fec47c84d3099e326c0f68d72827b048c04683d1027a04fc11082f11bd508861ff810f076a0e4405e805d031a08841dc88691e02118c19943b99fe213440578d251dca340c76f413fa54204f41ff808d021e4bbc1ea83cd07a20b5c1698123059e0ae417982f50772234c05e805d031a04fc42681af1c2a3b8409887030e0e2f8c37784c3179e43ec0008d491ab22cdc6a843b988020ffc1ea83cd07a212a41dd83b5072202f41f9805d031a04fc2948545109a06bc1dc8d8f1afa368464a8d9d1b3603740528b1487732b5c35187eb0d92137424383b90e8633942198d80877302941dc8c8e890f2e141dc8d65191e338c6b080dd00150eee1ff83d107aa0f342688cb1076a02f402e818d027e14a42a2884d035e0eec0128487077239fc7108cbb18fa34221dccad703a60ee2243ce5b1cc21aec67e43bb99e237c46ef83a51a6d0ee61dd9010827f0ee43098275203e073409f81b6827b4a841ea83d102460b3c046810f027a15342438c150ae21b9c89945718bd23fe2243d2a1011a0b3c09e854d021e0f4409184870dce2f22243c08d027a0c1c08780bd090e4a8416783d50a9a17cc2b885e51bad15366bd80c18182249209ec08d05e604f2261cc8b19aa3214664827781860eb209ec10f017a1afc8ca83ed22a103ae66884d519390236950808d072204f475b84c301d640a46e98efd01b603f44c1811101ca09dc66d421fa27e2252075ceb71a0a0e4407e89830a9a3b4410f82fd2052234c6e98d271d3202a412780eb1a1e07640c98e071f3a38e210fc21f15e515364c18d0505e60bd44698a1f03ae23840758dd2898704f4579808d09860344169854c84bb453c12e454d8802100c1ff821f2082416c14444c3827a023495084c31d6e40a4579840307fe087c68282fd08023b441f98eb715ba2b5c09683d307b215344714add81e646044abc0211f6642a2261c0fd027a130c04647559ce213446c444c387221d5426384c3022e30fa3aac7550722045c8f38c9f09a2335a211cc0709a22d9a09ec08d072203bc08d8115023204f407e8f41250a13542118c7523ce3342211c39115ba3d049428c6909520f441ea821f201a255c2114add98c6479c65e4957a01a0ffc201928d15ae153610b807520b62c447b782890a4631543dc82ad1ef5108e06d80eb185631c462f8957049e10cc6618906827b4a8408c811501da046c077808d072203f457d8b2b15ba3bbc8928d17077a0f14779854d0b4e0c3c31f84230042489c09e920b1926050432e923d06962c0461f84cf19312c062698cf316012b7694684a907a20f5420183ff043e238c56e922b06012b7610f839116560bf456e4b2b9656134463091e719752cae61c91e719292b761ff840315b92c062688b0123ce0764651413b9f3a04ec91e4b01984630a462e80a304263f5257dcafb09a2325c8f38c3a95f733048f38c6695bb) (q (ReplayFast.packedGroup 6 0x1bc2f98665221a09141b78bc90321074e0e981d715c9091603786150cca02e488681908173035c132827a80df00145d580d6800b017c18a810b051e001417d8005020e035c085805f062a18542b780b906de2bdc05f806f0b0503760698b388173001430a900b01ae042c2b7868d000a041c1b98b4118262bd407f8bf51fca3864248888a80df4de433240058216017c18a828f048a035c23584e909d61ac432d8fb90cbe01bc02f810710d202e45da8b6915fa2e9406c819d000902e6085806f048a02e435c810710d2035c235865f09d213ac35884e7065e03fc7f280dd006a00a481f8e19049e125418e40dd81fe160482284b48173042c02f8315051e035c05c80dc848b035c06e810b00be0c542bb856f048a17cc14780b9817217dc5fa42458216017c18a8245051f041c6ff4245a33a042c2b7868d00de041c12291931249091608582cc80df042c27484eb01ae11ac358805f004e2d845f4806f00620d3c147865f0cb62ecc7938c1081bb18f4150810b00be0c541df80d7048a03740838af50cbe02cc27484eb08d61ac427384ed059a2d540ae84f716e62bac6fa8be4859b03fc7f242a1848a017c059810b09d213ac06b846b0d62009c27384ed16c22fa42968c1100620a3c32f8bb301b21a440ae8b82851f042c60940dd8ade15dc12285f50216017c18a83bf0c2a139c3328731182644340838af501ba2a22122c10b01ae196c106cc1316da134c5ff41d58946102a0c8c05f062a139c36840dd80be40945c340d78c360fb4080861b07da035c5d684e709d203749bb84a3200903762c0862302160a8406b8bad01ba1854333805f062a15fc273856f09da07545df81090786219c8cd82f516a606445ac8b3d1ee60e6c14789bc832301bc0c841d586ae042c06b80dd175a139c27680b3177e0424433919b03222d645a78f7316924df45a687f9077106465a1888300c607644d140d7908e091443d8109221a042c0c8865d09ce0bf457482cd0e260834143835901ae21a40ea43598c2a188401a80d120ba0f4c22a41d580be009c8d081970a261f2c7eb419190f60424886810b0c2a139c27486630f322bdc0da9073030e21a45d381d5172e0644803802f00be009c01a803901ae1f2c7eb8b3d15c630d41ca41d580be009c5e08b3f0f862bb45bb8b9d171e0d640ea802f072921ee30d83ed10f6443402f84e718161974433810b177e1c4c5fe87f711051c4e02f84e70e25220e5c084d516fd21ee30d810907d91fd602f84e715da2ddc3fa8bc290d301bc5a680ab15c5219e5e68ae2816701bc5ac80b316991f2e3e5805e908f186c08083ec8f872d4406d8bc081af2cc406b40dd81ba2dec5ae435780be0d5c1ac8bf08e272d245a88ae30fee2da2309c8470c26400a06ec0dd01b62d3a06bcb5d01ae2c920cbc02f005a2c9a0c8c19703222dc22fbc05500a2102a1efc3df013217da368d38923260952103cb4b164a004402f8027165e1b443899391040d093e1278b4f01aa2c92127c0d301b22ca2126c24d049e1f0a431c0d501b233ba424c45101a117de1f08d1c8b1316f42c483cd0bed1fc67158e1b1a251f2e1a7835917cd0c9e1938ed48e0f3e4c4a341eb83d61c1a3e1c2531c391e9682c829a814339ac0508c448ecf298c4bf41f98b6e07e23aac57520551d3e3208866814b02946a447199dba37f20f5c1eb0e311c5e70f8e4903da32e2377d1030e2e1bba306c02120c221ea22fc45f1f5a18c430640a599c2322c6a280a51a79115643184548e7f32746ba8ceb1b2a02946c344c989923612327c64f0e7d1d0e29c8a368a87150c56f473f819e43c47bf471983de329a07bc46b0826190422d80f71e8d1c5e26584c91b3d1c1e7078cac835f45940d785a71d051c060a7859703c90b9e25583f505cd1bce7f386988ddf3acc26a8da482b3056495d46ed857e3ec499044998aa21afc24c46eb843235ba373c40f09562c6a372cf6f22da3822362c43309ad1aee2cf8bb68d4718ec2d446598c9a49f403683451e11195e2e2927482b30ae40ac46518b2608640dd81e28c2f138c7d0461390922a022a2c5c3067e150c93a450f8c7e151428745ef857e17ba0c0c64d17be06022f7c2bd12d9179e2d385e68bdb170c92745e98c32199a151c62b0545179e196850a8bcb051c79945df813a1f5496b43ed8c2a0fb22eec5bf044e15ee35f91e28ae70c946e745718c7e458a2aec2bf1f221f0a2a6c3030cbe0bfa2a5c32d22a515267958f668a83194432c83048a3f18d42db874f20650e16236905a814b02941c2450f82f201b2267c5730af617c2261c6190cc9121e30b866488474d7498b40a19cd6028465043b9804606740eb83b887db188c31086f287d706b40ab4297852e0faa1dcc0b307720fd438c42978f960a5a1f5c7cb1ba10f962a5854900b90eee0318065184d0ee6059819d173101de0e38076805700c40158cca874b44f414f81cb1bc50dd611c917486bb10042de91e1232d0c9e76784cf1db105b6136816d10590b5605f85ed07d90b0e32b8626852f376c2648dc884eb177c2b8425d85aa1c0487d4009848a0022110c24b01a106a6095812705a6034209ec643241102363158233052d000e10986eb0d8a1ba400190f6811300047eb40098c7a0022038cc491bf61fc47264009811a02246828af300120bd417e8071021d) (ReplayFast.packedGroup 6 0x2a40118a8e80d3031c62d80a9004601a400980d91a8e398c0c68e79026a32d48f390fb0dd244b429b8e7c826b031c62d80a900d2351c031801301b2398c09a8d01168e33fc73d81231cad04d608f8134818f004c13c852c80d30404063806882a70d4c1a78e75084a397a063c01304f23d72034cd8d002609e40c680691cf6046408d8cb5190e028c68740699b1a015e2638e788027363402b8e6d002604242698e7880af391c0d681b5002603347068e5f018e363473e805700b63d3c70b806908160e440a98e6306160c6419a41539c8e004c066805b1b1a01a41db8e7907a204d62638e7a81cf03f46a34069835a06d470680c700ae39f40c685cd0cee01a41e082651a8e32d487d86e90ebe14d2066d1950b7a0ed2063ce7d06be0d6c1aa8e6d1cbe398c8ca830f049d004e7238d8d035a37bc012805700b63d3c70b802f036a39f462d8013018e033473d8123196a039c1af8355078639b2073c0a9031a2de2066ce471b1a06d473e84cb1cea03341ad857e819b063472381b500ae016c7a78e17005e06b46f780251b1a316c05480131fae031e6c6804b01a6036c6808e75022609842148d4701a2462472f842f1cc638942bb86e30671004e6c68c5b015206b46f7802500ae016c7a78e17026a06d473e818d1cae05ac65a80c71a02047c0888e7b1a8e018c2658e75019a10a472f85770dbe1b6c38786fb02a620040858e790026039a066c35f06aa15ba063c18d00ae016c7a781b5035a37bc70b8135004a363462d8e5702d632d40548e7d01a6094c2c08e7521ca1bd406680c70862351c08c8e7a8b03034c72b8c5b015206d473e805700b63d3c70b81ad031a37bc012802f0852397c1ad86d50d9e1bd438680c702a6351c07f88008aff10a472f457798b6018c05491b123a620040858e7882d702a470b802f1cfa01840f891c90dd21c548a1816b0496094c7128d01231239d406d92f887670ecc73140e79a8e39ec23980e68adf15bc73643c18152028c62d826519690d1e1e083468adf0f4c731455f86a2311a1e1c3d11cc50ed65d480bd076a0dac1e1859f245114de0d9853718b60e7c72f84291fc114de0d981b50a5b041c183444399ba331c2218cd28a372e448c38668818f030c12980c683df07bc80445139956094464444f785520aac46e44f3a0ee4002276c4ed0b420ab4154891689db297c49e82a713d112d62cd84b52476077a23cc479222913a619684a3211512e693e80390cb104ee09d8f9d03564a620aac63d14fa27342768a43097229fc0aa8a7b0b1e481c3b587d313023c54274849f030229dc8ad8a7882ab13b452184b914fe13a453e89cd02aa48c44c08f8d0ed512e653e84ed14860ba44e68a0f09723d2c4c044b9900a0aec58b858f092229ec25c8a7689db29f44e6862b01de0b3c158924b1f863f2430c8a0f124626042cd82ad09d64a2453f44eb858218d494e44e9941e18f453e825713990eae91989310755139e320841306ad0cce3c686c90eea11f426c84d706663f42135c26b1091133e31582a9240e08cc39944b58b361a1221fc6330e8a12c42078f2488471934036441f8556107a05cd04105a605e405c441f854e257a20ecc9110b9105e1b984cf26b50d0e1c78343004109161a4824487db16c43754005800a1be21e7c0050b1106be00281ae858700141614275800a09d21e1c0050a6d010e0028042877f00148eb43b9800a1f121cac005118901ce002807280d700140354393800a0f3a1aec00522f50d66002841e86af0014313432f8b361664496431d8b5e16cc56a42e78bfa4b8a16ec5750afa17c2166d1810e0d0a86315862913a10a3e8b78a2884ff123c173408d8552023213dc5b70dd9096e21183e8849f0d742fc4245a10e49d2106c417215103760ce80dc80ff035403f4207815e0e4a101c25b15e1075e2498f890f6e17f41bc8607253611ea0e9c51b083906c62c8890a832f00dc4bc41918abe0b720c3c637087d037613c84f281af02bc7a240b990ea3c82059c59b0bc501fe0c9827e80df386424884951115017e155820280231afc2fb400580de01fc06b80b30cb6001401b80dd007200d412791af00223ee406e824f169e081c5a4401180723ee402f8027005200d40088fd6800b064406b80b300de017c18a8005144a1b3425a400581ae075c05c80050322043a05cc19100be0c541df80b881bb03740d08195171903765da8193172902ce037861500fe199457b80b301ae00cc13d40b380de1854836807f80de035c30a865f0cc206c4886807f06de02fc0c3889f23f6017c18a84e709d24e245f6407f81ae197c10680d7000a197c330910d0212017c2738bc518322bfc3fb8b8680df139c276815d0166017c18a806f01ae03740cb865b16aa0e44366807f049e004402f84e909d611ac58a86b117d62cbc18e4197800a0c1c06ec0d70cc201bc02f831501660efc1b78187180a197c01384e909d61b3403f8011032e11ac3588fb916da03747eb40b3894601be05980d708da064403781d30d7e00142fb91b7021d074e35f8bc88167139c276815d01ae01bc32d865f09d213ac23586b1000a15bc0c8869509ce02cc05c8ae915ea1fd412281d309ed091606b81911fca075e365827a816702cc02f802716c230445d9852d17d22e0c06c80310d21064621380d680df035c30a85770ade))) (q (q (ReplayFast.packedGroup 6 0xe47d29317012a20d40ce81030982236a0cecfdd112e014402980551d9e307c635839d07363b642158ec282070afc081418f89c2138c45b410382d62212075c039006603ac25483e881d702940758103006600e498b838904b63f742a382db113222d44608b070c523fb4454410388ba0b6c46d40eb9fba00e42dc82b9014a0144019805300aa096c98b854706ee161c1c4863d160e040c0c787e51f3e1b1c075806f1f12427c455418f9fce1a84319889c8207225c448888b111e055431885b31fce18a42ca840f0fca424c30b8f191f3e0a94117829109061e0c43540eb833a225a052cfa509823e9425b80a51f4a063c35f823f02d6222433788b5160e22a442a840f0c56481c11992d102e502960c786bf1f4a08fc121849d095200e40198053014a4b7c06f84a3049e2c1c7798e431762040c17f865f01d5093e0b5824f0f0e1f9443986c7027f481c42240a59f4a063c35f823f0486128c7d2818f0d7e08fc16b811b05e60bd4121849d007200cc7228429014a03ae01b8033027e124441540a5806e00cc01a873f014a234c73380ea848712dc121425381e24b7a121c4a90485093e2d7858f006600d4503869d057218d409280df1f82216457c81b4848716bc58382430fca1d4c34e81550d4e226a121c67f00de3e7c36392e3101e18044218f8b108908fe01c80330d6a235425b8f5b115e228424890990c56212a103c87310b248144154203806e00cc95a416b859e05aa0dac8b510e60afc415418f9612063a0d7c23304f5063e0c786b5119e06b646d803900662c1c45188510f9e1fa43f2880b1f3e067444b84a31c8a382418a88bd0d36204a0cecb071146410c24f88b0831f3e94254803900661af435985b911b6231c7f387e51f3e2c1c4518fdd112e410c4588389262d05ce01c80371196170c833416b81de4b7a0b4cfa90d11056e31c8692810b02f40424153899a1322066c5b50199041e1bf810682334a7c7d5854502e63d4a083cf6f035e3cca074c63b01cf124437340cd8c72059c28b40c394e227e4153894e813723c415589b881031d2c3f48a5280ff12b43c587e9066e11ea03bc19d03421752035c06b0135015e84686848033020403b400f8946255a001c02d014e000a002c005001e32fa002cca1000a00646524005800a331c215842919ba134466c4005806e32ac0c78025006a32240698039199a11341a78005184e39ac0ec8b990d9e0e7c43b8cdd23620404646400581fa00e4666834f006a00dc655818f004a001465b8c8923a202bc00982f125bd005637f80e8801f32840028cb7006e32ac01a8c8905d60bdc66282070025001601a803704f2144c002883b05a609b2002c01b00a600140ab8ca4800b001401a8c8901aa090465f810701fe042c6508c27191a33741dd8ae7223a1bc42478ae0800b00dc01a8cab0326322406a8039199a2c74590844d086610dc21c843519b2001400a83f30852109c6638cdd069e0064652823f048609043e48cbf0f2e041c613800f1cd6137200cc01b00a6055a00accd3006a322401c8ccd0866336401b8cab03261134214842700ae331a002c019000a00546694057888632843858aee803300dc01a85131075005601c8ccd006a00dc6448cab0326035403f87410fde0ec46504005806a322401c8ccd0866336413c80370c8609cc11b8665086e337c2898cab00a2006400d8b23002a0f3468582d5000a176c8f1903f194a015c36b82c503d2073202bc19301aa1cec14040158072333401a8c890866336401b8cab0722005465b80d50326144c2148cc7069e0c2c18b90650ec10056219866119b1004e0098e75002a32d402b8d47023239ec2658d8c80af005465a80e71cda36340668c5b0152004c73a80571a02034c06183d31cc62c2c1d640e7802639d426a8d8c819b056c0098e751b1a054c00a8cb501ce1bd43b480cd07a60ecc72f40e780ae34046c68ae701cd056e02b8d01002639d400a8c6d1969054e26a8e6c802736340098e6d00ae340406981530e0a02c409841539b1a004c5f08e79021221dc00a8cb51b1a004c73684cd1cf604642148b128027005465a80131079015e00a8cb51b1a004c08f8e7b00ae20f40d64057802a32d408f8e7b02d2363200ac0151a8e04046c680151a8e054c08d80571cf5054e00a8d4701fe0c0a09ac6fd23b900566c680151a0201260698e66802b00546c6813501b6036473a8e4708d62c3200ac01501be021c5d48e57024a07c470b83050406139c1e440159b1a2cb400a8d0101a62f8c3819140802b00546c68b2d01be2ea402481211cf6054c723820302b605a62658e7482b71104134835682a72f8c381918b1b19012600a8d8d165a2f8c38180df0146021c095804904d6037c5d482030792112c1ab40c784a201a200acd8d01462cb400a824b17c61c0c6c6813101a6036c6808e7508d60342024ce4701b204c200ace171b1a2cb45f18703014604c46c68b2d0dd21c545998def0eb2004c024804b01b605a473a8133002a10a40ad91f71cbd01a606990fe8027004c13c80691a8e03fc183406980d2004c6c680d9018e316c0a98e7b02d60f4c0d6c4cd1cd905ae6c68063204e32d20a9c153018e316c6c68069031a0f4c08f8e6d1a02157c8fc41539b1a004c06c8cb5026b399c6c640699b1a06340098e63018e316c034803102a6) (ReplayFast.packedGroup 6 0xb563ed87e905ce1eda166c4bd06924b64922811883f7163434587d90e5e08cc0fd42c586f60df436042b5895a0fd400140f3839603cc14f42b389220aca14dc2b512e60a6c151c2b512e60a8c4bd923512fa0b343e98f1505890b36151897b056a25cc1668f0d12ed0b3615a89730e4e427c9578974858b16ec4bf84ad1fce1a1a151c2b512e60a6c4aa82a30b7625fc25682c5056a25cc315851d097a18d431880f907ba258a162c2b512e61234259897509220a8a15ac5bb12fe18f44be89550c5617ec24f8974854718f44be429ba5a625d2148c40f0962185a140c54904a50296052835884e74bdc513426b8b864caa134c60708f509867668fcb1b5d097e9aa8ac709562ad212dc2ab037a12d2129c5b714b5093e153855c848706fc0464001800213ca007c001001d02e600080b8847f00041a1421380022eba103c0010599080e00083de83db00042a141d5800218320e9c001093107060008384836b00042a541ad80020e920cec00107c9063e000900682e700044ab416b800217aa004c0010011058e000838c82af00040e941538002251a09fc0011a39049e0008de2820f000460d41038002097a07ac00116c903ae000914681ab000478840a580024a8a04ac0011df501d6000807480df00048bc405d8002444a02ac00120b5014e000904080a30004800404980023f8a01cc001071d00de0008fb280430004010403580020172019c0011e9100a63fe8e6480371ff4734401380263b4c26a8ecc8027132c85240119d963f2c6d6400b9b12054c6c14005981236c2001c5af1d3d00065838003012a004c06a800b000618cc052828d012a18f4000801107e60144019805300aa22c445685b31fce1f943f586c70d9204fc45786bf1fba0014445806f081200a426d88ab08ca399c91885dd040d002e00180d50c660294207800b006a3f7400186330c7a0044338801b01121f9c42882330636179c45e4035814a18f400180010bee225c7c5878d0fd605f415a82b9006d002e06a840f000618cc00083f30922012453684650ede1e4c26d800b0946000c248800100220fcc01985f70d7e00148138e6700c21ec47c285b31121002e248800107e6000c207863314da1e4c26d804908ca11840088039006600d400586bf01121e1c7338cc90866321206ac0a5012a18f40088b0700062274451889b1fce12443f28f9f0d8e0acc1558802814b2c1c052816b10dd02960b58003012a18f443988850bf618ac4204095806600d407884b7024d022625786970f9e1bca024cf9509ad00de101883480533c8c34e4013895e12b444d40118b8600e401b90668007000c00080110b7600040b98401002618f446d40138b762354286800107e6163c0098f6f118227143de86c7206e1c9c45a80f52029004e00d805300aa179c2aa40038b76000a005c039006a002a001c0130002127c45a800311b600a4024849100723ba401a8d29182a0fcc25584331e0e4c9c44c83d5020d012624880391dd200d469483f31182427c3ee86c9160e22a425586c480532154000805100aa075400188db0c5600a424f88b5009200041f984a32566226418a8bf3204101262a38029893e22d400188db092200041f988c10b2a427c3ed8763005222647ee88d5138a05ca014c8db116a1244460909f0fa63efc8218013960e22a2001c49f116a000c252801b00a641fc40b815710aa23040a78e0a8007123c25388988003040c04a8001014a000c79d8fa50952233c46a803902d64b7c129888101be22bc24887871fce022c7fd8699057e217c78788328007025408180011f4a12a446a82b902d60b5c16988811066217c2db86350d4a1f9431e88cf05ca212a000c0a5006600d40028001000633bc68f8c0d10fe2f8c381813101b6134c69284271a51000e0758001057202940818fa50952000c50387eb0d9200cc0028039002636fc25b8f5b05ae20ac413827f0866208c26c916b092206b2009cc0d17a20852001c2d71071000607580a51f4a00cc00280370112000408d8d7900923502000c089014a00cc0028039006e00d40f6801305e200046df8dc91cb2365c1a8819301aa000a000c0a50066001401c8029181a034c09890270e060004109816304a23f5c74583511d2102260528033000a00e401b8029006a347c67d8d191f7a029c1a8801305e233bc6838e270326022481340eb831e03ac052810300660254028803700a6067441c418f812a014c0758051014a00cc01b818f033b2f641168012831f16bc07580a50066001401a816b10424b7c06f818f103a0a1c43a418f857a1f346898db10382034c813410389823e92075c039006630b204ac0a501d6040c0ce823f0cf205ac0198039262e02541c481b5031e222441085b71eb60f8c437418f806600e498b80951f4a12a40c782bf25be20643fd80df054508fe0ce80eb047e00e40198fdd262e226404a8823057e05ac435423f81d6029433c418f806600e498b809510720e2445a8fdd113216642c383771f4a12a42de866f0b721aec0b9818f118216d43148b07115218dc7cb840f1f320a943c587890ad61f240df822f053622220cec0eb014a3b3c01c8ec706a200cc00285cd047e0674761842908560c9a11fc0a707fa1ddc3bc8be310ee43ec9008d4f01fa31aa0cec39907363b640848c6a820703ac052845d0066)) (q (ReplayFast.packedGroup 6 0xb0a2edd09f25c62a9a027c63d009d034e31e80d2813718f404d40c38c7a030a276c63d09d9107e31e841e863b18f418e45cf8c7a1e7a101c63d040516e631e89248b5318f47e245a78c7a3dd22d0c63d1ef5165e31e8ef68b1318f477c45858c7a1ca2130c63d04c1160e31e8e888b0318f4354457f8c7a34522bcc63d1b6515de31e8ad68adf18f4535456b8c7a4c7a2afc63d209d155631e904c8a9718f482b45498c7a41422a1c63d1bf114de31e884e8a6b18f446c452f8c7a2b4a296c63d11ad149e31e88608a2f18f451c45138c7a282a279c63d1459137631e8a2289af18f44ca44c98c7a257a262c63d131d130631e8a56894f18f44e444a58c7a297a24cc63d1541125e31e8ac0890718f44fc44818c7a25ba23dc63d148111b631e89aa88bf18f4557445d8c7a2ada229c63d14e9114631e8ad8889b18f4559444b8c7a28f2222c63d159d110e31e89a6888318f454c44398c7a2b6a21bc63d12a510d631e8a70886718f456444318c7a2b1220dc63d15a9104631e89b8881b18f44fe43fd8c7a277a1fbc63d13d10fa631e88fe87cb18f44fa43e38c7a2a521efc63d15090f7631e8a1687ab18f44eb43d18c7a29321e6c63d15210f2631e892a878f18f447643c38c7a24f21e0c63d12690efe31e891e877718f44a543b98c7a253a1dbc63d15750ed631e899c876718f454543b18c7a27ba1d6c63d15510eae31e8a66832b313c0ca8c58874b102c579439f896e0bcc078828702523cd406840158c3a00521cec5bb07370e74484849b073a24241cd84b3120d0e7631e8911095a243c248839b120e18f4209890f097a07bc4868fe70fca3e243638905213e0c9c12a439b9222127c484863d121e124484c862b11e100a606881248037053c3168ba08017002c00d84cb00510e663d98a4e872f3a6c97d88fc871f0fe429785d2871b0994637438b8cca40ec02943899daa3b6c2658db0847318fc00f41b5892e06d20b1c49b077208e40b1438583761c741c58650862f03c48f6430d8a5609520b2c0cf0d6d04de2db81bb029e165c2708671046218d416086a50fd21f9c3f6880b075215ac39a85a909f6435434d830d260a10441ad83170eb60b140b28136870718c436e90390f6d0df615e91771e561e6a1afc4e30b660ea2195c5910655025e0a7869b24c2077200cc0ed012e00621acc5b107ed07ae0f587168037006c6c44353a67a2a9a1a8c71d101613840de82a70d36435482987010b9e0e5c97e434fa08612ac3c241d5813207521a4c5790b09084614f857d0396192c06841078b96041c108844708a6071c02e406b8b9601aa139c5bb04e628d21a1c0d71d310ce619c85bb14690ce631e8a3304e709cc502833901f6289a19cc273140a0b3c1398a0501de1244256912704aa26cc79782ad0fa608a478a8a1d1fce28c496c929e84e70ce450982730c5626ca19cc49d144e12b42488255124e0aac876896b04521f4c50e8f1525b23f9c5184273a0421f4c78a8fbf093e289c13985fb095a103450e8fe7097a07bc51840c9819200d213bc277095e44120e4c5870396072409f40eb81d617e219bc4bd0a4d0cae1bc848f07ea4a0c03f417b847205ea165c0ef021d09869b682cb153100460088261098a131c6d4430b80024dca009c0131b564d446d742dd80aa0bfa13bc99709562642135c5971fed093615e82350c6a0eaa114c633081e29b43e986890aae156439b42278436087436a41b5870606d20b8c6bf203600060b880008407184c54040738cea1922035c07300d5007e00f826a83df11ac8b7419d8a1a117a0abc67b02ad051601c88c2823f144c65b4001845608a4000811588da00d2000c6bf04560004075866a80031afc11580330aa2047c16e82f105ee0454000822708da40ec24080c9001218647a68f77028a03442158101031b04941018128823f08ac2028032822b1afc11581150066154456541158d7e4122000c2870d7e190c00040d393ae29342ae89848137034c33f809b055a0aa448140d3921e282c15389b88137026c4d640c9865606749594065849a1fc2027c96113560ab44774027822a369c08f8ebb0852109c7558ebf09a63ad4013834f03dd009e08f8ebb0192369c2138ebf09a63ad405e836f006a06342148eab004e045419b80651a1a034c016861d009e1ba43ab827707220c2c0f742779b4e045419b80c904ca03f465f90fb1a99047e06483391b4d0326064842720be3aec08a80651a1a09dc63283431a9a047c6d34343820203266d38ebf0192134475d40c9822a10a47558da71d7e134c75a8c65073e369c05480651a1a034c1eb80c9197d09de21981ef87a23ab208fc0a900ca2d1468641159b4e3b042638ebf0996109c75d40659b4e045475d806509963b0208acda700ca3b0421384c71d7d01966d381ef023e3aec82f8343022a04846a68ea907ae036c65f8065201207c413b434382420c0213bc3c91c45047e08a8d4d178e047c65f83bf1b4e09dc74041ef868611446d384451d76036c08a8121023e35347548cbf20be0eec0f78e5300ea198a1a1cda7088a3aec19cc10909a23afa057c0af1c250cde05880a31d6a0f5c65f430b86160d3c18b433586e2100c01a43278b4e0cb48bf8f6f06fe128c1e38fdb017a0dc401a43198722106a187c8770f590bae260800885cf18fc35f853d0cc9) (ReplayFast.packedGroup 6 0x4181415381de0b3c92582b102a60a7c2c38625036a3c2c09283e108560c4a0dac0ef059e492c30c823b0562054c14f81cb01a20174212838680ef3e3434140658a5e10dc0a7840c80a316ec22e400580020012006c4b7030210c4148841a800b0bec17b904905ee0bec0288065001a01dc2548217000a14a40da8e9b064e15fa002c051054a0bb417b82fb0b76019400682b100ee12dc254866b098607740ef827303da16bc254869d0fce1df423080051fa20f5c062889284e713041e0837d17de13720f6c2fb05ee0a9425283c306fa2f4c279400586fe1a743f3877d08c210fc7e88331018a1a048ba8203094600120efc5af0d3a1fa43b182172622070406941dd8c1218d43198555098209ec2b741b58b5e137c3df87bb0eba3c5434e86330aaa0ff41e0828521aa0eb203bc4a9054a01dc68882df248617f43db87e51f3e12dc81b84a90c0a0c9c15989e280ef163c25482170fb61f4c3b18f1509be1edc294862f0cc900360328051095206d400682fb21a610d41528483046609ec22181c12191003617d8065036a434c2dd805109520bdc1528cc3001a271c47e892712ba089403b89f30c6216cc3e881630b510036869824b042e077c48e8f2f0fb61f4c405871d1e2a3f9c34c828514ca053c6fb8d6d03ba00340548d0e83bf18ac10b81df044a01dc34c86310b6645cc7c68f331251077e17282bf11d63cbc03a87d303be266a0dac2b100a212a404685bb05f60bdc10b82a5036a28241ce89b71e5e01d43e9827303bf3c5414286f2836b18d40da891d138e166c797862b0fb645cc38e85630b66414c34c828514c906d61be825711f9023622582a505620ee41be843480ef07b4895406585f60bdc03282850c7e0e1403b85bb05f60bdc046852f086e10348078158811b16ec1b9805105f60bdc10b82a5036a1e543de81490fb61f4c38e8fbf0119052681b8d1113e10236254838b037a078c16381df004622fc4f88149097a12dc315808d15562af407084911fda1ebc1628fa70db647c2163c075097a12dc4f082c713d50e2e25e84b7126e24fc163c4910f5e19942b0924680eb18a403a40778b760e141b982fb05ee019414282ed042e0a941588f771242114c4e5888714d248fc0a781b50c0218347018df71ada12d43de87db058e03642b1871d0db2175c1c78077227207721c2c5bb05f60bdc0328285042e10e4568862905622544789825b14e501962dd805100ca1a644fd82b112a229cc1198385096e2b1a1c2c4390c56124485d84bd070a2ad2032c5bb00ca0dce2c78593086d01962dd8051054a0e2c1b981b50ef6019425e84b7087615842d68ac3159a2ac424885cf206d10ee10b85bb00a212a417d82f705da0a942eb85d526220fcc21d894d15862b3455884910c1640dc39087d31f7e1ebc2b4905313ed10ee294866b08c2130c2958aab157a2a3431b840f1fa20dfc21d80c5066245d434086131469019602884b705ee0bec82483730b760a9403285610b5a25345618ab1092243b42e7cf690f5d019617b82fb20920dcc0da877b071616ec02884a905da085c2ea93110a5219ac3328bef08c218bc7b781c114322a1c0aa8f4d1fa203140324373842e0e2c2dd84510b5a175498883730b9d0e2e2dd805105f60bdc3df87bd0eba3e7c0da864d0716412422e9043096e10ca326c4510a5e10dc36e840c871716ec1b9c327088106d636385bb00a212a4152861b206e344416f849513e227ac0da89d880eb053c12d405185da3db432682fb00ea0142082cd971ba22f2c6ee407581a201d40828cb280eb02fc03a864307150146326805101a102de71e802f1d42376c71e8c8101b2064c32c405180a20bb409580b705f60bdc3288b1106e51946176865102551966011930c80a30bec02884178b7a101420b82968ca3027402c43739fd6190c1b988b88c9b042c17d846b1a09192e530849108a519261e08915055223d231ec4c107820a9c1fe43bb81f20f9415383ba870308ec1c0462783b242446b14623855635fa029c053060917a624d91bf01fe00221b9c5e906e6130a310c5c307c9182e3c787df0565181624a85788a670ffc93c4229896208a21c2c63701cd0b9617287e50552294c7f78f2c859712b4257849882e7182c3038fa2803b0b3c103801d230203bc165829f24b233e42148172861f0ab433881bb0b6208642c98f2f0c5648fc3ed9093096a1c7439287630c0a18c40a6865103f213e42eb838524020c3c29946038562081a249c1bd0b360ea4249874b0fb64c8430187f28c3b06fc15f85b70d3d186e7cf86c705650e0631283810041185e29485048c2b12542488a108c273d34032460d8c5618a44e146018d0a40dc31589c28be314ac2e38f8f08110f462f889ff02c629141e885f782ca05520b1c0f102c50f462dd8a4f07a226f431585fa82cb12f40b245f187a216ec52786350bee291c31485f11496092c2dd8a4f0c023ebc14d85df80021afc16b809d0bbe14f45af46018bee291c1e887e50d8e427c2468727254229122fbc5f7149616f42bdc0010af517de1e889bd0c5616ec52786350be317d42f88a448beb12b4248851c8be317c42f9d2d302a917c62dd8a4f07a226f431591db09fd17ae16b84a0846f449c92b829f053a15f40e582370c95178e11b829c8587072414f420b9fd201541a4820b163e)))) (q (q (ReplayFast.packedGroup 6 0x136006846b001a0b6421c8047009a023417c84bd0c9d01360068047009a12f4753404d8186012e023849f086200340778fc308963fa415882cf08860b8c8c08207053e120c1dc84390aea04dc0254047893e15ac026400d809a1134257844d0c66003422180470896120c7e1843501861572006c04708963f0c21a82d1090608cc2dd84390c860a1c0bd8181063a019c023844b0302106c04e844d0522003478f843080cf011c2258483089a18b422281630bce10c41f18379091e1cda030cf1503020222023c047009b16ec21c4047808e3f4c02380ef089a127c21884b1081e19c431d84430b6e0b0435287e7059e0ac49259127053e081c241822f0aea0c6c025d0dd0889011e22685bb087210d415e804707c63cfc24f8430808f16ec21c844d0c7612bc21a82bd0d421f9402383270889011e21a86750c761274218840f16ea120a022c80920e100a608080288083129426b84ed0f4e0fda017cfc302a500b607782c280473d9c14c81bd078d0056169802301a2008c00a81ab005a03d408e84471eb500b6011812105ea0b5c00a81ab1eee0a5c05f80c90459008e08882f5005a010467d8193005e33bc0238c2f0046218c00a81ab261a0d3442d8c17191101067ce8014805b00547ce8111005a064c0d0804500820b5c023801505ea38fc628921b1c66012c655821500c21c1443b91f300fa0c64716404b85ea0444016819305ae068471f921b1c660134020804705e2048c26680b6805b010416b804705ea044400a81ab05da009c016805910b6012c431824b04a217046288c17195500b6020802d05ae011c17a811110c600540d5822b00ce092c12885c118a2008c986834d0069019e17682f50096009a020c2f5002a0bb401382f10082012e16782d30135011e16b8015000202e2020c24b0272396200ac2d300ce0bd417882ed02220054023804b00f6311405d834d008201a417a82ed004e0b3c04d404180ce0bd417882ed02220054023804b00f6311405d8041069a009c6b68241004a034401a81b31bba04141aa84471b7d01ee6b68199004e090403d873d050502862e68bb0802b0b4c08882ed05ea009c0338d6d04820b6c17882b9042e00541f4890111e204cc31a800111fa16bc2c792d51bb21fa4294872505ae23747bc816102ce17b447d4015802a044417682f5004e019c6b6824105b61034208863503b2311405d82b9059e0b5c25384c909121fa40008725018601645d89269162206cc1dd8621249d005603382f51ada0bb401381d9188a073c0ed811104822dbc16d82b9042e0aac00a82cf05ae15dc04d829b0b6e3ebc3f487250ec607e40538dc90bae486c4e38fcf04e9005617682f5004e0aac0338d6d03b23114088824103320094167883f0212375c05084ed01e212cc0688d3310c60052050c2ed05ea009c16d8577013618d415580671ada076c5b582b905ae0a6c78d847508e234cc08d8dda80d32c4472c406782220bb417a802702820904033819901b21452033c06900ce0004065406780d2047408b80a9016204440a0819905da0bd401382410142019c6178c511866094406340a181b2347c6ab81351c65019e0348265040a12740338123059e02c4169811105da0bd4013814104820b6c10b910707a6486c8de83d90802141c2918577013613b41cb8635095a397400189f280d3028c169811105da0bd4013814104820bc40508c0d16460b5c0a881131912047c89486f701fa01a4646415183ce06940ff835d1761044e17a812119be044c64682cf03ce0bb4013810923d6337423984ec818f031c89486f680f71c3443b824103b23d6403d414185a60bd40a08de102220bb401382cf02a233d4128809a82a3044406c82f502f1050616782ed0402050408880d905ea009c16d82b90aee026c31a8001034a058410b80cb176208b46528c4d017e01840e88e05201213343f1414185ea2e240a881a504020b4c0a0415185a60bd46f0811101b20e74128817919e905064d0818902820bd4178863f0086199a099c0271ada090415787510e1e0544877813325e635e20a8c241033205420bcc113023a34e47338ca4826b094453780c682230bd41788d9702223a8426384cb1d3a109c74b41118246046c0908cb71a96389c73340b983562ec201fc491149100ee1808005060900c604e802f026a35dc017813503be38a40188e2f022234fc01d8485007e001c04980990b76077406780b902f2061c15f817e8173108c1a2833f01723d5209ac03f023a02740498099026a16ec0cb41358b8204d413741978126027401f8197034e098c85685451119065e04c8093013a00ec2428031032e3b147438e011b5e0f4c76681ed1d4e090429b87f9055620fa0f6c10b1f8d065e01f81dd019e04d40bc818702fe0afc436840f10e105fe414840f104905e62a5802f006214d44598853114e221c41b88c90c5608cc20785b50c6e473a09ac17902fe12e401a803906e2065a01dc2b103d9001e01d803d026a001a0f6c111005e00c489e81ed07a60f64717820903be0a742f186191d710826104925683db04447da913d007e077c14f857d039608fc06841df823a00fa088c111007d077640d81dd10ae0afc43241dd90360b0415d8886830f00b4017803103ba20bc41285b3030d0776016802f00620afc2db80f9030e21b20dac2cf0d7e) (q (ReplayFast.packedGroup 6 0xe920c3c30b001903ae075800c82e305c4006417f85ce00320bcc5dd001905b61e7800c82d71d54006407d80fa00320afc57b0019056e2e6894082a717340b6415196fa00320a4c5cd0511050e0c7800c828305ac00641398a02003209ac20f001904ce2d1800c82431734685411f977a003208ecb5f001901662e680588237173440841198a76003208bd2f50019032e2e680ca822717349ab41119e1a0032082d1e3001901be037800c8207404c00640fd8cee003207bc3a1001903d62a3800c819314f400640c78d7e0032061c5e1001902ee2df800c817316f400640b78b3e0032058c553001902a62a8800c814f173420540a3880e003204ac4050019023e2fc800c811b00841a28126809f013c15881b48117414c4c540898922022a027cfc324960ac4117861901f603bc167829f0aea081c89385bb001a013c16780ef224e03cc235805c809f152413b90dd1d36013c4cb84d712b2239c4c485af12b60ab43b2404f809e022424084c9098a0ed47db840f0d461f9a044c95b0922147427f8088809f11b44b8804f132205244ad80e8811318d44b340878b220ad203ec00103a501ee0b885de80d316441ac4061812a0b32018c5e30cd900ae018802a809b16bc7d687e90ec61c940fa855b03e6021c0f485cd0b920672025c5fd03f5011e96c8118808b19bc79786110fa5003600684bb00990036026846b001a011c845848d00d201144fd862b0d061f6c3d4810108d6104c19b930102ca0cc434c8a3f02b63cf44d4404588d6422c2098045001a012c25684a3260201ec4ea404b88d6422c0348413001a18ac246800d0d061f4c78a8045095a029a023c04d08d6011400680470d5614a4025807d0aae15642cc8595011a018424884ad011e0aa4859861b0fa61f947df82690d3901f6824846b0d5614a40258315008a003403e8a7313f612448a582a904fa1f6c0308773242e0fcc25e816516b61bbc04484e7163e0bbc4d4823d028648f203ec46b082601f406f8045001a12442568fc10b66028a03ec46b0d5614a402583150826011400680b1138e124413e808d02ca3cf42f7850280970c5407b806901520114006849104fa01f4256862b009502a603480b713f5011e0268047015202e47e989a8817302a407b80690cfa139c11d846b001a02e4315807d808a003424884ad0d061f4c78a8fe701161a6415c807c81733f0c320895d05c2071491e92d90a3502a607b8fc3062a11ac2098045001a01a405b89fb136e12b40548faf1f1218a404640b78cfa139c11d846b08260114006862b0162124434187db1016254416782b10d360a7c103857315a102c6006862b01530114256800d09221a0c3e98f15014f3f9c051d3010d31011e0268047066d023e532832707a1022600688050ed628fa023c04d050e0a2c0448045001a0d8c0478acb05f20bcc17e80a304e2128c041804702be12447528e4f0e32318a051c04d011e2b2c17e82f305f20a1c044846b0826003419380a3008e013423584bd0ddd028e022846f001a0f4c98090ad008e07ac2c289a9054609344b6408f86620c542358413001a14a432e84bd26020cf434c84ef064e3414246829707e6023c3ed80a321c242cc04640a3808e0032047c045001a1dcc3d492170da62a5a044c46b08260a1c14580890bd60bf411281031595022616b828b050e1904044845b0cae11541b6820a8113171416b834106c60154047834680fb0ac411b407b9f361a62034c00d01123e32026c5bb0099018654b832715a10136022846f04be00343378061156a103c0348a97064e2b4427086290e4e1f4c4fd8611147e3f0c53982a9009901a6022800d1fda18ac4fd4061808a11bc12f800d0922018484c807b0d4e3e2434e8fe70b6e1a644c680691fa63fec52a407b808a00342488061213211bc0aa83270bb6277403d82a50562013452a407b8fba1b243ec8327154e128c022846f04be0034248800908c210a47be893307e626641568eeb19f2295475e822f0f490186022846f04be00343158629009702342fe8045001a18ac7c485031fce1a7434c85b712ba06047e987b8808b127c022807d001901162dd8ac7008a29747e9899300c200344f3862b1276166c2754045809616ec0228ac680970a34030824b1f020aec025404580c208d40228a9f0c764ac40514045a5a624ec03d82cf008a2b1c030824b001a279c15682b101de3f4c8c082371326062c8558abe808b011403dc4bb25a629749698ac700c2003412b89e680c3018496980611456029c03d839514b901ee563800d13ce0aa405187d30c3a01ea053c061254a28aa030c49f1456279c54f800d05d22b1c3198fc314ba0aa43d380a3132601843e940a3801a40dc9268ab9064e2a0a046c9d5064e27b2044c3271251011625f82db056203bc022407d93ce0ab449d407ba67a264a034ca2103022632033c307002a0c02026c00d1f1a18ac03d80690ed6019c026407b8d0a0032034c069133216ec56840698b762542033c00d0c561a5c48d8067133224ec1cd85fb267a24ca033c00d15720ce42fd8352809b23ac4cc899a8097264c7a58ac6808f3f6415482ab11f9003602580c3001a0ae40258435008e0b6c16b82d30872110c28f844a801b003402682d90872012c01d82870b4211ac25e8388809b003416c8439009601342d0933d0b4d) (ReplayFast.packedGroup 6 0x24b4311915d01be015c02f8007005e163c00f89d907a20aa490387db0e3a1d8c05687d31e7224b48ae8057046618ac31180df256e2a1c07480e7143218dc0c08a9280af001c02b892c815b001c15c82d70159015e4c388cd103e2a9427c8a8d028e14a47b184290a11007e017800701de0ac47e982cf227a035402789d9125a0a7c00f85b1043218ac91f8575221e185c546402f800e015c1e882b1003a0b3c06a89d9125a00bc1568ea480af001c02b823313b1015e003805713b1017e79e815480af031c0b8800700ae00ec13c892d051a000402f88cd02f202d4546848d16ad02d601d8279000e24b41548001051605e454681590f462d5c294831504c20474047883d2129017e315805f04c23f340788661022e47b202bc62b0552001c15c82d7130e0cbc02b40ada472261a01fc0b902bd001e00380a9007d001e05a80bd000e02b4150803f003a1a3c50387e50d8e01dc30282ad0b7102f601f84a9016f03bc7e182b124960b3c785913d01e60a7c09580d1028a15f40ad823e816b03ec01f408581de0212056c03f013f03bc15882cf010b44f41038573053d018e0ea812c807f00fc00389130bee00fc0b1800700c615e431581710b5e163c3b24063807e001c5dc8170807f0f44003803f04ae018c24f89ce80c712b401f83d1000e095c15e8ffb0fca24e4479403f83a60f4400389af055218ac01f8615142242cc2459099095a1f4c4b281551e2a4b647f38a14807f00fc25785f2807f001c07882a905ca09ec15c92b712c9001e003809f02e1001e1ee80850c6a001c7c387e90e4a1d8c01f806280e3198c1798668807f3f4c1e4804f09f214a401f406387ba02141ea86351f0e1f943a3806307a1001e1ea800707be01c4054c2b1032501c61ee80c707a201c40aa8acb022214a41d98159079101c6042817d0eea12b40638635081e04641e681850fca1d1c0384085803a0af41e84007810a000406383d5000e025605b80f50315001e1d980c700020f7404a808f0a5203241e685b3015a05542578007079102561d980c70002025429480a90186040c019806707920ac40ac83d0812b031c05180950066121c9244007a1aa05643ce83d11e2a001c3bf40ad82a21062042d2d30d2e02140ce409f813e058c1ef409f810a3d8c056809f02a902b67b182870c86104c16980cf08ae13f40b0851908b20f3204fcfc30f9e1fa43b187a90fce103c31984ad0a520f541e8859d07660b4c29c83cd079215fc3e0859709be05840698217253102161ea846108d6055425786330f9e1f9c3f2877d0e8e02140b183df1fa2031409e83d105a60f242cb90a107de034a042c1550f9e1f943a387e70b5e02141e683dd0f9e1f943a387e90e4a01c40038fd3079249a4027407180e20f52042c3dd02aa0f54338808507be103c21f86a3066214941d9408587ba0f5407d807187a20af4031d15d079100fe1e487a124d205842f683cc805b2ee44b389271401009634e8fe70c6a145a00ecfc3000f0ac415c80070002031c18140078572460400f8fd30b76013c00e8007073a0b0421b401f87d64712003c01f003a0ae48c085bb1fa603bc14e80fb009e0a7c2be85750c32141400389a10a42009423d8451081a14bc032862d0f0100961608517082213cc0168338800f0ae4077829f053a007c7e9804f043246040e580210b0e1894146830305fe0a2c0c1865f000e0092016c4ad0705001e15c829f009e08640e59181001e001c042810917f5001e15c829f0aea14148c081cb00420c24146810f00e2250c21581c90ee22fe406d8007005a0f4c60e80ad1fae06540ec80631bd230846f3402d824a04ac2278028803f3f4c07782b9003e0c0c32e82fe803f460414f81cb004215d402c81b31682049410890dd0f55007615c91810b763f4c077829d01f6013c14f81cb004215f42ba81b90c3208bc04f821713420164794801f007e486c5a0801d024a04ac068844f085600b201fc5210a0a00fc16083390c5248fc4d881db136900fe2c785b1016a18a491f89eb007e27da05acdf30a9227c455e8339159a18ac1568f2f02ce18e469d87db26061f6200fc5b1073a0b04480893f0c561244887801f0a522534282830c813f0ae48c085bb1fa603bc14e804f053e072c2be85750c320c0c17f828b07d6060c32e865f0a0a148404f839d04aa0b044a6800f0be224b204fc2b9053a186414f81830afa14842ba918107d614142c7804f0b62072c01085870c4a0a3410c8025055a027c05a819b0bae1ef43b186c7017a134426582d5213e27c205ece65017a01c20cdc3f509aa066a05ac41d0c4e02d461b419b9ce601c404189d2813f0a3415c829d0c4a0a7c2c39181039600841f5804f0432009430c857d0a4215d4282803506ca027c5fd83f50336135408480708337362c25189d2813f37a470881d903e2314c65781e704c900966be8e4d1a863794728800701b600940cd836121623f5c725809f06ca00d20f3c31f06760e020efc303073e0bfa0eec545230d076e31885f483a70f4411988d083a318342fa40d5891a035413041cf85ae0b720e2c3e50a560ec20dac63f0a5201b20d3c437043211b20d2c31517b506863b1811f8dca0cb408f419d882a17a20cbc59923dd003620b800c832706d400640018002003203dc07b0019063e2e683988317406400641898b9a))) (q (q (ReplayFast.packedGroup 6 0x6614382d30c8600440bd8181013a4cf401c8555010e001c00c80210102015402c408187fe0cec7214059813a05d40c0933d050e0b4c06092990faa3e74025840307fe0cd46f6404b86fe03c47214039802202740ba828705a6190c0bd84ad0b5e163c0eb849105aa001c3b180190bae0fcc7218021067600d402a925e802312b414382d300763f0c23785af002212f401c80c1042e012c02f808101161d8c9888059000e024c251832725de12e42c4409385a603042568fc309223d8406f80930a1e06ac07c91ff0c620742049c0a11e61022e256846f0b5e1fa405e849105a9020625e85af0a52196c175848d00b21eec3b18f1505aa02f202cc5d509f2163c1df404b85a600e40608217002212f425682871f8616bc02582bf037e094c0be81b10fd21f943ba87250e8e07e40fa91e702c2442c136822f018a09ec14c80cd01c618cc207843d08c2119441690270366028461d404b85a600e40608217002212f4256804b0b1e075c24882d5000e1c743b184df0a52016447284f71771016610b8fc30b5e0aac05981bd1772330c11391ff0115012e25685af01a613141e381b10c661f3c2c9800700061fa41f9880b0e3a128c193841f0992025c1da4039802212f42568fc308de0a9401c80070096124402c80990b5e0afc13d82950102159c119847525fa0fa202cc5af00be129c1df80bd0fd20c9c38e881f0755012e02c8005054a004425e84ad050e3f0c125804b00be024c2c782290c36182c48a87950f7a1c8410c81bb1f4e137c6c38f511c81024e256846f0b5e0efc26080bd0b26086431987eb1b0e000c26a83328097092c1698287000a01640498fc3002212f401c8007057e012c04cc4c9098a0f1c3e78739064e0ed2025c24b05a60a1c002805901260afc7e18011097a00e400382a5095a16bc114822711ca1f4402583271315024e6d68e5501ae3a1201cc2a5095a16bc247803880b30a9400884bd095a3f0c2d7848d0946001c01cc1d70a9e0ff426081af098900de25687bd0f76186c05a4011895a02fc008810b000a0b4c095809301320a1c01d8643049600e402c8035006e029c79b865b001d01661b8836f1ec500e678e80dc806f12e409482870c8600d479b8037001e062201bc039004200d4002803700b205740db826706ae2d6c1e980c280b30c9c192800702420e32008c2d3017e04ac04c8643050e3f0c06080590196216c5a0910b08463cdc30f9273039a109c0878011220e0e4a05fc10105a603fc0608059042e03b4256828700763f0c0a484610cb612e4661801107e6289405f91ff16223a6c27e80030c661554066887c8023092c14384ad05a600ec06081490cb6330c1308011042e3f0c0b2825e84c3374c77a8e9919060fec687425f895a16bc248848f0aaa001c3db8e090fd23a6c3b180030baa134c2c485831b4a0afc20f4149850e052457942518686374a06ecaf30cb625146e280dd1a1d03d62ba80f4849b4ae499e84988483072c0ec880503b508fe0bc821903d908f600080c7011e198477741138b76044a0c7c5bb031d069e2dd81a680cb16ec032423b8b76192a116c5bb04ed087e2dd821e845716ec3b342038b76080a004c5bb0011089e2dd8948844b16ec1a542238b761ffa10ec5bb0a7d086e2dd83f0842b16ec2bb42118b7622ca107c5bb10a5082e2dd8920841316ec29742058b7626ea100c5bb147507fe2dd89a483f716ec52c41f38b7627820f8c5bb114d07be2dd88a483db16ec4b041eb8b7628320f3c5bb14c1077e2dd888683b716ec4f541d98b76265a0eac5bb1545074e2dd8ac2839716ec51741c98b7611ea0e3c5bb08d9070e2dd8452833b16ec228419b8b7610da0cac5bb086506462dd840c830b16ec4fb41838b76272a0bcc5bb120105be2dd88ee82bf16ec49f415b8b7624da0acc5bb129905562dd881482a316ec53441458b762aaa09fc5bb133d04f62dd8abc824f16ec4f8411d8b762b3208cc2a503be13b2088c2d10181043600c85cb013a12f41118b350a66008401a805502dd00c615882cf01de00c2081cf630852142a07ac1c70386437401040f19e2e0432073c49502d103968ab800681ab132410c83e881a706f40df83c6819b18f432482ad055626fa061c021024e04fc19080a6817b12943a284c0816b15548a640ada136001a02fc04f0535015e2518006805f163c1c7909f0fb6202c5cd87dd0d92175c0b484db04360874234401f8b76017c017801f08ba067400383f50b2210cc13080570956103c23284630fae410c3c5876304fe14b429a8f6301ca14a43848bdd0bb2089c228818108d900be25e86b7000e16ec02f92d308660de422980cf08f608d406284bd0c821644209833703de0cc422885ad005e171c9888529042e19a4038828b0942080c066846c805f16b427186750f7a00bc3da405f88d616ec00383f508c2117402b8163003d015e003843304c20d3a00fc5bb08ba127c00385bb08a610cc130801f005f06f421b401f8b220de41fa90430f161dcc1d1831508a619d400f83a9222a138c29784510a721d0c284856d1f3a494200fc59106f20fd4821878b0ee60e8c18a840f095611ec31d8453046a16b42d8819108a211b416b840d027618b4210852e800f001c00f85bb0881007e2dd801f07a200bc00389d9055218ac11992070fb61f4c38e87631e72) (ReplayFast.packedGroup 6 0x163c01380210a52197432d86c30012085c24686890fb61d8c2ec805680433f4c001821505ae00dc2c78021000e12541fa86890fb61dcc01482171ade15842d683a3062a04ec2848035030a047407c835102b100d62a2805480530b5c088854d00120b5c04e802880430b5c04e803502220bfc01092990ca607740194035806e070401a403b83ce01d409e40379fa6000c10a846b004e00dc3a78f6305160bf496c85ea806f3f4c0018215004e19740e78369066d0096093833902a2169409f40118b1e000c07c81ff030a1694100400b8482079a001c49f0016000c0088025006e1f3c3f286c70076245c47b8fc305620b3c0779181040e203c2dc80d10646063201dc0370f9e1f9436387e90e4a004424f8003004a163c79789c11f863f4c00e82b1059e03bc925804f053e26c430c81bb24d208642be8f5f13c900de012849f0016000c0088a51125e3f4c00e804f061e276a012c00b093e0044001858f051a13b42d780250c561d9449781bd0d5e262416b8d110fa63c543ed87a904ae286c3388999153603d49078a9d24223f9c1bb84a910f1009624f828d002213b400580030b1e16bc40389db11ee18cc3e78bb904d61fa424686050342278a005d2d300160ae401b84e50fd21d8c125864108d601c4294915f000e13a416b82cf004900de969800b059e0b4c16b80030b1e00444b48a030ed626c2005d2d30016004400c8037003a112450182c100bd00de00592d30032104c2358011006e281c2728fad09520a3a01bd2d3006e001c001849500221f94363924d0812203c15289e3010a13b201bc00b25a611ac25184e9041a00643018025800600442d784ed0236009422480b2804b000c0088a0300be18345c5400b80160434003400b800612541fa84bd013a3fcc00580138ca6041a005cfd325a6000c00885af042e13b46b74003893e002c008801305961264319802509ae0f0c2c98219000500960088fd3094a0b5c01b84f30026126431982cb001616bc01240378022004c24c87cf0fd21d8c31982cb001616bc7e182d3050e190c25283c30b26174c0018529042e086426b817b07ee1ce41db87d50205004e00885af0c82004c7e182d3050e033c96184fd094a0dd41178161006e135c01d84a900c500ee0df82bf04a60a043f480df0e4a48dc092403780260b4c008842f049900961e1859325ba000c10b81188027004427986410b5e12f40098007016e129496a87e90ec6457c9888529042e435c24b802509ae0b5c04e85cb25e24afc32992db02420172012d2d50fca1d1c3f387350fd21d8c3928235057a18d400885af00d219140df816703fa097412c4013897a0044279810d006e135c016849702ce011c026400b80220fcc1fa80070026002c25e810d00c2135c24b802509e600b448c81670ba20132012c01300220fcc0058061092e18c41fa8007021a3f0c020400b8016004c008802509e63f0c24c86330081002e00580130022009427982d3050e00ec32d84990f9e1fa43d4863305960fd4003837f07e616bc340912b07860cc419484970a220edc1c181c4804b004c0088025003a0af425240258026004424c87cf0fca1d1c3f4880b07ea001c1f984a307ee38241e183b722ba1a6c252831505620b3c0778cf9053d004e1fa849d000d002e1fa8007093a0fd400383f30022009425e810d09ae004c005804784320f0a009c297002a0bf4009864f005900961fa800700220fcc24c87cf09460fdc704802507860edc00e8739094900960048eef05de3b22011c4d7049e0f0a00cc643050e0b4c067846b09fa1aac582837502a615c4868401180220064012802d004500de25e85c3166a011a016c01d0405008e2568025002216bc0be8a070d921db43f487e70ec61cd401180070b223cfc1fa848f06560f9c1d38b932622457c26d880d06b6181c30780ab033e036c23393050a4d008e2d78011003200942568a070fd200b43f287470ec61c7433884a3064e3a6c01c854301a600dc01182a50136037c31a810f00f201241f484c901aa0ec427c81e125fe138427887c680931f9c3f485af0ce20a9c12a8479063500e6256851300be0efc1d58137094d00de2a180d3052500b616780ef24960ac4103829f01e6027c11c81b91d36157c1d48007094601240d6832319f246248914025803200442d7858f095a12440eb82d51ec2001c3b180df0946047c01b804b097a00b401282b123020a7c07981ad011a15d41ed402d8922007401c839d013600b2025c4ad03ae001c25184911e0e3b5c00e803901363af400282f904a239da01cc01d0c6a0af40e8403780320ae416780258922140c04480070fca0c9c36392e3213e256c306892704a9006600c810d013a0094002805507fe390c1b3803589460022012c2d70022009402d85450941009600c802105ae1d340dc929902c21f5408684ad013a3f4c00885af006a00cc426817703461b0c28288df00960a9474d87e90fca0fcc01b87a90e8e186c2e985811ee2160c0e2873906710086041840324b9006600885af000e006496c8f3d01be12b423f81d7155a009200cc00706f215fc7e980110b5e12b424781d70e6e006426081bd078100661bc8671095a123c0b9873707ce137415e84c0802316bc16984ad00224cf40c08019042e1d340dc8059000e15fc247837903ae153c03f835f08bd)) (q (ReplayFast.packedGroup 6 0x2e001800b00020034084931901d50036001810b0281002e0018eef001610b47ef80b10285002e777836b0006028c0374005893e002c002800d093218cc16583f70006003c252800500f6008a006c003001e129405c8001097a004c09c800d002a0fdc08283c3076e11ac1d7400b8022002a00ac00300020ae4029802c8023000c00084bd001a04e4109400f8006000415882cf0605002e001800101fa001c24f80050596002c79f800302e201ec016400b800602e4000800502e201ec082800b09ba03341e0837d0071002e00180a88013000c0008094800b000c01f80030012014406390af0006031c004805104122b2c001800503920644118819b0a520324356819d042a3f4c00e8ff5038d00260328209001600240ca80fb0429002e1048065001206540c8819b0006031c000862d000a0724118849b01f63bac0e187490f2240cc8ae80df038e0ae48f580bb02ae045c048807c801300140e481910c5a08c42708673081e1844396824900060a940c98214800b05c4001c005000600240ca80fb000600140048195093a007a004c005000606440cd80050006002c028840f0ce6002431684e1029e003c0e18fc31fa600740e481c70d461e043088723033a1e743d090d502c206d2007c0090c5a08cc1538eeb000a000c146801f07220a9c0de8009029e002c2c6871b0e92207c0f2903d22ba42840e391f10572037c370872b262a0884164400b80120014001800b001e070c0c88233094611ac0cd821521160c5400d400f8562002c167918101e611ac007400b80120014001801f1f863f4c00e82b10392071c16780ef0336069c11b81bb16320672004c0050006002400f8327041100260028003013e0822002c0030012002c00885b10032124403b87db0ec6008400b825504320ab498880070946001400e82b10029001600180090016006424880770fb61d8c00885b1002e095410c9311000e128c2c785d707e606ec01082ad0e3a078c03c83bd06460f1468b84f90a52001401286431ec60f2c05240178006009c10a8016804f000c008800900160064010923f092201dc3ed87a9000a19f47e1839d04624884074815902b6170c12284e6802f000c01080110016006491f81550012124403b87db1016163c27d87630b620e3c27087d3041606fc12180730752038c070837b004e4cc427a814b002d009e001800b00320084008923f02aa002424885b100ee1f6c3b184e10fa6163c1058073048611dc01785a5073a08cc40584fb0fba1b2429485311ec600d47a140218012000c0058019092201dc3ed87630e4a1c7400885b1000a163c11f8179024e443c98881bb0a5214ac0c2863f00da170c0b0871103ee00748f3821503c50066314862b024d0046001800502de002c09f895b03da002424880771332017a005c09f0012001400182150016004400c832702b616ac003401180160a1c00182150012163c008850d0ae21184248812f02d20fd4056401180220014001802703da07fc01087db240d009e10c85b100060854004849107da3d941fa80e48023000c10a8009000a082c14d849107da0c9c0c7400b800608540028011041607ac0c1822b053618ac00580f9004e1f6c688402782ce138c0dd85b10012163c38e872507524d9c0f1400b801214e484d8007032e1f6c3b9871d154a051c00540118012124400182150012001401385ff0c5608fc10281ed02f2086c2d887e1092602b400840278006163c002821d042a1a2c3ed87d30ee63ce40138021002214e40058f9d0bd9009e0b78225264100862d684e30012163c0de83a9064e001a00ace4f002a3a92005c00923fe14240d280068013127c002800303b2057c0ed923f027a000c00481cb02be00140ec858f1e5e002c3ed801d00621c9493481d28013000c0b181db0c563f0c10a815f000a076410c85b103ce481c013910f0076096c1f68529028e0fd48ff8006800b0084004800500270b5c04e84bd002604b2010c0030042124424a8007006e00a424e815e806f12740ed402980063f4c0108495000e0854688849d004f1f64397862b092a001c248823b0466266412485e5027900867e98003042a163c34487d31f7e3ce4987802701be008423e81db03ce42840af4027a61e3f4c00182150b1e1a243ee86c90fa63ce43ed871d05ae002400281e9252e1d340dc80271f4e00a401b803d03be07c41078211026208cc8ae862b0e0603a436c82c8806f00a47e98003042a163c34487db0e3a1f743648009000a0b5c3a681b9261e4a5c0138fa7013a194c98a87d90e5e1dcc01b81ef03f607cc0ea82330c56091c12480410332036400380351fae4cbc0b44041800607cc3158fd303f608cc10a8249029e179c0a240379fa6000c10a8009000a0b5c04e83490faa01ac94c91850ca600dc0ed85ab000e003c2a08042806f002400282d70e9a06e47e98003042a163c34487d31e2a3efc315803703ce044c20787af000e1594022805903d500de2c786890fb61c743ee86c91f4e1f643978ba30466133c0a680350c8e05a201ac58f07f242c406c82468053002400282d7013a0d243ea806b0ca64a5c7e98003042a163c34487dd0d921c7c26c83f508c2003c00340278fb219bc0bc820b02b6057c3158233081e03a492d839d03020562010c21502b607ec85081f2801300dc7e98003042a) (ReplayFast.packedGroup 3 0x6031c001817101ee0004005813508d600340078011030e05fc002808f02d632cc32a812306222c0c0b640058006002c00b82a508c2000400283f3003202c400384a90266002400a40078006000400c80b1022e0c5c008800b08d6061c16b82b9002e003c006800501fa062c003858b092a0074009801a803b0f4c07f81a88037000c0158001056e3b9c73b8dd31d323c1406c8355015d0066001800b01460452008c003001a002c00081350021005e001800d0016000409a80670023004411e40159f1a039c0034013844608b4418821e8023028c019400d884e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26200 : (runProg 6 (evenMask 217) (s26200,get4 s26200 0) p26200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h74 h78 h79 h86 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s26200 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4143 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1160,Z5422,Z1160,Z1160⟩,⟨(R u103 Z2059 103),Z6674,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2917 57),Z7536,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4408,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5681,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2320,(R Z6882 u64 64),Z2320,Z2320⟩,⟨Z3175,(R Z7696 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R (R Z5087 u86 86) u90 90),(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z6028 u64 64),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨Z2602,(R Z7237 u64 64),Z2602,Z2602⟩,⟨Z3446,(R Z7845 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z961,Z5249,Z961,Z961⟩,⟨(R u117 Z1903 117),Z6382,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),(R Z7427 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3722⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4200,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R Z1208 u32 32),Z5477,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6725,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z2942 121),Z7592,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4608,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1498,Z5794,Z1498,Z1498⟩,⟨(R u106 Z2391 106),(R (R Z6945 u64 64) u80 80),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3234 u64 64),(R Z7731 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5114 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1740 106),(R Z6099 u64 64),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2661,Z7283,Z2661,Z2661⟩,Z3534⟩,⟨⟨(R u4 Z990 4),Z5303,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1943,Z6474,Z1943,Z1943⟩,⟨(R u117 Z2781 117),(R Z7448 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4260 u90 90),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1299,Z5508,Z1299,Z1299⟩,⟨Z2219,(R Z6789 u80 80),Z2219,Z2219⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7639,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z384 u80 80),Z4692,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1571,Z5830,Z1571,Z1571⟩,⟨(R u103 (R u79 Z2447 79) 103),Z7004,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3317,(R Z7767 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z851 65),(R Z5178 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,Z6262,Z1799,Z1799⟩,⟨Z2699,(R Z7331 u64 64),Z2699,Z2699⟩,Z3585⟩,⟨⟨(R u53 Z1043 53),(R Z5332 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1972,Z6550,Z1972,Z1972⟩,⟨(R u117 Z2843 117),(R Z7474 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4363,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1373,Z5565,Z1373,Z1373⟩,⟨Z2242,Z6843,Z2242,Z2242⟩,⟨(R u124 Z3098 124),Z7668,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z618,(R Z5059 u86 86),Z618,Z618⟩,⟨(R u79 Z1593 79),Z5966,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7184,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3378,Z7812,Z3378,Z3378⟩⟩,⟨⟨Z917,(R Z5207 u90 90),Z917,Z917⟩,⟨(R u4 Z1838 4),(R Z6334 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R Z7398 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3639⟩,⟨⟨Z1099,(R Z5389 u90 90),Z1099,Z1099⟩,⟨(R u103 Z2021 103),(R Z6626 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2897,(R Z7500 u64 64),Z2897,Z2897⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4171 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1172,Z5427,Z1172,Z1172⟩,⟨Z2072,Z6682,Z2072,Z2072⟩,⟨(R u57 Z2922 57),Z7562,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4420,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u124 Z1429 124),Z5694,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2346,(R Z6916 u64 64),Z2346,Z2346⟩,⟨(R Z3182 u64 64),(R Z7704 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R Z5094 u86 86),(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨Z1659,Z6050,Z1659,Z1659⟩,⟨(R Z2610 u122 122),Z7252,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3472,(R Z7851 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z968,Z5277,Z968,Z968⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6400 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2752 117),(R Z7431 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3737⟩⟩,⟨⟨⟨Z88,Z4223,Z88,Z88⟩,⟨(R u96 Z1226 96),Z5483,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6759,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 Z2951 57),Z7602,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4620,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1507,Z5805,Z1507,Z1507⟩,⟨Z2401,Z6967,Z2401,Z2401⟩,⟨Z3259,(R Z7740 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z5134 u86 86),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1750,Z6190,Z1750,Z1750⟩,⟨Z2666,(R Z7289 u64 64),Z2666,Z2666⟩,Z3548⟩,⟨⟨(R u68 Z1006 68),Z5309,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1949,(R Z6492 u64 64),Z1949,Z1949⟩,⟨(R u117 Z2787 117),(R Z7455 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4296 u90 90),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1313 u10 10),Z5527,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2225,Z6801,Z2225,Z2225⟩,⟨(R u121 Z3038 121),Z7643,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4707,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5837,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u48 Z2459 48),Z7018,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3337,Z7782,Z3337,Z3337⟩⟩,⟨⟨Z869,(R Z5183 u86 86),Z869,Z869⟩,⟨(R u103 Z1808 103),(R Z6294 u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2704,Z7349,Z2704,Z2704⟩,Z3593⟩,⟨⟨(R u117 Z1067 117),(R Z5338 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,Z6570,Z1976,Z1976⟩,⟨(R u117 Z2847 117),(R (R Z7478 u64 64) u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4373,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1386,Z5576,Z1386,Z1386⟩,⟨(R u106 Z2270 106),Z6852,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7675,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5067 u86 86),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u79 Z1598 79),Z5982,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7197 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,(R Z7829 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z938,Z5214,Z938,Z938⟩,⟨(R u68 Z1854 68),(R Z6342 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z7406 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3647⟩,⟨⟨Z1129,(R Z5395 u90 90),Z1129,Z1129⟩,⟨(R u103 Z2025 103),Z6638,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2901,Z7506,Z2901,Z2901⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4181 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1179,Z5446,Z1179,Z1179⟩,⟨(R u57 Z2102 57),Z6694,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),Z7572,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z315 79),Z4496,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1452,Z5700,Z1452,Z1452⟩,⟨(R u48 Z2351 48),(R Z6933 u80 80),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3207 u122 122),(R Z7722 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5101 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1700 65),Z6070,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z7262,Z2634,Z2634⟩,Z3495⟩,⟨⟨(R u4 Z976 4),Z5284,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,Z6414,Z1924,Z1924⟩,⟨(R u53 Z2756 53),(R Z7438 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4239,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1239 57),Z5494,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6767,Z2196,Z2196⟩,⟨(R u57 Z3010 57),Z7618,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4644,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5810,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2413,Z6977,Z2413,Z2413⟩,⟨(R u124 Z3291 124),Z7755,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5159 u86 86),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1765,Z6214,Z1765,Z1765⟩,⟨Z2679,(R Z7303 u80 80),Z2679,Z2679⟩,Z3568⟩,⟨⟨(R u68 Z1013 68),(R Z5319 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,Z6514,Z1961,Z1961⟩,⟨(R u53 Z2810 53),(R (R Z7460 u64 64) u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4308 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1349,Z5551,Z1349,Z1349⟩,⟨Z2234,(R Z6817 u64 64),Z2234,Z2234⟩,⟨(R u124 Z3084 124),Z7650,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R (R Z543 u73 73) u76 76),Z4717,(R (R Z543 u73 73) u76 76),(R (R Z543 u73 73) u76 76)⟩,⟨(R u96 Z1584 96),Z5859,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u48 Z2467 48),Z7023,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3352,Z7787,Z3352,Z3352⟩⟩,⟨⟨Z885,(R Z5189 u86 86),Z885,Z885⟩,⟨(R u4 Z1825 4),(R Z6310 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2709 124),Z7379,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3601⟩,⟨⟨Z1084,(R Z5357 u90 90),Z1084,Z1084⟩,⟨(R u103 Z2008 103),(R Z6598 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2878,(R (R Z7482 u64 64) u80 80),Z2878,Z2878⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4391,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1390,Z5582,Z1390,Z1390⟩,⟨Z2297,Z6865,Z2297,Z2297⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7679,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z5073 u86 86) u90 90),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 Z1637 96),Z5998,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2575,Z7210,Z2575,Z2575⟩,⟨Z3424,Z7835,Z3424,Z3424⟩⟩,⟨⟨Z945,Z5221,Z945,Z945⟩,⟨(R u68 Z1863 68),Z6350,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),(R Z7417 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3672⟩,⟨⟨Z1146,(R Z5407 u90 90),Z1146,Z1146⟩,⟨(R u103 Z2029 103),Z6654,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2906,Z7517,Z2906,Z2906⟩,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4192 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,Z5453,Z1186,Z1186⟩,⟨(R u121 Z2121 121),(R Z6710 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2938 121),Z7582,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4512,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1473,Z5707,Z1473,Z1473⟩,⟨(R u106 Z2380 106),(R Z6940 u80 80),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3229,Z7727,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z746 79),(R Z5109 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1735,Z6086,Z1735,Z1735⟩,⟨Z2649,(R Z7277 u64 64),Z2649,Z2649⟩,Z3505⟩,⟨⟨(R u4 Z984 4),Z5298,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1935,(R Z6448 u64 64),Z1935,Z1935⟩,⟨(R u53 Z2761 53),(R Z7444 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4252,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1276 121),Z5501,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2209,(R Z6783 u80 80),Z2209,Z2209⟩,⟨(R u57 Z3014 57),Z7627,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4679,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1553,Z5824,Z1553,Z1553⟩,⟨(R u79 Z2443 79),Z6992,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u124 Z3301 124),Z7760,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5166 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u39 39),(R Z6230 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2694 124),(R Z7319 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3579⟩,⟨⟨Z1023,(R Z5325 u90 90),Z1023,Z1023⟩,⟨Z1966,(R Z6532 u64 64),Z1966,Z1966⟩,⟨(R u117 Z2833 117),(R Z7468 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4340,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1367,Z5558,Z1367,Z1367⟩,⟨Z2238,Z6827,Z2238,Z2238⟩,⟨(R u124 Z3088 124),Z7661,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4731,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1588 96),Z5868,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z7030 u64 64),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3359,(R Z7793 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R Z5200 u90 90),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R u4 Z1833 4),(R Z6326 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z7388,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3620⟩,⟨⟨Z1093,(R Z5362 u90 90),Z1093,Z1093⟩,⟨(R u103 Z2013 103),Z6610,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2885 u64 64),(R Z7486 u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3876⟩⟩,⟨⟨⟨Z228,Z4401,Z228,Z228⟩,⟨Z1394,Z5675,Z1394,Z1394⟩,⟨Z2313,Z6874,Z2313,Z2313⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7684 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z5082 u86 86) u90 90),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1645 96),Z6014,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2583,Z7224,Z2583,Z2583⟩,⟨Z3430,(R Z7839 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z952,Z5230,Z952,Z952⟩,⟨(R u53 Z1879 53),Z6366,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),(R (R Z7422 u64 64) u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3690⟩,⟨⟨Z1153,(R Z5413 u90 90),Z1153,Z1153⟩,⟨(R u48 Z2047 48),Z6662,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2910,Z7522,Z2910,Z2910⟩,(R (R Z4127 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4156 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1161,Z5423,Z1161,Z1161⟩,⟨(R u103 Z2060 103),Z6676,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2918 57),(R Z7538 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4413,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5683,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2321,(R Z6902 u80 80),Z2321,Z2321⟩,⟨(R Z3179 u64 64),Z7699,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z5088 u86 86),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 (R Z1656 u80 80) 96),Z6034,(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R Z2607 u122 122),Z7242,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3469,(R Z7847 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z964,Z5250,Z964,Z964⟩,⟨(R u117 Z1905 117),Z6386,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),(R Z7428 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4208,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1213 96),Z5479,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6726,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 Z2943 121),(R Z7596 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4616,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1499,Z5795,Z1499,Z1499⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6954,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R Z3235 u64 64),Z7736,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5129 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1743 106),(R Z6100 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2662,Z7284,Z2662,Z2662⟩,Z3539⟩,⟨⟨(R u68 Z999 68),Z5305,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1945,Z6478,Z1945,Z1945⟩,⟨(R u117 Z2782 117),(R Z7449 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4268 u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1303,Z5523,Z1303,Z1303⟩,⟨Z2220,(R Z6790 u80 80),Z2220,Z2220⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7640,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4695,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5831,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u48 Z2455 48),Z7005,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3325,(R Z7775 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z854 65),(R Z5179 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1802 103),Z6270,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2700 124),Z7333,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3586⟩,⟨⟨(R u117 Z1062 117),(R Z5334 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1973,Z6562,Z1973,Z1973⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7475 u80 80),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4365,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1375,Z5572,Z1375,Z1375⟩,⟨(R u48 Z2247 48),Z6844,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7672 u64 64),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z619,(R Z5061 u86 86),Z619,Z619⟩,⟨(R u79 Z1595 79),(R Z5970 u80 80),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7188 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3380,Z7818,Z3380,Z3380⟩⟩,⟨⟨Z922,Z5208,Z922,Z922⟩,⟨(R u68 Z1848 68),(R Z6336 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R Z7399 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3641⟩,⟨⟨Z1100,(R Z5391 u90 90),Z1100,Z1100⟩,⟨(R u103 Z2022 103),(R Z6628 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2898,Z7501,Z2898,Z2898⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4172 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1176,Z5429,Z1176,Z1176⟩,⟨(R Z2082 u112 112),(R Z6686 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2926 57),(R Z7563 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z304 u39 39),Z4484,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5696,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2347,Z6928,Z2347,Z2347⟩,⟨Z3183,(R Z7717 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),(R Z5096 u86 86),(R u78 (R u74 Z697 74) 78),(R u78 (R u74 Z697 74) 78)⟩,⟨(R u1 Z1663 1),Z6054,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u122 122),Z7254,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3486,(R Z7852 u64 64),Z3486,Z3486⟩⟩,⟨⟨Z969,Z5279,Z969,Z969⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6402,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2753,(R Z7432 u80 80),Z2753,Z2753⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4224,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1228 96),Z5484,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6760,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u57 Z2953 57),(R Z7604 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4628,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1509,Z5806,Z1509,Z1509⟩,⟨(R u48 Z2402 48),(R Z6970 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3260,(R Z7747 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z5136 u86 86),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u106 Z1752 106),Z6194,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2667,Z7290,Z2667,Z2667⟩,Z3550⟩,⟨⟨(R u68 Z1008 68),Z5312,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1950,Z6494,Z1950,Z1950⟩,⟨Z2806,(R Z7456 u80 80),Z2806,Z2806⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4300 u90 90),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1341,Z5528,Z1341,Z1341⟩,⟨Z2228,Z6802,Z2228,Z2228⟩,⟨(R u121 Z3039 121),Z7646,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z517,Z4708,Z517,Z517⟩,⟨(R u96 Z1580 96),Z5855,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u48 Z2461 48),Z7019,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3339,Z7783,Z3339,Z3339⟩⟩,⟨⟨Z873,(R Z5185 u86 86),Z873,Z873⟩,⟨Z1815,(R Z6298 u80 80),Z1815,Z1815⟩,⟨Z2705,(R Z7352 u64 64),Z2705,Z2705⟩,Z3594⟩,⟨⟨(R u117 Z1069 117),(R Z5339 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2004 103),Z6578,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7479 u80 80),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4376,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1387,Z5577,Z1387,Z1387⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6855 u64 64),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7676,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5069 u86 86),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1633 96),Z5986,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7198 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3386,(R Z7831 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z940,Z5216,Z940,Z940⟩,⟨(R u68 Z1857 68),(R (R Z6345 u64 64) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z7407 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3649⟩,⟨⟨Z1134,(R Z5396 u90 90),Z1134,Z1134⟩,⟨(R u103 Z2026 103),Z6646,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2902,Z7507,Z2902,Z2902⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4184 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1180,Z5448,Z1180,Z1180⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6698 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2935 121),Z7574,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4499,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1469,Z5701,Z1469,Z1469⟩,⟨Z2356,(R Z6934 u80 80),Z2356,Z2356⟩,⟨Z3208,Z7723,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z743 79),(R Z5103 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1706,Z6074,Z1706,Z1706⟩,⟨Z2635,(R Z7264 u64 64),Z2635,Z2635⟩,Z3498⟩,⟨⟨(R u4 Z978 4),Z5288,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1928,Z6418,Z1928,Z1928⟩,⟨(R u53 Z2757 53),(R Z7439 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4240,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),Z5497,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z6778 u64 64),Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R Z7622 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4647,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1530 96),Z5812,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u103 Z2438 103),Z6978,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u124 Z3295 124),Z7756,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z811,(R Z5161 u86 86),Z811,Z811⟩,⟨(R Z1787 u39 39),Z6222,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2690 u60 60),(R (R Z7306 u64 64) u80 80),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3570⟩,⟨⟨(R u68 Z1015 68),(R Z5321 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1962,Z6518,Z1962,Z1962⟩,⟨(R u53 Z2817 53),(R Z7464 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4311 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1358,Z5554,Z1358,Z1358⟩,⟨Z2235,Z6823,Z2235,Z2235⟩,⟨(R u124 Z3085 124),(R Z7651 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4719,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5862,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u48 Z2469 48),(R Z7026 u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3353,Z7788,Z3353,Z3353⟩⟩,⟨⟨Z887,(R Z5192 u86 86),Z887,Z887⟩,⟨(R u4 Z1827 4),(R Z6314 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2710 124),Z7383,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3606⟩,⟨⟨Z1087,(R Z5358 u90 90),Z1087,Z1087⟩,⟨(R u103 Z2010 103),(R Z6600 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2880 u64 64),(R Z7483 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4392,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1391,Z5583,Z1391,Z1391⟩,⟨Z2299,Z6869,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7680,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5076 u86 86) u90 90),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1639 96),Z6002,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2576,Z7212,Z2576,Z2576⟩,⟨Z3425,(R Z7836 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z947,Z5226,Z947,Z947⟩,⟨(R u68 Z1864 68),Z6354,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R Z7418 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3675⟩,⟨⟨Z1150,(R Z5408 u90 90),Z1150,Z1150⟩,⟨Z2030,Z6656,Z2030,Z2030⟩,⟨Z2907,Z7518,Z2907,Z2907⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4195,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1189,Z5473,Z1189,Z1189⟩,⟨(R u121 Z2123 121),(R Z6712 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2939 121),Z7586,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u103 Z323 103),Z4592,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1495,Z5790,Z1495,Z1495⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6941 u80 80),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3231,Z7728,Z3231,Z3231⟩⟩,⟨⟨(R u79 Z747 79),(R Z5110 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u42 42),Z6094,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2658,Z7279,Z2658,Z2658⟩,Z3530⟩,⟨⟨(R u4 Z986 4),Z5299,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,Z6450,Z1937,Z1937⟩,⟨(R u53 Z2762 53),(R Z7445 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4256 u90 90),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u121 Z1279 121),Z5502,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z6784 u80 80),Z2210,Z2210⟩,⟨(R u57 Z3015 57),(R Z7629 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4685,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1564,Z5826,Z1564,Z1564⟩,⟨(R u103 Z2444 103),Z6996,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z7762 u64 64),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5168 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1792 103),(R Z6232 u64 64),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2696,Z7322,Z2696,Z2696⟩,Z3581⟩,⟨⟨(R u53 Z1027 53),(R Z5326 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1968,Z6534,Z1968,Z1968⟩,⟨(R u117 Z2834 117),(R Z7469 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4352,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1369,Z5561,Z1369,Z1369⟩,⟨Z2239,(R Z6828 u64 64),Z2239,Z2239⟩,⟨(R u124 Z3095 124),Z7662,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4732,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5871,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R u48 Z2478 48) u64 64),Z7031,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3372,(R Z7795 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z5202 u90 90),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u4 Z1834 4),(R Z6328 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z7389,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3632⟩,⟨⟨Z1094,(R Z5382 u90 90),Z1094,Z1094⟩,⟨(R u103 Z2014 103),Z6614,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2891,(R (R Z7487 u64 64) u80 80),Z2891,Z2891⟩,Z3877⟩⟩,⟨⟨⟨(R Z249 u14 14),Z4403,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1397,Z5676,Z1397,Z1397⟩,⟨Z2316,Z6875,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7686 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z5083 u86 86) u90 90),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1647 96),Z6018,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2585,(R Z7226 u64 64),Z2585,Z2585⟩,⟨Z3441,(R Z7841 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z954,Z5231,Z954,Z954⟩,⟨(R u53 Z1888 53),Z6370,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),(R Z7423 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3718⟩,⟨⟨Z1154,(R Z5414 u90 90),Z1154,Z1154⟩,⟨(R u48 Z2050 48),Z6664,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2911,Z7526,Z2911,Z2911⟩,(R (R Z4128 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4167 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1163,Z5425,Z1163,Z1163⟩,⟨(R u103 Z2062 103),Z6678,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2920 57),(R Z7556 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z277 u66 66) u86 86),Z4416,(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨(R u96 Z1425 96),Z5685,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2342,Z6913,Z2342,Z2342⟩,⟨(R Z3180 u64 64),Z7701,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z688 78),(R Z5090 u86 86),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 (R Z1657 u80 80) 96),(R Z6042 u80 80),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R Z2608 u122 122),Z7244,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3470,Z7849,Z3470,Z3470⟩⟩,⟨⟨Z966,Z5256,Z966,Z966⟩,⟨(R u117 Z1907 117),Z6394,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),(R Z7429 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4219,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1216 96),Z5480,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2173 106),Z6727,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2944 121),Z7599,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4617,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1500,Z5802,Z1500,Z1500⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6958 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3237,Z7737,Z3237,Z3237⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z5130 u86 86),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u106 Z1746 106),(R Z6174 u80 80),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2663,(R Z7286 u64 64),Z2663,Z2663⟩,Z3540⟩,⟨⟨(R u68 Z1002 68),Z5306,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1946,Z6486,Z1946,Z1946⟩,⟨(R u117 Z2784 117),(R Z7450 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4284 u90 90),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1310,Z5524,Z1310,Z1310⟩,⟨Z2222,(R (R Z6792 u64 64) u80 80),Z2222,Z2222⟩,⟨(R u121 Z3036 121),Z7641,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z493,Z4696,Z493,Z493⟩,⟨(R (R Z1576 u15 15) u32 32),Z5833,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u48 Z2456 48),(R Z7008 u64 64),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3327,Z7779,Z3327,Z3327⟩⟩,⟨⟨Z859,(R Z5181 u86 86),Z859,Z859⟩,⟨(R u103 Z1803 103),Z6274,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2701 124),Z7339,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3589⟩,⟨⟨(R u117 Z1064 117),(R Z5335 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1974,(R Z6566 u64 64),Z1974,Z1974⟩,⟨(R u117 Z2845 117),(R Z7476 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4367,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1377,Z5573,Z1377,Z1377⟩,⟨(R u48 Z2249 48),(R Z6847 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7673,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5064 u86 86),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u79 Z1596 79),Z5974,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7190 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,(R Z7826 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z928,Z5210,Z928,Z928⟩,⟨(R u68 Z1851 68),(R Z6338 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),(R Z7400 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3642⟩,⟨⟨Z1101,(R Z5392 u90 90),Z1101,Z1101⟩,⟨(R u103 Z2023 103),Z6630,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2899,Z7502,Z2899,Z2899⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4173 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1177,Z5430,Z1177,Z1177⟩,⟨Z2083,(R Z6688 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2927 57),Z7567,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4491,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1447,Z5697,Z1447,Z1447⟩,⟨Z2348,(R Z6931 u64 64),Z2348,Z2348⟩,⟨(R Z3205 u122 122),Z7719,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u78 Z698 78),(R Z5097 u86 86),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u1 Z1677 1),Z6058,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2613,(R Z7256 u64 64),Z2613,Z2613⟩,Z3489⟩,⟨⟨Z970,Z5281,Z970,Z970⟩,⟨(R u117 Z1914 117),Z6406,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),(R (R Z7433 u64 64) u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4232,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1231 u86 86),Z5486,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6761,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2955 57),(R Z7611 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4632,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1518,Z5807,Z1518,Z1518⟩,⟨(R u48 Z2404 48),Z6972,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3261,(R Z7753 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z5137 u86 86),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u106 Z1755 106),Z6202,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2669,(R Z7301 u80 80),Z2669,Z2669⟩,Z3563⟩,⟨⟨(R u68 Z1010 68),(R Z5313 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1954,Z6498,Z1954,Z1954⟩,⟨(R u53 Z2807 53),(R Z7457 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4305 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1346,Z5530,Z1346,Z1346⟩,⟨Z2230,(R Z6805 u64 64),Z2230,Z2230⟩,⟨(R u121 Z3040 121),Z7647,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4713,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1581 96),Z5856,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u48 Z2463 48),(R Z7021 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3341,Z7784,Z3341,Z3341⟩⟩,⟨⟨Z875,(R Z5186 u86 86),Z875,Z875⟩,⟨Z1818,(R Z6302 u80 80),Z1818,Z1818⟩,⟨(R u124 Z2706 124),(R Z7361 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3595⟩,⟨⟨(R Z1070 u86 86),(R Z5354 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u103 Z2005 103),Z6582,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2859,(R Z7480 u80 80),Z2859,Z2859⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4387,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1388,Z5579,Z1388,Z1388⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6859,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3105,(R Z7677 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5071 u86 86),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 Z1634 96),Z5990,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7199 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3388,Z7833,Z3388,Z3388⟩⟩,⟨⟨Z941,Z5218,Z941,Z941⟩,⟨(R u68 Z1860 68),(R (R Z6346 u64 64) u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),(R (R Z7410 u64 64) u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3651⟩,⟨⟨Z1135,(R Z5404 u90 90),Z1135,Z1135⟩,⟨(R u103 Z2027 103),(R Z6650 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2904,Z7510,Z2904,Z2904⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4187 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1181,Z5449,Z1181,Z1181⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6700 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2936 121),Z7576,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u103 Z317 103),Z4505,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1471,Z5703,Z1471,Z1471⟩,⟨(R u48 Z2362 48),(R Z6936 u80 80),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3209 u122 122),Z7724,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5106 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨Z2636,Z7269,Z2636,Z2636⟩,Z3501⟩,⟨⟨(R u4 Z980 4),Z5290,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1929,Z6442,Z1929,Z1929⟩,⟨(R u53 Z2758 53),(R Z7440 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4248,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1248 57),Z5498,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R Z6779 u80 80),Z2204,Z2204⟩,⟨(R u57 Z3012 57),Z7623,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4648,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u78 Z1536 78),Z5813,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u79 Z2440 79),(R Z6981 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R Z7758 u64 64),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5163 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u39 39),Z6224,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2692 u60 60),Z7308,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3575⟩,⟨⟨(R u68 Z1016 68),(R Z5322 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,Z6526,Z1963,Z1963⟩,⟨(R u53 Z2819 53),(R Z7465 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4312 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1363,Z5555,Z1363,Z1363⟩,⟨Z2236,Z6824,Z2236,Z2236⟩,⟨(R u124 Z3086 124),Z7656,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4720,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1586 96),Z5864,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u48 Z2472 48),Z7027,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3355,(R Z7790 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z888,(R Z5194 u90 90),Z888,Z888⟩,⟨(R u4 Z1828 4),(R Z6318 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,Z7384,Z2715,Z2715⟩,Z3611⟩,⟨⟨Z1088,(R Z5359 u90 90),Z1088,Z1088⟩,⟨(R u103 Z2011 103),Z6602,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2881 u64 64),(R Z7484 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4397,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1392,Z5586,Z1392,Z1392⟩,⟨Z2304,Z6870,Z2304,Z2304⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7681 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5079 u86 86) u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1641 96),Z6006,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2581,(R Z7214 u64 64),Z2581,Z2581⟩,⟨Z3427,Z7837,Z3427,Z3427⟩⟩,⟨⟨Z948,Z5227,Z948,Z948⟩,⟨Z1865,Z6358,Z1865,Z1865⟩,⟨(R u117 Z2741 117),(R Z7419 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3677⟩,⟨⟨Z1151,(R Z5410 u90 90),Z1151,Z1151⟩,⟨(R u48 Z2044 48),Z6658,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2908,Z7520,Z2908,Z2908⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1192,Z5475,Z1192,Z1192⟩,⟨(R u121 Z2126 121),(R Z6716 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),(R Z7587 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4604,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1496,Z5791,Z1496,Z1496⟩,⟨(R u78 Z2383 78),(R Z6942 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3232 u64 64),(R Z7729 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5111 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1738 u42 42),(R Z6097 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2659,Z7280,Z2659,Z2659⟩,Z3531⟩,⟨⟨(R u4 Z987 4),Z5301,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1939,Z6454,Z1939,Z1939⟩,⟨(R u53 Z2763 53),(R Z7446 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4257 u90 90),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R Z1282 u73 73) u90 90),Z5504,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2212,(R Z6787 u80 80),Z2212,Z2212⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7631 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4688,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1566,Z5827,Z1566,Z1566⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6997,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨(R u96 Z3305 96),Z7763,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5170 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1796 103),(R Z6234 u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2697 124),Z7328,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3582⟩,⟨⟨(R u53 Z1032 53),(R Z5328 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1970,Z6538,Z1970,Z1970⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7471 u80 80),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3827⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z4355,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1370,Z5562,Z1370,Z1370⟩,⟨Z2240,Z6834,Z2240,Z2240⟩,⟨(R u124 Z3096 124),Z7665,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5057 u86 86) u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1590,Z5954,Z1590,Z1590⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z7033 u64 64),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3373,Z7805,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R Z5204 u90 90),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨(R u4 Z1836 4),(R Z6330 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z7392,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3633⟩,⟨⟨Z1097,(R Z5386 u90 90),Z1097,Z1097⟩,⟨(R u103 Z2016 103),Z6618,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2894,(R (R Z7488 u64 64) u80 80),Z2894,Z2894⟩,Z3878⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4404,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1415 u32 32),Z5678,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2318,(R Z6877 u64 64),Z2318,Z2318⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7687 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z5084 u86 86) u90 90),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u96 Z1650 96),Z6022,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2598,Z7233,Z2598,Z2598⟩,⟨Z3443,Z7843,Z3443,Z3443⟩⟩,⟨⟨Z956,Z5233,Z956,Z956⟩,⟨(R u53 Z1891 53),Z6374,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),(R Z7424 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3719⟩,⟨⟨Z1155,(R Z5417 u90 90),Z1155,Z1155⟩,⟨(R Z2053 u39 39),Z6666,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2914 57),Z7527,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4133 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4168 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1167,Z5426,Z1167,Z1167⟩,⟨(R u103 Z2066 103),Z6680,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2921 57),Z7561,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,Z4419,Z281,Z281⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5686,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2345,Z6914,Z2345,Z2345⟩,⟨(R Z3181 u64 64),Z7702,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R Z5093 u86 86),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z6046,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2609,(R Z7247 u64 64),Z2609,Z2609⟩,⟨Z3471,(R Z7850 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z967,Z5257,Z967,Z967⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6398 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2751 117),(R Z7430 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4220,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1217 96),Z5482,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z6730 u64 64),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7601,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z341 4),Z4619,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1505,Z5803,Z1505,Z1505⟩,⟨(R u78 Z2394 78),Z6961,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3258,Z7738,Z3258,Z3258⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z5132 u86 86),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u106 Z1749 106),Z6182,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2665,Z7287,Z2665,Z2665⟩,Z3543⟩,⟨⟨(R u68 Z1004 68),Z5308,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1948,(R Z6490 u64 64),Z1948,Z1948⟩,⟨(R u117 Z2785 117),(R (R Z7452 u64 64) u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4292 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1311 u10 10),Z5526,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2224,Z6798,Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z7642 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4704,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5834,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u48 Z2458 48),(R Z7015 u64 64),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3331,(R Z7781 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z864,(R Z5182 u86 86),Z864,Z864⟩,⟨Z1805,Z6286,Z1805,Z1805⟩,⟨(R u124 Z2703 124),(R Z7342 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3591⟩,⟨⟨(R u117 Z1065 117),(R Z5336 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1975,(R Z6568 u64 64),Z1975,Z1975⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7477 u80 80),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4368,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1381,Z5575,Z1381,Z1381⟩,⟨(R (R Z2266 u42 42) u60 60),Z6851,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7674,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5065 u86 86),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1597,Z5978,Z1597,Z1597⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7196 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,Z7827,Z3384,Z3384⟩⟩,⟨⟨Z935,Z5213,Z935,Z935⟩,⟨(R u68 Z1853 68),(R Z6340 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R Z7405 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3644⟩,⟨⟨Z1102,(R Z5393 u90 90),Z1102,Z1102⟩,⟨(R u103 Z2024 103),Z6634,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2900,Z7504,Z2900,Z2900⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4175 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1178,Z5445,Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z6692,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z7568,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z310,Z4492,Z310,Z310⟩,⟨Z1450,Z5698,Z1450,Z1450⟩,⟨(R u48 Z2350 48),(R Z6932 u80 80),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3206 u122 122),Z7720,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5100 u86 86),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u65 Z1689 65),Z6062,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z7259,Z2623,Z2623⟩,Z3491⟩,⟨⟨(R u4 Z973 4),Z5283,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),Z6410,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),(R Z7434 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4235,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,Z5487,Z1235,Z1235⟩,⟨Z2189,(R Z6763 u64 64),Z2189,Z2189⟩,⟨Z2999,Z7615,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z351 4),Z4636,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5809,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u48 Z2407 48),Z6976,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3263,Z7754,Z3263,Z3263⟩⟩,⟨⟨(R u79 Z757 79),(R Z5157 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1761 u66 66),Z6206,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2678,(R Z7302 u80 80),Z2678,Z2678⟩,Z3566⟩,⟨⟨(R u68 Z1012 68),(R Z5315 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,Z6502,Z1959,Z1959⟩,⟨(R u53 Z2808 53),(R Z7458 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4307 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1347,Z5531,Z1347,Z1347⟩,⟨Z2233,Z6806,Z2233,Z2233⟩,⟨(R u121 Z3041 121),Z7648,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4716,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5858,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u48 Z2465 48),Z7022,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3351,(R Z7786 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z882,(R Z5188 u86 86),Z882,Z882⟩,⟨(R u4 Z1822 4),(R Z6306 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2707 124),(R Z7369 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3596⟩,⟨⟨Z1081,(R Z5355 u90 90),Z1081,Z1081⟩,⟨(R u103 Z2007 103),Z6594,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2866,(R Z7481 u80 80),Z2866,Z2866⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4388,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1389,Z5580,Z1389,Z1389⟩,⟨Z2295,Z6860,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7678,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5072 u86 86),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u96 Z1636 96),Z5994,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2560,(R (R Z7201 u64 64) u80 80),Z2560,Z2560⟩,⟨Z3422,Z7834,Z3422,Z3422⟩⟩,⟨⟨Z944,Z5220,Z944,Z944⟩,⟨(R u68 Z1862 68),(R (R Z6348 u64 64) u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),(R Z7411 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3671⟩,⟨⟨Z1137,(R Z5406 u90 90),Z1137,Z1137⟩,⟨(R u103 Z2028 103),(R Z6652 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2905,(R Z7511 u64 64),Z2905,Z2905⟩,(R Z3910 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4188 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,Z5452,Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6708 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2937 121),(R Z7577 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z321 79),Z4508,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1472,Z5704,Z1472,Z1472⟩,⟨(R u106 Z2379 106),(R Z6937 u80 80),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3211,(R Z7726 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z745 79),(R Z5107 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1734 u42 42),Z6082,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2639,Z7275,Z2639,Z2639⟩,Z3503⟩,⟨⟨(R u4 Z982 4),Z5291,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1931,(R Z6446 u64 64),Z1931,Z1931⟩,⟨(R u53 Z2760 53),(R (R Z7443 u64 64) u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4251,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1274 121),Z5499,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R Z6781 u80 80),Z2207,Z2207⟩,⟨(R u57 Z3013 57),Z7624,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4676,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5816,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6991 u64 64),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨(R u96 Z3299 96),Z7759,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z833,(R Z5164 u86 86),Z833,Z833⟩,⟨Z1789,Z6226,Z1789,Z1789⟩,⟨Z2693,Z7315,Z2693,Z2693⟩,Z3577⟩,⟨⟨Z1018,(R Z5323 u90 90),Z1018,Z1018⟩,⟨Z1965,(R Z6530 u64 64),Z1965,Z1965⟩,⟨(R u53 Z2821 53),(R (R Z7467 u64 64) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4315,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1364,Z5557,Z1364,Z1364⟩,⟨Z2237,Z6825,Z2237,Z2237⟩,⟨(R u124 Z3087 124),(R Z7659 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4729,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5865,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R u48 Z2475 48) u64 64),Z7028,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3357,Z7791,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R Z5199 u90 90),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨(R u4 Z1831 4),(R Z6322 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R Z7387 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3613⟩,⟨⟨Z1090,(R Z5361 u90 90),Z1090,Z1090⟩,⟨(R u103 Z2012 103),Z6606,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2883 u64 64),(R (R Z7485 u64 64) u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3875⟩⟩,⟨⟨⟨Z225,Z4400,Z225,Z225⟩,⟨Z1393,Z5672,Z1393,Z1393⟩,⟨Z2310,Z6871,Z2310,Z2310⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7682,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z5080 u86 86) u90 90),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1643 96),Z6010,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2582,Z7221,Z2582,Z2582⟩,⟨Z3428,Z7838,Z3428,Z3428⟩⟩,⟨⟨Z950,Z5229,Z950,Z950⟩,⟨Z1871,Z6362,Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R Z7420 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3689⟩,⟨⟨Z1152,(R Z5411 u90 90),Z1152,Z1152⟩,⟨Z2046,Z6660,Z2046,Z2046⟩,⟨Z2909,(R Z7521 u64 64),Z2909,Z2909⟩,(R (R Z4125 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4199,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1203 u32 32),Z5476,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2164 106),Z6719,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),Z7588,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z334,Z4607,Z334,Z334⟩,⟨Z1497,Z5792,Z1497,Z1497⟩,⟨(R u78 Z2384 78),(R Z6943 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3233 u64 64),Z7730,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5113 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1739,(R Z6098 u64 64),Z1739,Z1739⟩,⟨Z2660,(R Z7282 u64 64),Z2660,Z2660⟩,Z3533⟩,⟨⟨(R u4 Z989 4),Z5302,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1942,Z6462,Z1942,Z1942⟩,⟨(R u117 Z2780 117),(R Z7447 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4259 u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1290,Z5505,Z1290,Z1290⟩,⟨Z2215,(R Z6788 u80 80),Z2215,Z2215⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7632 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4691,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1568,Z5828,Z1568,Z1568⟩,⟨(R u79 Z2446 79),(R Z7000 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u124 (R u96 Z3308 96) 124),(R Z7765 u64 64),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5171 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1797 103),Z6254,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2698,Z7329,Z2698,Z2698⟩,Z3583⟩,⟨⟨(R u53 Z1038 53),(R Z5331 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1971,Z6546,Z1971,Z1971⟩,⟨(R u117 Z2836 117),(R (R Z7473 u64 64) u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3828⟩⟩,⟨⟨⟨Z175,Z4356,Z175,Z175⟩,⟨Z1372,Z5564,Z1372,Z1372⟩,⟨Z2241,Z6835,Z2241,Z2241⟩,⟨(R u124 Z3097 124),(R Z7666 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z599,(R Z5058 u86 86),Z599,Z599⟩,⟨(R u79 Z1591 79),Z5962,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2507,(R Z7035 u64 64),Z2507,Z2507⟩,⟨Z3375,(R Z7811 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),(R Z5206 u90 90),(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨(R u4 Z1837 4),(R Z6332 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2727 53),(R Z7394 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3635⟩,⟨⟨Z1098,(R Z5388 u90 90),Z1098,Z1098⟩,⟨(R u103 Z2018 103),Z6622,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2895,Z7496,Z2895,Z2895⟩,Z3879⟩⟩,⟨⟨⟨(R Z254 u14 14),Z4407,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1418 u60 60),Z5679,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2319,Z6878,Z2319,Z2319⟩,⟨Z3158,Z7692,Z3158,Z3158⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z5086 u86 86) u90 90),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z6026 u64 64),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2599,Z7235,Z2599,Z2599⟩,⟨Z3445,Z7844,Z3445,Z3445⟩⟩,⟨⟨Z958,Z5234,Z958,Z958⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6378,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2747 117),(R Z7426 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3721⟩,⟨⟨Z1156,Z5419,Z1156,Z1156⟩,⟨(R u103 Z2057 103),(R Z6670 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2916 57),(R Z7530 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4141 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26200 ok26200)
