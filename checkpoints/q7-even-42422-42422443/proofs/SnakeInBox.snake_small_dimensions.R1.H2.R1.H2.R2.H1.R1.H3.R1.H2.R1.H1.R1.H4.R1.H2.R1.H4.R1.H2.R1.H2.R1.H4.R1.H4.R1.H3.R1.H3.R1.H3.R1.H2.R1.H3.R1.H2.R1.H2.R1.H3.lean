import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s22553 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 963864887183458348) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 1080958476891324460) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 6936669404126758780942) (lf 5973286981) (lf 5973286981)) (node (lf 8523735087) (lf 7010555471708161441828) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476770955) (lf 117653516222469) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 9372026953419035902006) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858267791) (lf 6936669407425293664276) (lf 114912858267791) (lf 114912858267791)) (node (lf 925793) (lf 8117540273311982485564) (lf 925793) (lf 925793))) (node (node (lf 83418980732527781374738436) (lf 95665833492508) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104465954168998) (lf 1080981566635507798) (lf 104465954168998) (lf 104465954168998)) (node (lf 48934106603545) (lf 6936669408524805292054) (lf 48934106603545) (lf 48934106603545)) (lf 3522871)) (node (node (lf 51129237020685) (lf 1144014369366392862) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823216705591) (lf 6936696424625011425292) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134568226422340206660) (lf 8117396139432208695322) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3359091))) (node (node (node (lf 1335443) (lf 95666438111278) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 1008901980485746734) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 7969714093854136991758) (lf 5302231115) (lf 5302231115)) (node (lf 7583965233) (lf 8117396146029278461990) (lf 7583965233) (lf 7583965233))) (node (node (lf 774698310208405636) (lf 117656670666838) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 1144016568390221882) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 7969714097152671875092) (lf 62128917192783) (lf 62128917192783)) (node (lf 3260685) (lf 8560280149878373056580) (lf 3260685) (lf 3260685))) (node (node (lf 7896026202252887867526) (lf 112156897542172) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178115550791936065562) (lf 1080990362728530022) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555767885) (lf 8117288050842128351254) (lf 53332555767885) (lf 53332555767885)) (lf 3457357)) (node (node (lf 34636696838159) (lf 123151745450014) (lf 34636696838159) (lf 34636696838159)) (node (lf 139650796011694) (lf 8117360102938608271372) (lf 139650796011694) (lf 139650796011694)) (node (lf 127558852591782) (lf 8117540254620284813338) (lf 127558852591782) (lf 127558852591782)) (lf 3383707))) (node (node (node (lf 581639) (lf 100064484294710) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1144016568389681204) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 7674638246268285353998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974899) (lf 8117423173124600873008) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 131950321729636) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 1144026463994871884) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906966728) (lf 7010555462912068419604) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3490077)) (node (node (lf 12416393367) (lf 117656066375708) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504349) (lf 5903624713299868942348) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114603727) (lf 8560136009401529499670) (lf 17114603727) (lf 17114603727)) (lf 3359063)) (node (node (lf 123156108083344) (lf 131948912345118) (lf 123156108083344) (lf 123156108083344)) (node (lf 11806195463340117327904) (lf 8117459182130410602508) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 909355) (lf 6936804522011184791584) (lf 909355) (lf 909355)) (lf 117653515763717))) (node (node (node (lf 1384581) (lf 1008918475777507404) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 9371783759039157452854) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 8117459183229922230286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1024123) (lf 8117540271112959230008) (lf 1024123) (lf 1024123))) (node (node (lf 11879456909) (lf 1144046255808168048) (lf 11879456909) (lf 11879456909)) (node (lf 11363464596172608782356) (lf 1144031961552699476) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12544182333624451366932) (lf 7969849205141493235732) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3457325)) (node (node (lf 18143888236557) (lf 837765192095219742) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548474) (lf 7010438364923710062604) (lf 1548474) (lf 1548474)) (node (lf 15101305049) (lf 7010483408616565243930) (lf 15101305049) (lf 15101305049)) (lf 3506533)) (node (node (lf 56628540153895) (lf 8264979109117012951084) (lf 56628540153895) (lf 56628540153895)) (node (lf 47834058006599) (lf 5682272792713718054926) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693645) (lf 7674701306558673305632) (lf 7315693645) (lf 7315693645)) (lf 8926167070)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958477495304236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 7527091332868290822190) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 7674539167076483022862) (lf 7047159881) (lf 7047159881)) (node (lf 16175194319) (lf 8560118002699601379364) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 8926298196) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 9371864826031473524794) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893198023) (lf 7969687075554907602964) (lf 13893198023) (lf 13893198023)) (node (lf 3514795) (lf 7969876249829001691198) (lf 3514795) (lf 3514795))) (node (node (lf 10201768068) (lf 123151745187868) (lf 10201768068) (lf 10201768068)) (node (lf 104465886920854) (lf 1144037459110953056) (lf 104465886920854) (lf 104465886920854)) (node (lf 12691792317210304249880) (lf 7674539171474529533974) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3440955)) (node (node (lf 85837127663781805736280076) (lf 102262903357470) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 34638307647519) (lf 7969714092754625363980) (lf 34638307647519) (lf 34638307647519)) (node (lf 13134568224772871192612) (lf 7969840201240773361690) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3252619))) (node (node (node (lf 1089541) (lf 1144009971924451374) (lf 1089541) (lf 1089541)) (node (lf 3959808043) (lf 8855446057362144362542) (lf 3959808043) (lf 3959808043)) (node (lf 13893198019) (lf 6936714440123032567822) (lf 13893198019) (lf 13893198019)) (node (lf 132507191877809) (lf 7674701309857208188966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 918828891648401540) (lf 1144031962157006934) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 112158508220492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461164236816) (lf 6936714443421567451156) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3244303) (lf 8560262142076933308496) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 113255335444508) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 882786899080019988) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057693) (lf 8117315072439892623382) (lf 68725987057693) (lf 68725987057693)) (lf 3440975)) (node (node (lf 10551816850382935736334) (lf 139646433132574) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516145) (lf 7010609501709550452748) (lf 516145) (lf 516145)) (node (lf 57731273498697) (lf 7010501426313609642016) (lf 57731273498697) (lf 57731273498697)) (lf 3506559))) (node (node (node (lf 1630343) (lf 100063880069125) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 1144027563506122804) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301387) (lf 7010609502809062080526) (lf 121510062301387) (lf 121510062301387)) (node (lf 13651140118577370775602) (lf 8117504237917893689392) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5435957263) (lf 139647037456484) (lf 5435957263) (lf 5435957263)) (node (lf 1080961229026328720) (lf 1144027563506171982) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855446076609906933904) (lf 6936804515414115024916) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3440927)) (node (node (lf 14563877013) (lf 123153624596508) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860061) (lf 6789068428839538032652) (lf 68723570860061) (lf 68723570860061)) (node (lf 139653010866382) (lf 8117423158830949711894) (lf 139653010866382) (lf 139653010866382)) (lf 3490135)) (node (node (lf 93469629776035) (lf 1144040757645852702) (lf 93469629776035) (lf 93469629776035)) (node (lf 13624729795) (lf 8117540246923703418892) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 7969822190140798730272) (lf 1958125) (lf 1958125)) (lf 131948911755269))) (node (node (node (lf 1646737) (lf 112159112527948) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 1008906378532257846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 5903633724897170210836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2089087) (lf 7969849227131725791292) (lf 2089087) (lf 2089087))) (node (node (lf 14027202705) (lf 3489906716) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 123153624596564) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 7969876226739257507860) (lf 48934106488855) (lf 48934106488855)) (lf 3506479)) (node (node (lf 33537051025429) (lf 95665833492510) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 6493947545257412608012) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 7969714100451206758426) (lf 15101272225) (lf 15101272225)) (lf 3424615)) (node (node (lf 127005875314855) (lf 8265069181109560524844) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023109831) (lf 6789077437138304417806) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315497005) (lf 7305793446681575456800) (lf 7315497005) (lf 7315497005)) (lf 131950321729566)))) (node (node (node (node (lf 1597573) (lf 1144008872412823596) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 8855274920576303972398) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 6125039686479826386958) (lf 15638012103) (lf 15638012103)) (node (lf 17114718415) (lf 7231979450987862016036) (lf 17114718415) (lf 17114718415))) (node (node (lf 42333143932939) (lf 9060712532) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403519221903) (lf 1144016568389894202) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 6125039689778361270292) (lf 13893165199) (lf 13893165199)) (node (lf 3211529) (lf 8117504245614475083838) (lf 3211529) (lf 3211529))) (node (node (lf 47832447049751) (lf 100063880069148) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511025036863824265240) (lf 1080987064193646688) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 6493974572352735019030) (lf 15101272265) (lf 15101272265)) (lf 3350935)) (node (node (lf 18144022454287) (lf 1008918473160097822) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911309487) (lf 6936714439023520940044) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798886) (lf 7674701303260138422298) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375485))) (node (node (node (lf 565253) (lf 131950321729588) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 1035923580129165358) (lf 12550774955) (lf 12550774955)) (node (lf 1663115) (lf 6789149494732342476814) (lf 1663115) (lf 1663115)) (node (lf 132506789224625) (lf 7674674293757002055728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 43433863667727) (lf 1035951068523839584) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719377) (lf 1008918475039309900) (lf 3288719377) (lf 3288719377)) (node (lf 132505178595473) (lf 7969732111551181389844) (lf 132505178595473) (lf 132505178595473)) (lf 3293461)) (node (node (lf 2214797333) (lf 113258019799068) (lf 2214797333) (lf 2214797333)) (node (lf 103366643761306) (lf 5682236762817187397644) (lf 103366643761306) (lf 103366643761306)) (node (lf 68725718491165) (lf 7010591492808599076886) (lf 68725718491165) (lf 68725718491165)) (lf 3211601)) (node (node (lf 2214830105) (lf 117656066375710) (lf 2214830105) (lf 2214830105)) (node (lf 499769) (lf 7969840193544191967244) (lf 499769) (lf 499769)) (node (lf 16175145191) (lf 7010510433512864399392) (lf 16175145191) (lf 16175145191)) (lf 8925724700))) (node (node (node (lf 79791760605869320014184452) (lf 918836587491065914) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 1080987063388209204) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301381) (lf 7231979438893234110478) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798679) (lf 7674692312553558081592) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 1144040757645852677) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 1008919574550937678) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 7010609506107596963860) (lf 5704933395) (lf 5704933395)) (lf 3211553)) (node (node (lf 7969822190145161576596) (lf 126452159528988) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094009373) (lf 7305577262904345001996) (lf 4094009373) (lf 4094009373)) (node (lf 53332555800609) (lf 7969930271034297679894) (lf 53332555800609) (lf 53332555800609)) (lf 3277145)) (node (node (lf 55528894341157) (lf 8264925065921484406828) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 6051198666989325418510) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958059) (lf 7231970441589584003104) (lf 1958059) (lf 1958059)) (lf 9060712476))) (node (node (node (lf 7379454317793767374980) (lf 1008919575289135182) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 963870384137617462) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551622) (lf 7305586274501646270484) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523849841) (lf 7969876248729490063420) (lf 8523849841) (lf 8523849841))) (node (node (lf 10134659219) (lf 8321744924) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 1144040757645852756) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713690646) (lf 7969930269934786052116) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3424565)) (node (node (lf 51131384569883) (lf 8321925150) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341883) (lf 7674539165976971395084) (lf 8523341883) (lf 8523341883)) (node (lf 123709890896033) (lf 8117306067439661121562) (lf 123709890896033) (lf 123709890896033)) (lf 3309929)) (node (node (lf 6715398561535624495238) (lf 1144008871808499756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489772093574) (lf 7305586271203111387150) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131957301805228) (lf 8117459193125526880288) (lf 131957301805228) (lf 131957301805228)) (lf 139646432690181)))) (node (node (node (node (lf 1597575) (lf 1008901983103090734) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 9371864819434403758126) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 7010483402019495477262) (lf 14564335817) (lf 14564335817)) (node (lf 1974385) (lf 8117360117232259432486) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 139647037456468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458746023) (lf 9371954898024021098554) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 7010483405318030360596) (lf 1712209) (lf 1712209)) (node (lf 3326217) (lf 8117504248913009967172) (lf 3326217) (lf 3326217))) (node (node (lf 118209782161559) (lf 1144016568389681180) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 1144040757645852772) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 7231844335302459260950) (lf 1810587) (lf 1810587)) (lf 3195205)) (node (node (lf 34636831121423) (lf 1008919572671741982) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015844192430) (lf 7010510422517748121612) (lf 105015844192430) (lf 105015844192430)) (node (lf 128108608413863) (lf 8117459189826991996954) (lf 128108608413863) (lf 128108608413863)) (lf 3473789))) (node (node (node (lf 1613957) (lf 139646903238708) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 100063880069172) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 6789194530728616263694) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919390896) (lf 7674692308155511570480) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 927820697673220230) (lf 123154228805728) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524526737) (lf 1035940072803582028) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085556881) (lf 7010510426915794632724) (lf 123709085556881) (lf 123709085556881)) (lf 3277079)) (node (node (lf 5972959257) (lf 126450682986524) (lf 5972959257) (lf 5972959257)) (node (lf 4094124077) (lf 7010402336126691033100) (lf 4094124077) (lf 4094124077)) (node (lf 1843407) (lf 7010609507207108591638) (lf 1843407) (lf 1843407)) (lf 3391829)) (node (node (lf 123156108083344) (lf 1080987063388209182) (lf 123156108083344) (lf 123156108083344)) (node (lf 3825606689) (lf 8117423153333391573004) (lf 3825606689) (lf 3825606689)) (node (lf 1080992019110232232) (lf 7010555469509138186272) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 112155286536197))) (node (node (node (lf 1384583) (lf 102263507877946) (lf 1384583) (lf 1384583)) (node (lf 130304007577741) (lf 131949717749812) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 8117423154432903200782) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908921) (lf 8117423177522647384120) (lf 1908921) (lf 1908921))) (node (node (lf 10805715087) (lf 131950321827952) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286613) (lf 9372026966613175435342) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972254741) (lf 7969840197942238478356) (lf 48933972254741) (lf 48933972254741)) (lf 3260711)) (node (node (lf 12550627475) (lf 139646433460252) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 8559955859918876213260) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288977) (lf 6125039693076896153626) (lf 6510288977) (lf 6510288977)) (lf 3375461)) (node (node (lf 94569074278532) (lf 94566321913900) (lf 94569074278532) (lf 94569074278532)) (node (lf 109964384813188) (lf 6936642382528994508814) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584194661) (lf 8117414157129253093408) (lf 7584194661) (lf 7584194661)) (lf 139647037456412))) (node (node (node (lf 1812062219) (lf 113258624155726) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 9371954895824997842998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300615) (lf 5903651739295679725588) (lf 114912858300615) (lf 114912858300615)) (node (lf 1040481) (lf 8117459208518689669180) (lf 1040481) (lf 1040481))) (node (node (lf 1220629) (lf 1008900880973791260) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 8855446079352376918102) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 8560280123490093989908) (lf 119311441649815) (lf 119311441649815)) (lf 3408183)) (node (node (lf 33537319477261) (lf 100061195714590) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228243487) (lf 6051252709085342334988) (lf 4228243487) (lf 4228243487)) (node (lf 843875) (lf 7010555466210603302938) (lf 843875) (lf 843875)) (lf 3506539)) (node (node (lf 3288670247) (lf 1008900882853265452) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 8559964868217642598414) (lf 5436416071) (lf 5436416071)) (node (lf 8523735143) (lf 8117540257918819696672) (lf 8523735143) (lf 8523735143)) (lf 819749699107340332))))) (node (node (node (node (node (lf 286731) (lf 1008900883457245228) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 9372026947921477763116) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 7010456380421731205134) (lf 7047028805) (lf 7047028805)) (node (lf 7449731119) (lf 8117360116132747804708) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 117656670355540) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155307) (lf 1144014369366966326) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040730831) (lf 7010456383720266088468) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 8560262131081817030716) (lf 3162371) (lf 3162371))) (node (node (lf 83572884127876) (lf 1144009971319816220) (lf 83572884127876) (lf 83572884127876)) (node (lf 104465954168982) (lf 9372026971011221946454) (lf 104465954168982) (lf 104465954168982)) (node (lf 103971162662587912732344344) (lf 7010456384819777716246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277113)) (node (node (lf 51131384569877) (lf 918836583665713182) (lf 51131384569877) (lf 51131384569877)) (node (lf 34638576082975) (lf 7010483400919983849484) (lf 34638576082975) (lf 34638576082975)) (node (lf 13134568226422340206628) (lf 7010609509406131847194) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3391859))) (node (node (node (lf 1597587) (lf 95666572329006) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 95665833803822) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 8117288046444081840142) (lf 13893214411) (lf 13893214411)) (node (lf 111225344864161882050265136) (lf 8560118003799113007142) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 918813498284261508) (lf 117656804884566) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 927853681746493516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 8117288049742616723476) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293453) (lf 8117504250012521594950) (lf 3293453) (lf 3293453))) (node (node (lf 963870386017198214) (lf 1035940071326973980) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105016045559979) (lf 9372026979807314968678) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725987057749) (lf 8560009908611962896406) (lf 68725987057749) (lf 68725987057749)) (lf 3490125)) (node (node (lf 10551816850933027127318) (lf 6711574558) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 516157) (lf 8560081960708442816524) (lf 516157) (lf 516157)) (node (lf 130857387475110) (lf 8560280126788628873242) (lf 130857387475110) (lf 130857387475110)) (lf 3408255))) (node (node (node (lf 1171591) (lf 1008906381015384118) (lf 1171591) (lf 1171591)) (node (lf 24741897609229) (lf 112158508154932) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 8117360104038119899150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811091) (lf 7674728336952530599984) (lf 811091) (lf 811091))) (node (node (lf 1140973581) (lf 8322318341) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833297) (lf 1008919572671791182) (lf 132503030833297) (lf 132503030833297)) (node (lf 8265082710607389065360) (lf 7674638249566820237332) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3522845)) (node (node (lf 14563877015) (lf 1144031961552699420) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 6051198665889813790732) (lf 68723570860085) (lf 68723570860085)) (node (lf 1761487) (lf 7231979443291280621590) (lf 1761487) (lf 1761487)) (lf 3408215)) (node (node (lf 2617548835) (lf 8322318366) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 7969930265536739541004) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 7010591498306157215776) (lf 811051) (lf 811051)) (lf 123154228576284))) (node (node (node (lf 1646725) (lf 112159112331340) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 8265060179407863906358) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 8117504219226196017166) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1040507) (lf 7231979464182001549372) (lf 1040507) (lf 1040507))) (node (node (lf 14026940557) (lf 139646433460229) (lf 14026940557) (lf 14026940557)) (node (lf 11363446580124630417428) (lf 123152013983828) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12544200348022960848916) (lf 8117423157731438084116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3522861)) (node (node (lf 33537319477275) (lf 918829986595848222) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685099180) (lf 8117243009348296425484) (lf 12685099180) (lf 12685099180)) (node (lf 15101305041) (lf 7231844337501482516506) (lf 15101305041) (lf 15101305041)) (lf 3539301)) (node (node (lf 56628540203047) (lf 837764097012875308) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834057990211) (lf 5903633721598635327502) (lf 47834057990211) (lf 47834057990211)) (node (lf 7315693613) (lf 7969849211738563002400) (lf 7315693613) (lf 7315693613)) (lf 123154362794014)))) (node (node (node (node (lf 1138821) (lf 94566321848325) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 819750798014988334) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 7969687072256372719630) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 7010609514903689986084) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 131948912214021) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221927) (lf 8265069188806141919290) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 8117261028144852451348) (lf 113813078204559) (lf 113813078204559)) (node (lf 3547567) (lf 8117450202418946539582) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 8321925148) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8855473106447699329120) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 7969687076654419230742) (lf 15101272279) (lf 15101272279)) (lf 3473723)) (node (node (lf 85837127663780156267462668) (lf 1144016568389681182) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216672815) (lf 8117288045344570212364) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 8117414153830718210074) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 106501) (lf 102263641554996) (lf 106501) (lf 106501)) (node (lf 3154468875) (lf 1008901982364893230) (lf 3154468875) (lf 3154468875)) (node (lf 1695947) (lf 7010501416418004992014) (lf 1695947) (lf 1695947)) (node (lf 132507057856721) (lf 8117423167627042734118) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1171471) (lf 123154228609120) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1144026463994544204) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 7010501419716539875348) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195157) (lf 8560280156475442823248) (lf 3195157) (lf 3195157))) (node (node (lf 2214797335) (lf 1008919572671741980) (lf 2214797335) (lf 2214797335)) (node (lf 104466222637226) (lf 1044916485665652756) (lf 104466222637226) (lf 104466222637226)) (node (lf 68725718556749) (lf 7010555464011580047382) (lf 68725718556749) (lf 68725718556749)) (lf 3457359)) (node (node (lf 2214846493) (lf 1008923970718318622) (lf 2214846493) (lf 2214846493)) (node (lf 516129) (lf 7231970430594467725324) (lf 516129) (lf 516129)) (node (lf 57731273498665) (lf 7231862355198526914592) (lf 57731273498665) (lf 57731273498665)) (lf 3539327))) (node (node (node (lf 598033) (lf 100064484622390) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 123151745450036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 7674692289463813898254) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 8117540266714912718896) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 126452159528965) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026295952) (lf 963883578277150798) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609772716176) (lf 7231952420594004721684) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3473695)) (node (node (lf 12416458905) (lf 1144037459110920220) (lf 12416458905) (lf 12416458905)) (node (lf 4094074925) (lf 6936642381429482881036) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 8560145016600784257046) (lf 1843297) (lf 1843297)) (lf 3178841)) (node (node (lf 1351717) (lf 131949717749790) (lf 1351717) (lf 1351717)) (node (lf 111063963566275) (lf 5534689832924518449166) (lf 111063963566275) (lf 111063963566275)) (node (lf 1941707) (lf 8117396142730743578656) (lf 1941707) (lf 1941707)) (lf 8321728517))) (node (node (node (lf 1384601) (lf 1144026464464650316) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 100063880314934) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 6493929535256949604372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 14093884496544902529086) (lf 8117423179721670639676) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675923) (lf 100059182252060) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 1144037459110920276) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788998) (lf 8117450179329202356244) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3522863)) (node (node (lf 51129237069845) (lf 1144009971319816222) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341815) (lf 6789095450437302304780) (lf 4228341815) (lf 4228341815)) (node (lf 15101206689) (lf 8117288053041151606810) (lf 15101206689) (lf 15101206689)) (lf 3457383)) (node (node (lf 100617059360931) (lf 9371873825534146887724) (lf 100617059360931) (lf 100617059360931)) (node (lf 7896134315035445444742) (lf 6936651389728249266190) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175177933) (lf 7674728328156437577760) (lf 16175177933) (lf 16175177933)) (lf 8321744901)))) (node (node (node (node (lf 1138823) (lf 819750798618968110) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 837765196524503086) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 6493974567954688507918) (lf 14027399365) (lf 14027399365)) (node (lf 17114718383) (lf 8560172045895129923620) (lf 17114718383) (lf 17114718383))) (node (node (lf 24740957921293) (lf 139646433132549) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105904807) (lf 8265105217603160948794) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532684431) (lf 6493974571253223391252) (lf 131405532684431) (lf 131405532684431)) (node (lf 3227913) (lf 8117540274411494113342) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 1144014369366392860) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639145) (lf 9372026976508780085344) (lf 12416639145) (lf 12416639145)) (node (lf 15101272217) (lf 6789122477532624715798) (lf 15101272217) (lf 15101272217)) (lf 3375425)) (node (node (lf 34636831121435) (lf 1080976068271767582) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551866551) (lf 7010501415318493364236) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563297027211302) (lf 7969849208440028119066) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391869))) (node (node (node (lf 1155205) (lf 8321925125) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 1080959576402952238) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 7010510423617259749390) (lf 1679437) (lf 1679437)) (node (lf 1085498367919587536) (lf 7969822198936891752496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 81604190059559036492267526) (lf 1035951068658057312) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583703087) (lf 9371954907919625748556) (lf 7583703087) (lf 7583703087)) (node (lf 123709085556937) (lf 8560027921910960783380) (lf 123709085556937) (lf 123709085556937)) (lf 3326229)) (node (node (lf 3825410069) (lf 1144027563506122780) (lf 3825410069) (lf 3825410069)) (node (lf 104466155389082) (lf 5903597691702104670220) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305037) (lf 7674674279463350894614) (lf 15101305037) (lf 15101305037)) (lf 3244369)) (node (node (lf 6509830173) (lf 1144031961552699422) (lf 6509830173) (lf 6509830173)) (node (lf 4094042145) (lf 8117414146134136815628) (lf 4094042145) (lf 4094042145)) (node (lf 132506789404873) (lf 7674593220167616217120) (lf 132506789404873) (lf 132506789404873)) (lf 95666437472284))) (node (node (node (lf 1106053) (lf 102263507550266) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 123153624596532) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 7305766415188206534670) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 8117414170323392626744) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 1144040758115811430) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 9371954909019137376334) (lf 3959873587) (lf 3959873587)) (node (lf 51132995625029) (lf 7231970434992514236436) (lf 51132995625029) (lf 51132995625029)) (lf 3244321)) (node (node (lf 1269787) (lf 1144040757645852700) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 7674512144379207122956) (lf 8389107757) (lf 8389107757)) (node (lf 6510321745) (lf 8117504223624242528278) (lf 6510321745) (lf 6510321745)) (lf 3342681)) (node (node (lf 88253503491431971867082756) (lf 783720901484331052) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 6124985643284297842702) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1663147) (lf 7305757417884556427296) (lf 1663147) (lf 1663147)) (lf 139646432673797))) (node (node (node (lf 1006739467) (lf 113258623959118) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 1008906378800791606) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551566) (lf 7674521155976508391444) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1040509) (lf 8117450201319434911804) (lf 1040509) (lf 1040509))) (node (node (lf 10403094675) (lf 139646432690204) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 131949717749844) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 8117504222524730900500) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3473717)) (node (node (lf 18143888187405) (lf 139646432870430) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228309039) (lf 7969687071156861091852) (lf 4228309039) (lf 4228309039)) (node (lf 123709622460577) (lf 6789149501329412243482) (lf 123709622460577) (lf 123709622460577)) (lf 3359083)) (node (node (lf 8486285992611741450374) (lf 8265105209906579554348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 7674521152677973508110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 7969930276531855818784) (lf 1957999) (lf 1957999)) (lf 139646903238686)))) (node (node (node (node (lf 1204363) (lf 95666437914670) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 927837186387722286) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 7231844330904412749838) (lf 15638077641) (lf 15638077641)) (node (lf 7584161873) (lf 7010591501604692099110) (lf 7584161873) (lf 7584161873))) (node (node (lf 81000833945388945089052676) (lf 1008923973201428566) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 1144016568390025274) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 7231844334202947633172) (lf 53331750412365) (lf 53331750412365)) (node (lf 3178765) (lf 8560226106682844512324) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 927853678659469340) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550665770) (lf 131949717749860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1663131) (lf 7305631311597431685142) (lf 1663131) (lf 1663131)) (lf 3342661)) (node (node (lf 17044242358287) (lf 113256409186334) (lf 17044242358287) (lf 17044242358287)) (node (lf 1144019321196298414) (lf 6936768482219049484300) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 131407143297191) (lf 7969930273233320935450) (lf 131407143297191) (lf 131407143297191)) (lf 3506557))) (node (node (node (lf 122887) (lf 139647037456436) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 1144014369366392884) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140365) (lf 6936768483318561112078) (lf 51132727140365) (lf 51132727140365)) (node (lf 1085498367650955440) (lf 8117414165925346115632) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7600842263877932630150) (lf 123154363023456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849709) (lf 9371981929517390020684) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579089) (lf 8117315071340380995604) (lf 132505178579089) (lf 132505178579089)) (lf 3326231)) (node (node (lf 5973155865) (lf 8322187292) (lf 5973155865) (lf 5973155865)) (node (lf 4094124061) (lf 7674485122781442850828) (lf 4094124061) (lf 4094124061)) (node (lf 2089185) (lf 7674692293861860409366) (lf 2089185) (lf 2089185)) (lf 3424597)) (node (node (lf 15033704600) (lf 123153624596510) (lf 15033704600) (lf 15033704600)) (node (lf 466993) (lf 8560145011103226118156) (lf 466993) (lf 466993)) (node (lf 893027) (lf 7674638256163890004000) (lf 893027) (lf 893027)) (lf 113254932381701))) (node (node (node (lf 1646727) (lf 102263642095674) (lf 1646727) (lf 1646727)) (node (lf 103915460010125) (lf 1144046255204073524) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 8560145012202737745934) (lf 121509793800333) (lf 121509793800333)) (node (lf 1777849) (lf 7305793459875714990136) (lf 1777849) (lf 1777849))) (node (node (lf 11879456911) (lf 131950456045680) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 1144027563506499662) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 8117414150532183326740) (lf 51132995510293) (lf 51132995510293)) (lf 3309863)) (node (node (lf 12550627467) (lf 837764092583575582) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 5682272791614206427148) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287299617) (lf 6493974574551758274586) (lf 53332287299617) (lf 53332287299617)) (lf 3391845)) (node (node (lf 94569275629700) (lf 8264961094718503436332) (lf 94569275629700) (lf 94569275629700)) (node (lf 112163408068740) (lf 7010429358823966933006) (lf 112163408068740) (lf 112163408068740)) (node (lf 8389533805) (lf 8560136014899087638560) (lf 8389533805) (lf 8389533805)) (lf 94566925828126))) (node (node (node (lf 5033385995) (lf 113258758373454) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 100063880446006) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448523) (lf 6125012668180596998164) (lf 14027448523) (lf 14027448523)) (node (lf 8389533793) (lf 7969930291925018607676) (lf 8389533793) (lf 8389533793))) (node (node (lf 46732801155093) (lf 94566321848348) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 1008923972597448790) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761685827734) (lf 5903651740395191353366) (lf 118761685827734) (lf 118761685827734)) (lf 3424567)) (node (node (lf 51129505521677) (lf 1008906378532012062) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341871) (lf 6125039685380314759180) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 7674638252865355120666) (lf 59930430971941) (lf 59930430971941)) (lf 3285391)) (node (node (lf 3825541159) (lf 9371954890327439704108) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 5903651735997144842254) (lf 5973286983) (lf 5973286983)) (node (lf 7449927759) (lf 8560280130087163756576) (lf 7449927759) (lf 7449927759)) (lf 837764097616855084))))) (node (node (node (node (node (lf 286739) (lf 94566926286892) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 1144008871808827436) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 7231817309306648477710) (lf 5973352521) (lf 5973352521)) (node (lf 16175194343) (lf 6936804524210208047140) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403045515) (lf 123154362794068) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 8265060181606887161914) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448463) (lf 7231817312605183361044) (lf 14027448463) (lf 14027448463)) (node (lf 3416479) (lf 8560280145480326545468) (lf 3416479) (lf 3416479))) (node (node (lf 83572884127876) (lf 102258474123292) (lf 83572884127876) (lf 83572884127876)) (node (lf 101167352037526) (lf 1144031961553010774) (lf 101167352037526) (lf 101167352037526)) (node (lf 12691760790363645214744) (lf 7231817313704694988822) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3359035)) (node (node (lf 51131384569869) (lf 1008908577555300382) (lf 51131384569869) (lf 51131384569869)) (node (lf 69823216705583) (lf 7305631306099873546252) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598382910851810972958756) (lf 7305757414586021543962) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3424627))) (node (node (node (lf 1597603) (lf 1144009971790233646) (lf 1597603) (lf 1597603)) (node (lf 3020251147) (lf 1144009971320127534) (lf 3020251147) (lf 3020251147)) (node (lf 13758980291) (lf 8560009904213916385294) (lf 13758980291) (lf 13758980291)) (node (lf 132507192074449) (lf 7231970444888118886438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7527046280383705464964) (lf 1144031961552699397) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 9371873843126332932172) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553310987325458780586000) (lf 8560009907512451268628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326221) (lf 8560280150977884684358) (lf 3326221) (lf 3326221))) (node (node (lf 963870385950048390) (lf 112158508154908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105016045559963) (lf 1144040757646032998) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555767837) (lf 6789140491931134230550) (lf 53332555767837) (lf 53332555767837)) (lf 3359055)) (node (node (lf 10551816850933027127310) (lf 131948912214046) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228325425) (lf 6936804511016068513804) (lf 4228325425) (lf 4228325425)) (node (lf 1908841) (lf 6789140497428692369440) (lf 1908841) (lf 1908841)) (lf 3441023))) (node (node (node (lf 1237127) (lf 1008906381149601846) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1144026463994478644) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 6936804512115580141582) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 8117450194722365145136) (lf 811059) (lf 811059))) (node (node (lf 2214731791) (lf 8926494820) (lf 2214731791) (lf 2214731791)) (node (lf 797232803100295312) (lf 1035941170838667342) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8855378520966094717072) (lf 8117360107336654782484) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3359007)) (node (node (lf 10805780629) (lf 123152013983772) (lf 10805780629) (lf 10805780629)) (node (lf 33539064438813) (lf 6124985642184786214924) (lf 33539064438813) (lf 33539064438813)) (node (lf 2089175) (lf 7674701301061115166742) (lf 2089175) (lf 2089175)) (lf 3424599)) (node (node (lf 11208532131) (lf 139646433263646) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 8117504218126684389388) (lf 13356277955) (lf 13356277955)) (node (lf 614443) (lf 7231952427191074488352) (lf 614443) (lf 614443)) (lf 123154362794012))) (node (node (node (lf 1253521) (lf 1080976069681348684) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 918834387863830582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 8117540248023215046670) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007675) (lf 7305766440476973973564) (lf 1007675) (lf 1007675))) (node (node (lf 11879587985) (lf 139646903238780) (lf 11879587985) (lf 11879587985)) (node (lf 11363464594523139899412) (lf 1035951066443415636) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12544200349672429617172) (lf 8560145015501272629268) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3408175)) (node (node (lf 51129505521691) (lf 1008901980485435422) (lf 51129505521691) (lf 51129505521691)) (node (lf 12685099180) (lf 5903651734897633214476) (lf 12685099180) (lf 12685099180)) (node (lf 15101304993) (lf 7305631313796454940698) (lf 15101304993) (lf 15101304993)) (lf 3359079)) (node (node (lf 88858040197222780681601030) (lf 9371783753541599313964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 6124994650483552600078) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501005) (lf 8117423164328507850784) (lf 8389501005) (lf 8389501005)) (lf 8926298142)))) (node (node (node (node (lf 1204357) (lf 94566926483500) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 9371765740242601426990) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 8117261024846317568014) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 7969840206738331500580) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624369291) (lf 8322187269) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 1008908577555513402) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893197967) (lf 8559982885914686996500) (lf 13893197967) (lf 13893197967)) (node (lf 3383707) (lf 7969885257028256448574) (lf 3383707) (lf 3383707))) (node (node (lf 47830836387863) (lf 139646432870428) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 1035951067919859808) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 8117261029244364079126) (lf 14564384969) (lf 14564384969)) (lf 3506491)) (node (node (lf 85837127663781805736230924) (lf 112155823800350) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 69823216672799) (lf 8560009903114404757516) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731273252903) (lf 8560136011600552755226) (lf 57731273252903) (lf 57731273252903)) (lf 3187075))) (node (node (node (lf 172037) (lf 123154228576308) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 9371954891426951331886) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 7674584203072756809742) (lf 13893197963) (lf 13893197963)) (node (lf 132507057856689) (lf 6936804530807277813808) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 43432789811215) (lf 123154362826848) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719405) (lf 963882478765523020) (lf 3288719405) (lf 3288719405)) (node (lf 132505178595533) (lf 7231862348601457147924) (lf 132505178595533) (lf 132505178595533)) (lf 3227925)) (node (node (lf 3825410071) (lf 1035941170838618140) (lf 3825410071) (lf 3825410071)) (node (lf 104466222637210) (lf 972881979761164350) (lf 104466222637210) (lf 104466222637210)) (node (lf 51132995575837) (lf 8117360108436166410262) (lf 51132995575837) (lf 51132995575837)) (lf 3490127)) (node (node (lf 53328528793629) (lf 117654455762974) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094107697) (lf 7305757406889440149516) (lf 4094107697) (lf 4094107697)) (node (lf 13282160193960348811304) (lf 6789149504627947126816) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 9060712453))) (node (node (node (lf 598041) (lf 100064618840118) (lf 598041) (lf 598041)) (node (lf 103915728511147) (lf 8322187316) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 7969840194643703595022) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 8560280138883256778800) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 126452763689062) (lf 3288473613) (lf 3288473613)) (node (lf 1080961228892078224) (lf 9371909873022863589454) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5839167571) (lf 7969822183543728963604) (lf 5839167571) (lf 5839167571)) (lf 3490079)) (node (node (lf 14563942553) (lf 8322318364) (lf 14563942553) (lf 14563942553)) (node (lf 4094074909) (lf 7010429357724455305228) (lf 4094074909) (lf 4094074909)) (node (lf 53332555800657) (lf 7305793441184017317910) (lf 53332555800657) (lf 53332555800657)) (lf 3211609)) (node (node (lf 55528894275619) (lf 1144046255204073502) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 5682263785514463297550) (lf 1613893) (lf 1613893)) (node (lf 1941675) (lf 8560118000500578123808) (lf 1941675) (lf 1941675)) (lf 8926494748))) (node (node (node (lf 1646745) (lf 1144026464598868044) (lf 1646745) (lf 1646745)) (node (lf 34637904994347) (lf 1144014369366638646) (lf 34637904994347) (lf 34637904994347)) (node (lf 1695823) (lf 6936651393026784149524) (lf 1695823) (lf 1695823)) (node (lf 17114718399) (lf 8560145037491505184828) (lf 17114718399) (lf 17114718399))) (node (node (lf 1812111379) (lf 102258473943068) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 139646433263700) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788950) (lf 8560172037099036901396) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3309873)) (node (node (lf 33537051025421) (lf 112155286732830) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 6936669403027247153164) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961617) (lf 8560009910810986151962) (lf 123709890961617) (lf 123709890961617)) (lf 3506535)) (node (node (lf 127005875298467) (lf 1008900880974118956) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 7010438366023221690382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 7969876233336327274528) (lf 16175177901) (lf 16175177901)) (lf 8926494750)))) (node (node (node (node (lf 1204359) (lf 918829990421299246) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 9371783754641110941742) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 6789122473134578204686) (lf 14564270277) (lf 14564270277)) (node (lf 16040714415) (lf 8117459195324550135844) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143965709) (lf 139646903238740) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105904783) (lf 8855446063959214129210) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040714383) (lf 6789122476433113088020) (lf 16040714383) (lf 16040714383)) (node (lf 3260681) (lf 8117459212916736180292) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 1008908577555300380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639129) (lf 1144037459111149664) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905540248) (lf 6936696430122569564182) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522881)) (node (node (lf 18144022421519) (lf 112158508154910) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551866543) (lf 7231862344203410636812) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777095) (lf 8117423161029972967450) (lf 131407277777095) (lf 131407277777095)) (lf 3416479))) (node (node (node (lf 1220741) (lf 8926494772) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 9372026949020989390894) (lf 11745452195) (lf 11745452195)) (node (lf 51132458688581) (lf 7305658328797149446158) (lf 51132458688581) (lf 51132458688581)) (node (lf 1085498367919587504) (lf 8117396151526836600880) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 81605370651179753903570950) (lf 1080987064797626464) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703085) (lf 112158508351564) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579145) (lf 6789149498030877360148) (lf 132505178579145) (lf 132505178579145)) (lf 3162391)) (node (node (lf 5972893717) (lf 117653516222492) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 6789041407241773760524) (lf 1548349) (lf 1548349)) (node (lf 15034196172) (lf 7969822184643240591382) (lf 15034196172) (lf 15034196172)) (lf 3342673)) (node (node (lf 87046200935750735069642768) (lf 123152013983774) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 499761) (lf 8560136003903971360780) (lf 499761) (lf 499761)) (node (lf 16175145161) (lf 6789194540624220913696) (lf 16175145161) (lf 16175145161)) (lf 3489890309))) (node (node (node (lf 1187975) (lf 1008908580038639674) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 1144037459110920244) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960662733) (lf 7674701296663068655630) (lf 130306960662733) (lf 130306960662733)) (node (lf 7986667575) (lf 8560136028093227171896) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 1144040758250029158) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 1144027563506303054) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133264076869) (lf 7305757411287486660628) (lf 51133264076869) (lf 51133264076869)) (lf 3309861)) (node (node (lf 17044376608779) (lf 131949717749788) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107741) (lf 7969660049559096819724) (lf 8389107741) (lf 8389107741)) (node (lf 53332555735073) (lf 8560280124589605617686) (lf 53332555735073) (lf 53332555735073)) (lf 3318163)) (node (node (lf 774711505958748292) (lf 1008900880973856812) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115941660810297348) (lf 6493920524759159963662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130857723052202) (lf 7674692299359418548256) (lf 130857723052202) (lf 130857723052202)) (lf 139646903238684))) (node (node (node (lf 1812045835) (lf 1080977169192976462) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 8855446061760190873654) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758518798) (lf 7969669061156398088212) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523751521) (lf 8560172059089269456956) (lf 8523751521) (lf 8523751521))) (node (node (lf 10403111059) (lf 94561490010140) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 1144046255204073556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384967) (lf 8560226080294565445652) (lf 14564384967) (lf 14564384967)) (lf 3522869)) (node (node (lf 33537319477269) (lf 837769590141796382) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228309023) (lf 8117261023746805940236) (lf 4228309023) (lf 4228309023)) (node (lf 1013430876934635680) (lf 7010510430214329516058) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3391851)) (node (node (lf 8486322021408760414342) (lf 9371909854331165917228) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 7969669057857863204878) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 8117504229121800667168) (lf 7584211047) (lf 7584211047)) (lf 139647037456414)))) (node (node (node (node (lf 1335435) (lf 1080959577006932014) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 927837187461464110) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 7305631307199385174030) (lf 15638143177) (lf 15638143177)) (node (lf 7584161841) (lf 7231952430489609371686) (lf 7584161841) (lf 7584161841))) (node (node (lf 81000834017446539126980612) (lf 117656670470230) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 1080966173472718906) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 7305631310497920057364) (lf 62127843434573) (lf 62127843434573)) (node (lf 3195149) (lf 8117540277710028996676) (lf 3195149) (lf 3195149))) (node (node (lf 819738705199775878) (lf 963882476215304220) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124558541550665754) (lf 1144046255204073572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14765605018) (lf 7674566193072293806102) (lf 14765605018) (lf 14765605018)) (lf 3375437)) (node (node (lf 34636696870935) (lf 113258019799070) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650796044470) (lf 7231916387398939181068) (lf 139650796044470) (lf 139650796044470)) (node (lf 130857454854342) (lf 8117504225823265783834) (lf 130857454854342) (lf 130857454854342)) (lf 3539325))) (node (node (node (lf 188423) (lf 918834388467810358) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 1008908577555300404) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 7010555459613533536270) (lf 51132458639373) (lf 51132458639373)) (node (lf 1085497268139327664) (lf 8560136023695180660784) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 927837190414786694) (lf 1144037459580928096) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030849705) (lf 1080976069077368908) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353737) (lf 6789194534027151147028) (lf 132506252353737) (lf 132506252353737)) (lf 3391773)) (node (node (lf 10268893333) (lf 139646433132572) (lf 10268893333) (lf 10268893333)) (node (lf 8389107771) (lf 8117206980551277395980) (lf 8389107771) (lf 8389107771)) (node (lf 15101255887) (lf 7969840199041750106134) (lf 15101255887) (lf 15101255887)) (lf 3473749)) (node (node (lf 15033704592) (lf 1144037459110920222) (lf 15033704592) (lf 15033704592)) (node (lf 466977) (lf 7305793435686459179020) (lf 466977) (lf 466977)) (node (lf 893003) (lf 8117360113933724549152) (lf 893003) (lf 893003)) (lf 5637373957))) (node (node (node (lf 1187973) (lf 1144016568860000314) (lf 1187973) (lf 1187973)) (node (lf 130304812884109) (lf 139646433460276) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 7674728318260832927758) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638143161) (lf 7969876246530466807864) (lf 15638143161) (lf 15638143161))) (node (node (lf 14026940559) (lf 1144046255673950320) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 1008923970718318676) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544200349672429731908) (lf 8560136008302017871892) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3375405)) (node (node (lf 102264984453258) (lf 1008900880973791262) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570745373) (lf 5903633720499123699724) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510288929) (lf 6789122479731647971354) (lf 6510288929) (lf 6510288929)) (lf 3424613)) (node (node (lf 1368103) (lf 819749698503360556) (lf 1368103) (lf 1368103)) (node (lf 112163609419908) (lf 7674512145478718750734) (lf 112163609419908) (lf 112163609419908)) (node (lf 7584194637) (lf 7231979448788838760480) (lf 7584194637) (lf 7584194637)) (lf 95666437472286))) (node (node (node (lf 9597722763) (lf 1144027563976278094) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 1144014369366769718) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 6493947549655459119124) (lf 114912858300559) (lf 114912858300559)) (node (lf 1024113) (lf 8117504244514963456060) (lf 1024113) (lf 1024113))) (node (node (lf 46732801187861) (lf 1144008871808172060) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 1144031961552814166) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 6125012669280108625942) (lf 1777753) (lf 1777753)) (lf 3473719)) (node (node (lf 51131384602653) (lf 100062269456414) (lf 51131384602653) (lf 51131384602653)) (node (lf 8523341855) (lf 6493974566855176880140) (lf 8523341855) (lf 8523341855)) (node (lf 57731139018789) (lf 8117360110635189665818) (lf 57731139018789) (lf 57731139018789)) (lf 3441009)) (node (node (lf 7046766631) (lf 94566322307116) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 6125012664882062114830) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 6789149506826970382372) (lf 7449927727) (lf 7449927727)) (lf 918828890909671468))))) (node (node (node (node (node (lf 548883) (lf 1035922481221517356) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 1144009971319865390) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 7305604285601620901902) (lf 7047094345) (lf 7047094345)) (node (lf 17114734831) (lf 8117396144929766834212) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476787339) (lf 6711574533) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 918836586887086138) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967695) (lf 7674539170375017906196) (lf 131405666967695) (lf 131405666967695)) (node (lf 3449251) (lf 7305793463174249873470) (lf 3449251) (lf 3449251))) (node (node (lf 10000416900) (lf 112155286732828) (lf 10000416900) (lf 10000416900)) (node (lf 855785096552431766) (lf 123153624629344) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12691792317210438467608) (lf 7305604289999667413014) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3391803)) (node (node (lf 85837127663781805736280084) (lf 1080966172666970142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 69823216705567) (lf 7674566187574735667212) (lf 69823216705567) (lf 69823216705567)) (node (lf 13134550210374361710628) (lf 7674692296060883664922) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539315))) (node (node (node (lf 7158066364012550996100) (lf 1144009971319816199) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468899) (lf 963865986091106350) (lf 3154468899) (lf 3154468899)) (node (lf 1679563) (lf 6493992582353198022670) (lf 1679563) (lf 1679563)) (node (lf 132507192074417) (lf 8117414160427787976742) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 918828891447050372) (lf 1144031962022789206) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 1008918473160163404) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461298454544) (lf 6125057704176870785044) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162383) (lf 8117540284307098763344) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 1144026463994478620) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 1144046255204171888) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555702301) (lf 7674593214670058078230) (lf 53332555702301) (lf 53332555702301)) (lf 3408207)) (node (node (lf 10551816850933027094542) (lf 8322187294) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 516153) (lf 8117396131735627300876) (lf 516153) (lf 516153)) (node (lf 62129454243941) (lf 6936714450018637217824) (lf 62129454243941) (lf 62129454243941)) (lf 3473791))) (node (node (node (lf 1368199) (lf 100064484425782) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 113255335444532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 7010591488410552565774) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 8117459201921619902512) (lf 679987) (lf 679987))) (node (node (lf 3288473615) (lf 139646903238756) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026328744) (lf 113258019848270) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8855446076609906966672) (lf 8560081965106489327636) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3408159)) (node (node (lf 12416393365) (lf 1080987063388209180) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 6493920523659648335884) (lf 68723570860077) (lf 68723570860077)) (node (lf 2089167) (lf 7969849206241004863510) (lf 2089167) (lf 2089167)) (lf 3473751)) (node (node (lf 11476983971) (lf 126452159528990) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 8560226075896518934540) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133264657432618) (lf 7674674284960909033504) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 126452763508764))) (node (node (node (lf 1384593) (lf 112158508154885) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 9371864823832450269238) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 5682272796012252938260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 14020088513050138345532) (lf 7674701321951836094524) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14027071633) (lf 139647037456508) (lf 14027071633) (lf 14027071633)) (node (lf 11363464596172608667668) (lf 1080987063388209236) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1761367) (lf 7674728321559367811092) (lf 1761367) (lf 1761367)) (lf 3457327)) (node (node (lf 15944730714125) (lf 1080959575597105182) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548460) (lf 6125012663782550487052) (lf 1548460) (lf 1548460)) (node (lf 15101272273) (lf 7674566195271317061658) (lf 15101272273) (lf 15101272273)) (lf 3408231)) (node (node (lf 88859811120682653817520134) (lf 9371864818334892130348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486173379) (lf 6493929531958414721038) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389500973) (lf 8560145022098342395936) (lf 8389500973) (lf 8389500973)) (lf 126452763508766)))) (node (node (node (node (lf 1335429) (lf 1144008872278605868) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 8264979110216524578862) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 6051252710184853962766) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 8117414159328276348964) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 8926494804) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 102262903570490) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714439) (lf 6051252713483388846100) (lf 16040714439) (lf 16040714439)) (node (lf 3178761) (lf 8117459209618201296958) (lf 3178761) (lf 3178761))) (node (node (lf 47830836371475) (lf 1008906378532012060) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825639465) (lf 9371981940512506298464) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 6125039690877872898070) (lf 14564384921) (lf 14564384921)) (lf 3522875)) (node (node (lf 18144022454295) (lf 963882476215304222) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216607263) (lf 6493992581253686394892) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563847118798918) (lf 7231979445490303877146) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847))) (node (node (node (lf 303109) (lf 123154362794036) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 1144009971320258606) (lf 11611234467) (lf 11611234467)) (node (lf 1663171) (lf 8117306060842591354894) (lf 1663171) (lf 1663171)) (node (lf 132507057660081) (lf 7010591507102250238000) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 43433863536651) (lf 1035951066443415557) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288719401) (lf 9371909871923351961676) (lf 3288719401) (lf 3288719401)) (node (lf 132506252353743) (lf 7305649324896429572116) (lf 132506252353743) (lf 132506252353743)) (lf 3277077)) (node (node (lf 5972893719) (lf 1080977167783411740) (lf 5972893719) (lf 5972893719)) (node (lf 855787295844155546) (lf 5460875833932270125068) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 68725718556701) (lf 6936804516513626652694) (lf 68725718556701) (lf 68725718556701)) (lf 3539279)) (node (node (lf 6509830175) (lf 1035945568885194782) (lf 6509830175) (lf 6509830175)) (node (lf 4094107681) (lf 7674692288364302270476) (lf 4094107681) (lf 4094107681)) (node (lf 13282160193960214593576) (lf 6936723457217891975200) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 8926494727))) (node (node (node (lf 598057) (lf 1144014369836744758) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 139646433132596) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 8117414147233648443406) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800631) (lf 7231970454783723536440) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 126452897906790) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 8855446074954330406990) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 8117396136133673811988) (lf 5704933443) (lf 5704933443)) (lf 3522847)) (node (node (lf 14564139161) (lf 139646433263644) (lf 14564139161) (lf 14564139161)) (node (lf 8389107765) (lf 7231790286609372577804) (lf 8389107765) (lf 8389107765)) (node (lf 6510321753) (lf 8117459187627968741398) (lf 6510321753) (lf 6510321753)) (lf 3227993)) (node (node (lf 55528894308389) (lf 139646433460254) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 5903624714399380570126) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958091) (lf 7010609512704666730528) (lf 1958091) (lf 1958091)) (lf 8321728519))) (node (node (node (lf 1646761) (lf 113255335444485) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 8486466144289054965814) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 7010438369321756573716) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114710206) (lf 7305793462074738245692) (lf 17114710206) (lf 17114710206))) (node (node (lf 1812127763) (lf 123151745007644) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 126452159529044) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 8117459186528457113620) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3375413)) (node (node (lf 51129237069837) (lf 123151745187870) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 7010456379322219577356) (lf 4228341791) (lf 4228341791)) (node (lf 123709890961569) (lf 6936714446720102334490) (lf 123709890961569) (lf 123709890961569)) (lf 3539303)) (node (node (lf 127005875364007) (lf 94566322176044) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 7231799294908138962958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906480301) (lf 8117450185926272122912) (lf 15906480301) (lf 15906480301)) (lf 9060712478)))) (node (node (node (node (lf 1335431) (lf 95666437783598) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 7600977388355065577518) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 6936696425724523053070) (lf 15638012101) (lf 15638012101)) (node (lf 9372026984762097385646) (lf 8560262117887677497380) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 42334217805837) (lf 139646433132551) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 1008908579434659898) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 6936696429023057936404) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 3293449) (lf 7969930296323065118788) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546404981246148614) (lf 102262903357468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717040758936) (lf 126452159529060) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810635) (lf 7010483406417541988374) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 34636831121431) (lf 1144026463994478622) (lf 34636831121431) (lf 34636831121431)) (node (lf 140200551833775) (lf 6789149493632830849036) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407277777063) (lf 8117450182627737239578) (lf 131407277777063) (lf 131407277777063)) (lf 3441021))) (node (node (node (lf 1351813) (lf 9060712500) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 1144009971320455214) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140421) (lf 8117315068041846112270) (lf 51132727140421) (lf 51132727140421)) (node (lf 8892402629997261095088) (lf 7010609521500759752752) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 783705509597364358) (lf 1080987064931844192) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91882494582086001678942224) (lf 1144026463994675276) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353741) (lf 6936723450620822208532) (lf 132506252353741) (lf 132506252353741)) (lf 3227927)) (node (node (lf 3825475609) (lf 123151745450012) (lf 3825475609) (lf 3825475609)) (node (lf 4094124085) (lf 6936615359831718608908) (lf 4094124085) (lf 4094124085)) (node (lf 1843415) (lf 8117396137233185439766) (lf 1843415) (lf 1843415)) (lf 3375445)) (node (node (lf 10805772432) (lf 1035951066443415582) (lf 10805772432) (lf 10805772432)) (node (lf 499745) (lf 7231979437793722482700) (lf 499745) (lf 499745)) (node (lf 16175145129) (lf 6936768493214165762080) (lf 16175145129) (lf 16175145129)) (lf 100064484048924))) (node (node (node (lf 1253511) (lf 1008908580172857402) (lf 1253511) (lf 1253511)) (node (lf 130304812916909) (lf 8322318388) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301325) (lf 7969849201842958352398) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908953) (lf 7674701319752812838968) (lf 1908953) (lf 1908953))) (node (node (lf 9731956877) (lf 131949717749765) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 1080977168588996686) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076821) (lf 7674692292762348781588) (lf 51133264076821) (lf 51133264076821)) (lf 3227943)) (node (node (lf 32437673631771) (lf 1144046255204073500) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661785629) (lf 8117234002149041668108) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321697) (lf 6051252716781923729434) (lf 6510321697) (lf 6510321697)) (lf 3514795)) (node (node (lf 92370051022980) (lf 1080958476085526572) (lf 92370051022980) (lf 92370051022980)) (node (lf 918844288368394372) (lf 6789068429939049660430) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941613) (lf 7969840204539308245024) (lf 1941613) (lf 1941613)) (lf 139646432673799))) (node (node (node (lf 5033271307) (lf 113258019799045) (lf 5033271307) (lf 5033271307)) (node (lf 91276186993368266130636814) (lf 1008906380411404342) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920480632667160590) (lf 8117243013746342936596) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1040497) (lf 7969885255928744820796) (lf 1040497) (lf 1040497))) (node (node (lf 84672462880915) (lf 837764092583575580) (lf 84672462880915) (lf 84672462880915)) (node (lf 93696104730989123407855638) (lf 139646433460308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384919) (lf 8117540251321749930004) (lf 14564384919) (lf 14564384919)) (lf 3359031)) (node (node (lf 51129505521685) (lf 918834384642424862) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341879) (lf 8559982881516640485388) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 8117315074638915878938) (lf 827491) (lf 827491)) (lf 3457387)) (node (node (lf 8486322024707362447494) (lf 1008900881242652716) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4899528773) (lf 8117243010447808053262) (lf 4899528773) (lf 4899528773)) (node (lf 7584211023) (lf 8560226086891635212320) (lf 7584211023) (lf 7584211023)) (lf 783720902088310828)))) (node (node (node (node (lf 1597579) (lf 95665833492485) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 927837189072076846) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 7674566188674247294990) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 7674674288259443916838) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552868493) (lf 117656066375685) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 9372026955618059157562) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523155985) (lf 7674566191972782178324) (lf 44535523155985) (lf 44535523155985)) (node (lf 3244301) (lf 8560262135479863541828) (lf 3244301) (lf 3244301))) (node (node (lf 963853893275631750) (lf 1008918473160097820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 139646433460324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 7969714098252183502870) (lf 1810525) (lf 1810525)) (lf 3440973)) (node (node (lf 34636696870927) (lf 1144027563506122782) (lf 34636696870927) (lf 34636696870927)) (node (lf 139650796044462) (lf 7674638245168773726220) (lf 139650796044462) (lf 139650796044462)) (node (lf 130857454854310) (lf 8560226083593100328986) (lf 130857454854310) (lf 130857454854310)) (lf 3359103))) (node (node (node (lf 319495) (lf 927841587722567734) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 102262903357492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928551661581) (lf 7305703364793423233038) (lf 59928551661581) (lf 59928551661581)) (node (lf 974947) (lf 7969849220534656024624) (lf 974947) (lf 974947))) (node (node (lf 927837190347636870) (lf 1144037459715145824) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030849681) (lf 9372026965513663807564) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353681) (lf 6936768486617095995412) (lf 132506252353681) (lf 132506252353681)) (lf 3440925)) (node (node (lf 10805780631) (lf 1008923970718318620) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 5682263784414951669772) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114603735) (lf 8117414151631694954518) (lf 17114603735) (lf 17114603735)) (lf 3490133)) (node (node (lf 123156108083344) (lf 126450683117598) (lf 123156108083344) (lf 123156108083344)) (node (lf 401441) (lf 8117450174931155845132) (lf 401441) (lf 401441)) (node (lf 892971) (lf 8560081971703559094304) (lf 892971) (lf 892971)) (lf 8926167068))) (node (node (node (lf 1253509) (lf 112155823800325) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 8264979114614571089974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 8117450176030667472910) (lf 130306960629901) (lf 130306960629901)) (node (lf 15571026104) (lf 8117450199120411656248) (lf 15571026104) (lf 15571026104))) (node (node (lf 10805715085) (lf 1144046255204073479) (lf 10805715085) (lf 10805715085)) (node (lf 11363464596172608782372) (lf 117656066375764) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544200349672429731860) (lf 7231979442191768993812) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3440941)) (node (node (lf 18143888236565) (lf 94566321848350) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685099180) (lf 6124994649384040972300) (lf 12685099180) (lf 12685099180)) (node (lf 6510223393) (lf 6936696432321592819738) (lf 6510223393) (lf 6510223393)) (lf 3457381)) (node (node (lf 56628003282983) (lf 9371765739143089799212) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 8117234003248553295886) (lf 1630279) (lf 1630279)) (node (lf 8389501029) (lf 7305766425083811184672) (lf 8389501029) (lf 8389501029)) (lf 100064484048926))) (node (node (node (lf 10403029131) (lf 1144027564110495822) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 1080963974449463350) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448519) (lf 6789095454835348815892) (lf 14027448519) (lf 14027448519)) (node (lf 1024097) (lf 8560226102284798001212) (lf 1024097) (lf 1024097))) (node (node (lf 83417800140907063963435012) (lf 1008901980485435420) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 1035945570361720918) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 6493947550754970746902) (lf 53332287348821) (lf 53332287348821)) (lf 3506487)) (node (node (lf 33537050976269) (lf 100063880069150) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148511) (lf 6789122472035066576908) (lf 34638576148511) (lf 34638576148511)) (node (lf 59930162274341) (lf 8560081968405024210970) (lf 59930162274341) (lf 59930162274341)) (lf 3482023)) (node (node (lf 3288670245) (lf 1144008871808630828) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 6493947546356924235790) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 6936768495413189017636) (lf 8523735119) (lf 8523735119)) (lf 94566926155820))))))
set_option maxRecDepth 524288 in
private def p22553 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ac0e78cb31c26136470b865b061e38225a1c60b046e0e4415447af80ba0184162448180ba00d40058053006e2f4465380bb0926120431940fb81f635344668835111e00e4462803500a6004401b80630f9a03f43d78cad194e0f441f688690c1212b431947af8f9a00d401c87ed0356326c2be8ca48d4f0da41bd88e50d37181c3374693806600dc31a85d104c50f3e01a803300722d642be8b4e81f735344668835111e23140198053001e00dc03081f304d6182c31a86331f060a2415d866f101a23941a581d1079e1a6c35380fb018a030c5bc40fb906a223c46287af01f61a4a353cc0f075630aa34dc035006e03f41b38ca88d2700e446287af006e02cc1be8f8d1c2212dc1e8886881f700d40198029006e00e435486a70f121e34349869b00a203ec5a18cad07a2026a1e7c037007216a41e78e129a9b18142ce863308fe1e144258f8f03de1814319859d111e231402e800b00a60044031887901760fac6a68dcd1f1a23926e6cf5909ea0bec32f4d4d83de208401c84b70a1621a432f83d105f63d6447287ed06f602c4628478580be014c008806100c60ba46e688b90f0a2334302859d0c6612bc1f583170a16197a3c2c2e9111e00e4462805f001a014c00880630b161e1447286070a8214fc31987ed023a21e41f688a1096e04441f2886907a235323c2c06100be0ba43298835059e223c46285770cc617e418b83770cbe142c45084cd0c921e143c587a50cd537366e688c49c4700dc01c8dfd1c4615f470e4f8f8c0a167a6e6c2e9106a017c030830d062e37343f64caf806e00e46574dcd8a96017c02e8037007206bc0df8caf9b4a37342be8dc4994f00d401b8cb3195e163465347698ed21e2c3944f8d8cf222e27c5c77f0ebd3e262fc858e9ec71e243498050894f129c7b180509f0f1d743c587969f0b05040384f83850e07ca3a5c74b0d6b1e3435a4f818a2601c23c1c7950f061922369c1b50da61ada284c50902021d34355c78f0d553dfe339867f117d3df63398aea8a1310042844f7b81d60452368c14302391a76368869c9ef3144c7bbc4bf00e13dd61bd8a129ee72a841b58a828df71e2c37d49d9869a0d444ec4f718f161e143244f6f8f1a1a9a369c7890da53db632884eb1e2e163a398c7310f1e1a727b5c14d01ca01c27b4c0e700e13d9e284869580a21a543a84f639ec61a4a7b2c4a90e9f1d3c7b1c7890e65232646388c900e13d860a780709ebf088c1a3831e9ebb0aec30582a49eb70c2418080f50282047a794c6131e513d66306866e85f3195417c47458f161d127abc7570e593d5607480708e1f1c5c3874f538dfa1dae3bf876a9e2b171c78a870a9ea3180c05882ad04f53d3e33282d306fe0c6a7a6c4c70f213c4e332836b1e251c963d087249e3315e478c4f4b83de0a8a7a4c0db01710be608882f89e8f0f942c74f4582ca05dc6414f43812e0f442224f4199c605d46f24f3f895a125a79ecf3906613cee34a80509e73174c28e468d8d1a1b7279bc5eb0c651dde3bb85c69e6b17b4216c42b08591e4e0d581110162069a342c6850f253cce11b85d49e6308f40ad833087d30fa40de4f2f8c123bda796c0f502490b2627f84ec858f0b2403382c69e5717b41b3442d8c121752214c42d0852009a2c9c5790b253ca61ca866e9e4f0e5c33747738d1a1dcc2e34f25841a0a1c1624f23811a056421780269e433c743d24f1f8f321c863bf87208dd717bc77b468b8d161baa786c6631e193c763c587689e3708a413c4f1987ca164a78bc76b0efe1d1a786c22106f60ab43358f0d04f13c563bf87769e270b4c18d4f11899a13aa787c77f0dcd3c36373877f0f4d3c2e05f80bd0036019408f41f583e2183c0fa4f09808e07c43078ed28d2b1dec34a4f07806e082c0e281d69e0b0bf418b40a18066095405046d18f1e1b42781c60b015202842f5808304721752084c03502113c062b586389dcf16642088ee68b37166c2ea4eff80920f2421183ea845f011c116822f03e53bf66ef83fd1bcd122624483c907d50a4e1498329038e08fa77ccef91df60fc41f7847f078a118277dc40b081a118277cc48907e53bde11885d49dc308b47704ee7808e3b9a081c0f302053bd60ae8ef386523bc628d85d49ddf03cc0a381029ddb3b5c0518eeb845a17bc774c4270ba93b9e0fa802507dd3b960a581b69dc7103423f84c89dc3183c1514edf809210440384df78c3a18846fb4edd84b63b5a76dced7014617bc1304ed981be06da76bc03301413b4e1058ed29dab052c0df4ed3808e07140fa44b3896601c2383c7070f2a1b1a768c38301620692767c23104ce0984198807f01c2028a343c1d106ae1a1a766c6630c9e0e343354ecb883601c2764c6630c9a13342ddc5bb0cce1e4434687050f020c6c2e186488b7716ec2df864906361e143c587089d7303c408346878a5a0f4404b85770b121d7434386df0e3e3ae42e284449d8f019428a44c78f421c12260c4c100d2131a762ce63175210e47334eb98bd23ae275ac5770bc63ad2761c6b70f121aa2760c4270a391c5634587149d7f04440d14ebd8f463aee3ca87069d73025c1254eb785a20c6a75ac1d10b113ace1e88e729d630f1420583d88f3f1e843cf46898d121ea2757c351012e06220dec60f03de168a0ddc1bb00ca06f21f9c3c907e53ab6032806b0599) (q (ReplayFast.packedGroup 6 0x36b411f8d730f6230c2353c03510861edc3ef8541035620fc05886a68ff7014c030800f03e2213c41287d511a60c340f187fa900f16c47c747fb806a00cc65a8dad02e62e5a11fcd73196a057c6d640af849a1752008c0af00ee004411f872b8ce6231a20fc3cf03ba0aac13c423f8a7619fc455401180ee01740308011058a0f3c395835f0ce6017403082c50bbe15dc01b823f06b207446d383bf1bfd08fe007800b047e198440787fb0fee201c303833d04520b441b685fd0baa0c6c20f8f148e5700a43398224886b18242578638879f16c43028634844b017403082c5006e2094407834f055a07441b38dfe80530e4c34d401180ee19cc03b801100520f3c34d882510ba0d3c1b68224879f0da403b80110052017401a8033001a002c0298037069e089430380b71dea0d846b78da7195230a423c87b0844b177c2bb8661104a217411482d106361c143d087590dde1e442c482e50cce136c44a4029806600dc1188267005219cc34d88250faa0f3c01a8033006e0892014c393064a19cc01a8033006e1f545ca87f2802301dc008843500511a4e3498e6c80531a6c01485b10ce6234a014c6730d3600a2373c77f0e5510d634d84348d2715f4731443580c2014c007858b03e60c043398659005320943ea8029079f0de43f94029806a00cc014857d19ca2eec0b98de6805300d4019803919be37740b98bb6802301dc02e800b00a600442d883cf005219cc21a88d2805319cc01443cf80a600442d2836900ee0174005834f0ce600a41e78435816e0d841a7803500660034005815d086a320464b8bd9169605843d84435801a002c0ae834f0066163433f84348b1b11e45c081671abd11e60af817316d910d629d87c2879f177c2bb8661006600e442e858d104a08a4168831b083e1c143d087590f221604333851f086a11a44354029806600dc118839304c6099c3f98627064a3bdc3ea81ab005200d40198b4118f205bc28b8ca2805303f444a401180ee0044373857d0d260aac1b4866100ba018c1a783cf08f200a21e7c033006e08c41c98267064a19cc3ea88d30fe60f3c5958f8e8dcf1a4c15583690cc20174031834f17262eac23cc24d0ce619fc23c86070c66175423d853b1162130c2ce8f8f1b9a3bfa23cc85d11a6209411482d1063618142ce8f8f0b361c2c319847903ba1dfc43e86e70c0609e25d5c035006600e46e88bab19a60ef40b98e4f05f63e3c3e34b93806600dc118839304ce0c943398b928f6306443d84b9391a61f543f98f8f17262cae0d582fb05b632ba008c07700222cac03b834f06c200a602f8035006600a401b803900c2099c6ed8e7519ba2ed42e883bd026205cc33f86331caa3c146a080eb0a123a0c2b387c28a1313642844b2b87262caa1e7c035079e32940b08c8c965719cc01a88950fe61f5407e81ab1949004603b857d16560184029800f0b1607cc03b834f06c200422c6c85d104a08a4168831b0bfa3c52008c58b0066014c00880370072018c1338e250ba216343198e6f08fe0fb2595c57d07262caa5c9c03500720f3c64d816119092cae339803500721fcc3ea8895035603f464d48cd83a223323c2c1e3061a386a2d5cf530b5501de0578076844b32ac6d48173172501de46280770b4a0894115880d16561e1442588cd10692e560d58b7996f2323c0b38d56919b178c2bb834b059e0c342c182df0ebf1d7c3bf86f28f0b2cac112822b0c1601dc2d888cd118a01740058053172a0aac31c8c2b046e0e442ea8785054930ae406803710b20ce432c835f1b4e0ee47024b95972a2032607c39117a30d9c1954b958bc616942bb86590b0620d43ac875d06961e843c587650dbe091c2e0822310b23ca41c888e50602192c0ee859096570894115880d118a2ca60e888348f0b11f405c47759d123a1c2748d428903088c19c8f12861f198c2fc866a845700cc01b82bb045a098a112c22b061e120401b803904490c3e02e800b00a600dc3f680b7061e303a112c2251b5516ae167830d05e915fe2e886388903208401c88c50066223c1e88869090216ac2324481884615fa115c48104551b96787870a8d4f305416d8bce89032314447883507a20744434880d007200cc240842708c9120603b8033006e18c4131826904620d82115c22b090114f61b08266861f06ac3e6422b80c2014c03b85b1001e07cc41088cd0cb220d4115830f060a15fc02f800d00a61fb408f81af0a7a22e22d5c4ad0aff21e42bdc0b10fd91206029803900ba002c11280b718350c3e02f803900c2212c18b81e3061a3872115c0350072326c16d8dc4844b1f340d587ec839f0a14146833280ef02bc03b40fb8c1212bc31940af80be01740db4077815e01dc0e780fb0f0a212c41a888f118a15dc30586350c660aac15d880d0bc60d2c11282470dbe1e2c3ae858907a221a425b8f8d1e4e2392057c077039e03ec4478039118a00cc01b8821045602bc0398879172a18241e88633095a21a2115cd4d119a0184029800f03e601dc41a888f061e120203bc1cf01f623146a688cd106a223c0e8880d0d260aac15d88210bfa1a9c11585ab04f61b943ca8775106a01dc187888e80ef15dc01a83cf00ee15ec2be857f1656171a2bdc577006a00e45948ced0af6171a2d5c073079e0c3e07e87cc839f35344668835111e00e44628035006e) (ReplayFast.packedGroup 6 0x1e9c3d2876b0e8a1dec27585a5192313f432f47618e7e1d82642c0dd017930c607a811c985702c42534c1b87a21602607c5df0ccd2f4606d80bc87df08843ae410f878a0fba086c10d021e0026004868e96f701045bd44a78082129a3c9c3750f2516ee33085ba96f3010c5bc48ab857222aa5dfc5791ed922f625e8f788fbf1edc7ad47a180663c0a3cac0331dd91e3e0198eda8f1b19447a3478b8c023c323c4c0491df11e1e22488bc8e5b15e4396478182ee1f7a23cc17508f11a9e33286a68eff00f47bd477b8af23e223bcc0471f051dde3328f5e8ee305047824765808a3c2a3adc215062d0c7e332831e8b0315dc2c040ff805a03fa2c7c5790b1d074e01781d287a700c41e943d580620f5204ec02b013902660158098813700ac04d4117807a045a08ac03d0229044e01e8112816700ec05940b5807602d20f3c03f03cd079601f81e4820300b408045918af2164235ec7950d791ce63ca87388eaf1e543ad46998f421a623a0c7a10ec91c5e3d087408def1e8437b46c58f421b1236cc77b0db11a863bd86a08daf1e2436b46b78f121ada356c7890d591c0638b87008deb1c5c37a46e38e2e1b8a367c7170d9d1b0e38b86c28e931d5c3a4473f8eae1cfa391c7570e451b363ab86cc8d831d5c360475d8efe1dda378c78b0de11cee3c5873a8e371e2c3ae47118e221c6a3a9c7110ea51cd638887348eab1d543b846ed8eaa1bb236dc7550db51b563aa86d48e331e3c38c40098f1a0022324c7870c911a663c086488b8f1de42e340518d32014234bc69700a11a4634880508d1f1a3c028431b8cca0c6a18ec66506390c8633283208ccf1984333466b8cc619aa2c1c5770b05161e2bb85868b0b15dc2c245898aee1622343c5e90d0d229e02188a6904b17b441246d1808a1b425ddc0431e911a362f5868c976f08b47ae4bb584163c220fac04703e9028607080a097570114796448980921222149c08b05252e5e01a8eee972b08447734103806a040a0f8c04703e107ce02381f287df01241f743ed80920fb21f5c04907d50fc602483f087e701241f941f7808e07da053c033014d028e01980a2820f00d408340bb808602ea05fc043017d2e4e01a8eb8823f011408f4121808a0482092c0450249048e0228122817b010c05e40b7808602da05cc0430171029601980a4815300cc0544105806a041208ec0450239075601b81d483b700dc0ed41d7806e075a0ecc03703b10f5e01c83d687b700e41ed43d980720f621eec03907b922c602188b0802f00dc00b422b8bda08aa540c0391d611a0e3398a8080131a0c0044b7b81aa129e1fc84a696f302dc04380890ba9274e5bc82b3056a274a5bcca33055a2802595cb5d18d2059c67d4aff95fe37542ac8dd695ff157c2ae8e7a8a1304d4018850891a7234c6e083bb1b6d234e1de83bf1c59233623d853b098522f623d856309851cb62fc85908d13198c2ff84730cd61a2439648b181ba11f445348ab845a037407182a31da6098a453c0890171227611b8391054921f60218047054521760f78806909f178c0e88246908f15dc2bc8b16907f0ef46de482d8842126c2394825858612c2409c64b0c9a2bfa3eec3150fb9200e18a8119060920063f385748ff72ee467181731bc91fe60a681c08fcf14447c047df82be05cc5ba43098f6e0c241808f5b02321f7618980708fb7327c5e7846f1939005e02c801703ad1f1e5c18c99030237923dbc045008e0c223d9cbfb1666059c5e74785983634640cd8d628edf35ac690819b18451cae6758d9702ce2efa382c705035606bc4a44705937606cc478468d8c1212b431c44b18c1212c431c42258af217f432981e30b2101de3468704801f01dc339800e80a706ac64b400f80ee089403b800f04561dbc1af834f00be018439583170cfe19cc115800d00a61e1408e87b30f6e074442388ab0fca0c3429f8d2f022222723dbc05f00c20c5c02e80371c0a0ef40db8da68f67003402f8053023a1fe440187db061a14fc697811110011e161158785118d1cae115860b1e4e1cac3c2c34f0cc2177c339885d101e1e1416881d104460e9c1d482df048e1bcc370c77f0dc11e1642e880f05a20744111831b0e0a1e8436e86ef048e0eec16f476f80ee003c02f80610ede0c5c3c2800f046e08ac5e84785872a08ac3958673001a017c029811d006e213c40787f3061a07444668d250b4a044433f865f114e142c45e476f801e08dc1158c0e801f01dc007867304490e6e6ad8c9302ce2df2112c839002314ec33f882c801f01dc339805300c2003c00881f1100e017c02e8225073614ec0df439b80be018418b8053001e07c44278825118e234c1b982cf061a15dc2fe865303c6388c17a85a50e02164438b876e844b014c030800f002207c4403805f062e08943d9884f0736209446983730f091ece1cc869a8d4f08a475b423f9ab22dec0b38c90844b014c030800f002207c4403805f062e01dc02e800d00161a9c16282250c0e1a6c31a85a5016e3bd411f881b102623343fb4225844a231a353c05300c2003c0f8805f00ba00cc006800b006e08c413387fb0d360c9408e80b7047e204c3d987dd061a1eda11fc00d00be014c08e86a7061a08fc3e387e70f6f06ac3d8cd13182a066c6ae46a7806a00cc01b87b70fbe06ac33f86a716f108fe01a830d03c6))) (q (ReplayFast.packedGroup 6 0x24025dfc3e5177d3eb6111831a9f5707140f84fa9871a3afa0dfc14d01ce06fa2c0c5a70b013e9e2db800f00e11ab603e80d71dae028c7cc80b70c2b108c30a86ac9f4b03640db4fa38b92173c2324fa18b4616e2235c46b0b96118a227c45f089e17527cdc23b06613d6e0a2810485370a6c3564efd8056033c34747118b9a174c23346ed8c5618942ea46a5882e17ac1eb42b78d2e1bb415b43d387a61c443524eed80de01b418b4ee380d63d6a002c113000a079276fc2cb0432086c32f46d588220fc2358c5c90b9e119a356c5ef1dd90fde0a5875a87cf183c0f7859e83a7112c22c85d4809f0fd40e98db9009e03a46f083ff1bba0fe46ef814f878a0f62027c1d31b72013c6ee840307ee0ffc6f38ddf1bc218c4771804f1bba0ffc6f083e70ace378a027c1d31b72053c01c804f1bc20fe42038ddf1bce086c76f404f8072074c6dc814f07ea013c10d807107ea1a8e00c83d8809f0f9c6f1814f07ea3bf41e2804f0d59074e1f38de3029e0fd47cd8de71dfa101c2018de11bba0f141eb804f89ea145425583ea809b0134025804f03a61b5435886a31f3f03fc00080989f370f9c7cf8de28d5b0f141fa83d688a301fc051414f829e378c1f3c4011bba0fec6ef83c51f49053e1fa850f1f36053c6f083f907fe377c6ee810f07ce0f620a7cf9b029e370c03283f51f4e11442b38fa108a63e8a228c1490286345c7cd814f1b8601ac1fa847f1bbe0fdc6ee83dd08fe377c1fb8ddd08662e0c64c80eb009a012c1fa84510f8e0f640128485183201cc356809a9f4f11fc77e4fa39bba0fdc23f8dde9f37143c1fa8fa31bc23e6c6ee840307ee379c6ef83f100ca16c42b384c89f37143c7d18de1029e370c03283f50e7a3bf47d38f9b09893e9e7d280250a1e3e8c6f081431a2e052464c80eb029e370c035804d08a2114c3e38fa70d5b1a7c35680ff05b6075c6d44fa78292143c7d18de108a2114c3e38b831f4a10cc00f80650096026c03980b918313e961fa83d89f470fd41fc83ff1bbe1cf46ee4fa189963e6e3188f9a9f3f19741dd8dc29f3b370c7cdc3bb1b713e6603e80d701713e5e04080e301453e56167830d05bd3e0e0728ed49ef3031c0628dba80f301e405a4f0d81a603246094dcd85fa048a2d7c6970eaa16ba13dc22904f5043e205810e99d30a3406d82c48fb70e0c1148ed10e0e0c7a39fc1490211137e0a68dcd0a29110e57a8abf14b62c743438a0285931464164851f1e1a15842b185650a6614e429b84df0ce6255455e8ad716020df40d58f83084217fc32686cd0e463d5c3a484431ea628cc0588689034e069423b84e9184202f405f806900ca035c00f801b17120f5c0828167087233a2221cb0115e6133422185e11635137e28f8b2712ae2bd455f8ad9160606ac7bc84cd0bca108436687231eae1cfc3a484431ea628d41bc86030162069c0d2847709d2308426f80bd02ce035c5c44443884206ac341865506ea04447ca81a7034613cc2218d1d01560f7c0b38123027a1f6a7cac65506ea04440d3846f09e53c361648f0d0ce63d22786c2c91e193e4e27f80fd099a137a7c8c13f02453e3606c80bc9edb1bdc3774f5f871e18043354f1383363062743c30d059e03f417042c98a760b22363c3790162306217bc37505ed0b262a285470a32147c1648b1115f23c543418ae71e26133432a8111128e0d5456783750cda0e545148f5f0162180c36586c90d8e3c3c3a2868509e6199c1ef85bf1d0e09fa164c5191e2a1a0c2a285470cfe2b5c58089551eda044432a86c90e8a0b245794f139e2619ba7c4c2031e753e0e3d48f79164e0df47a485390a6e2b5c5808f818bfe3dee326866a9ef31e6c28f867312ae0d5475885331cde2afa7b6cf150d061e4c7948a329ebf251c5678793145132a61ae8ca89e2b0e4c7898f149d6f178475b4f5d85a20cdc18e4f5b80ca0b2a7a9c391046e0cca398c0fd09c50bde088865505ed027606784a90e6202727a7c0f5023d3d267968b269d6319cc75842f7861a0b3c17b4f4786f208847114f2d8ce63c9e33c8b109e2b0e4c3374f138ba20cca786ceb1164d3c2e07e89569e1307442c146418c8219aa782c3430d4d3c0e3098f269df308b41324eef845a0a92776c22d0ba93b9e0e882de9db702c475cc3e508ed3ade1e885889d6319fc5894e879e5228a40ee81e30b462c2a380c1af0356251a214c4290ba9192638086488bcf1ce43d143598bce0d6273ac5ff1d9939be2f286669cdb04441f284f29cc704f408e4e5583c609e2727cf5305e90d661ac86669c5b0dfc54f43ef8c060fba712c2ab1c450d1e11183471e9d388e058860304f538760c781931a8d20b605886031059385e0888655059313341644e138286048a708c6f50c913826309866e9ba30ca42ea4dcd80d206fa6e2c157063936b6111831e9b57133426e4d9784620caa6b9c331046e0e826b7c087017d358e0408ed68d071a0c53f4d4181fa0d6c2718a758cce1cfc3cd46838d0614ec6a08a748e7b0f141f545218bc213fc266852107a2137422087210e79355e1ad86669a9b2de424b4d418cfe29fa692c0f50282047268cc02307d933b6118833099cb086418b4cb5846e0caa659ccfb195f35942748d689957021405f4c1b8bc2306a654c5e70ccd1ad608b86b50d1d329e0428bba8ef7021405c44eb8ca2) (q (ReplayFast.packedGroup 6 0x1ae284bc1c503e539762bc8e5ca12b01947e95093893a110218fc36d04520c7a848c4d91bf1423e2bc85fb0eb942362fd8772a1170f64235508983de0c1272fc15f1b0139763288f708b3f18342cf4ccb9cba332c72f5087806e00cc12f433986760ce447d5085803e008c0ae50838846119a83fd07f13120db44b4508193120ce44af507f86de0de45094ee98bd63ba283ecdbd188606546964249812e17a4124507b80d6019416250798842111283bccdb176605cc6ec50758bd21d72839c2190589402607a9008a0e305fc0c08dd89cbb397c26b84db1cb9332e66584d5199941be1a68970a0db0d444af506b846e0cba670c4db19c111766628d7d02ce2e82226c44d08ba17525d3cd811b9605845d350699dc63982719ce351c66135c65e50679fee028a7cfcf9f00fe099a34cc6990eb1419607080a8a0b317242e78460878f0f1c1ed5057882a0f6271fd05720b205dc71f5063989e37640ca8d3ea0c30e4465a505f878e0f5a6b9cd73065941760c78dbca0b701a403681b69c7f41640b58d5a8ff7390466084d71c7d1f1e3fd87c702ee05ec5a6505998fa059464950579b7a33140af8d7ca0ab333c6c08167174d37fe1a58dfea0a7083c0f9505181c6403a827c5a7164935362e885d31a993ab67568e6181ca06da72fce61199e136472f4f0b9e16296a5ddc2a117760aa2826c01f0171412e825837306ea25a2825c97f06f2282a2c9c76b0b2541267258cc509b23912823c07f014d0bd62f6863884f30bd413c90459e1e1bf2821ccab017e021c198504181e2047a2c1c5a50396160a6e8c4270bd6374211ac23503d6072281fc2ab0c75160e2ef85828973109c37544b3897212ca81ec34b055a0884427441f883e201a81dc22d0bda17521f3c1bd07ce104620883ea9e5f17b42158f2ea02b180405890150cd52e4604b8357172140e6371879c9eef12f47bb503785a20d046e24fad85a20cfc7d6410d807a04327d3c5b51f4d141609a850487870fec1e150238812408a03cc19b00f11b4e07786d280eb058403a5027825e409a7b4c0451ed13fce0648ff29fd704bc7f54fcf8bda3f3a758c67d1d6140d62428c849fdf085c0eb478d8bf61e32654c52f19513de60648f789e1b03547864dcd82823732396c64b0e591dfe094877e8ef308343bc407d80fa3fba7d5c20b1f551cf60a281028817102c39e4bb5838a2ed2819c39306553be615d8ef8a06319cc5744f618162180c1c7866b0f4e3c3c373827f0b8a11da1eac2191ec10f0e09783c309d20f52817cf9b066208dc0f8502d8f061be417a468f880a0354347502b81c602a2377c3370ddd40a6206847f07e1409e27480ef022d40960378069058a182c166477b81ba12143bd5023841204ec7b146378bda18da810c0e1201d15ce30c84c4837f15cc0df501f8b9217441304ecb84363b2a046c08d011617527fcc0e31ff140763048423201717ac2ea46ef85a2124c37782e09f5305640134f69827e3da2761c2851b57036c5bc4cb18a5636aa220c42108810a9e0a281b680f301e40778ec2853f0a9c2e8829e8d9f1b3c7d44cad9962135465646cf8d9e1eac7664463a01611820a7c14f08c5405680a81a48b0317642c0501b81b21dea80cc13f202f3d3c28e50158d9a1ea2809c14502061472808c0df201f01fc76b500da01a24dc295891ea01b14c42978aa6a01717bc76b846a9bff07446ff500982820bf408e500781862e6a3a8c06b00ce06da3a6c4031e751c660e980a28d673cec3a885068a0b1acc08043d587aa1c643a68504a00b15940dd5003890a037405c42698ad206ea12fc25f0b9a09a2761cec3022540060a68fec8d671acc3a985049fff116c0514ffd81be028a7fdc0df1dad0f161e2840b07ad1b4e095818f0da6045210ec21d00e102d603980c30169035e03e80d701453fe622980a28fe71fd43f9807087a7003400a80708137002c0098070800f001c000843d07a6026a7fbc081010617527fac4f71fe1105e20b83d89f87082c7e14ff388de02d203cc19b00f11aae01686aa8eab17b43aa4ff182863d3a7f7c0d71dad3fb601980df00e111f623e84870ba9124e19b836d0d4d122e24584930ba90a1614282910ba93fae27481149fd3050c27b811e9fcf01a403383d91fcb00940eb4f89805e04bc01e84091f113f8e24688a68da303d43684fe189220faa763c0691d8d3f7e00e80b688d3132426185eb08d13b2e0748eca9fbb00c42008f3a88f311e459f816316953e7e130826701c2028a355cf3b0d5e040234fc0d700fa02da348cf630d221a7c3558f9e836b0bec7774075819601d40da4fdb82be03b42844fd9827e06da7ebc14502110c7618e81870d821c327eac0f3020d1a760618f3a836b026434e81b48ddf131c3774fd38036028a3aac2c30c7116ae3aa8696844b194c1b9822503c616aa7e8c41307ad3f3e160821d0c693f360a381089f97038c2614fc9857618d25bdc46f16f53f1e036806b0b711a5634a85029f8b17242e682a49f8707140ea4fc181c23b5a7dfc23b06553ef60a481029f6318bc31485d4920303943fc48ff8c0a16c4319463d91fe240429d8fb08c7718f42e4863a9f7717ac25b86328f1b15e43c64faf8342305a47fcfaf11fd3ee60a081229f6f1d043c846238872188a7dac21703b53ece20b83dc9f6319cc4814faf8cfe) (ReplayFast.packedGroup 6 0x1aaa3a7c93512720f944944503880a12943a78502a30b13a434a46a18ce6250204cc6a1013142b609490ac89c71334271518380ae06e276cc1451db13d3e09f8f4e822b045435d87530a0d460622b902a8383051406f81c0a2ff010c02382a8a1cf0dd41b5898a94db14bc5364f3f9e7e439a8bec32506c145ee1d08332a2f345e449e89590a46252a8bcd17915d614bc58a51798a52149457b517789d21aca8b2d165157d215e42b8af6a2eb28341ba896aa2e719fc47343ed9d620fb28b8c09b1dad45be03484b5014545b62ef8ca8a2d708ac4074fa7862a3e9a8b4c14b1cc1459e10881f2a09f413c58f45918ca2164216fc2d106860b7a8b2c67d158116e603480670b71429e33e8956a13310642644f3f835e06cc4794f0b9e162bd26abcd570abe15747534d579bf215646fa48578cfa2bd22ceca5d12b203f457b44e58b9a174431a43ed962a1a04593432da14e0cb20f6c02503da0fb2268c67d11b9133e65f81771b6d0ad615682b5103907362da85b700e1062e30480490086108c79f41878cfe215a04ac60d213102462d8859c801303f46ab879b0d82062c0488095030e1e5c39d87991f1617941e88ca91d6e350427282030812073426784d1027200228b1ca9f0ce62a72822c0fd179d40b60dd8c189f6f3edc3215015850a2de2731c38f202936b605180a90bda3fda078c0f11cc5170617c904504fd0d161a28dac828305047a744939ce6336c26c8e8080ef124c03b903c84fb108c255849684ef09f42e082769e9b0b3c186902c8e470d3464b45c78e46171a322c2d11e99190e3288f18861f192c187463f8c8618fc32285baa2c31e647c58a30a2bf0dbc81b45c78aee199411185c6a2bb08ec199515b822234528acc0fd1931455e6248dcf032a34e2697cc45032a34ba78cc5fb1e31455607e82e4a2a73f541984d578a6217946ab51518c020dec335514f83963ada887d10f12320d545504e7199b2136c738514d9842068468f4f378c0e3cda8a5c5fd0b1d3be62f68ef88ee719943b951498bd612dc8a3c4270a6611828a2c24f1f8108e611c82a2a2870e144b44f1b83ba3c6a8a0c24b019a091a89fc2290c8144f60ee87dea27718143078a32a273182c15d91169c4f38ec62782711c4d44de2b2851c84871714121513587a22fba349c6931c15190633185ff08421d7438587a70c820c6a2c9c59309e532a62958c1b1f0e199a3bbcca902ae1dda899c60b1dd144c631685d4a25f159479e4f1b85563c6a896c5eb1e6544ae2998ec08b5b01b403585b90cbd090e12184448a43126c21085208b5716ac2d65129810a057210ec41b0439449e1678782850308340e3828103e1449637384768daf0df448c40058d6e1b5c002512380e602ca890c2531f85447e12a9020a23b029c823823d0661445e2f59116a15b03ac3554fcf85823f3a838c35121593c260b9907086730cf419c4a318bc63c22513c5eb0c69287e5138a3107ca287a88dc4190985446625b846708d61ac421284171f75445e25b8638920f241c296852b1215241e483852f1485247688b852f0a56247288bc9410a5a2ab288ac5470985371603284c286ff0b4c1bf8dc48dd33d5c37451139bc6065462b511184520c6a887c33b067a256231bc5a5093218da886c33b066e242a7e4c5ed0c163f22490c5e50bbe2482214c609085142762f2909c854308b430582bb0541442e30582a2a2133fdc3ca51058c024412883c22d054544162ff8a1ea20712dc31d5101993205f466850ff84620b1281fc423207d1a6660d84cd0d3143f61148f4c868314bc4a342e181fa0d0417050fb8bda18d27a6c31b1e9a199a80fc1e310313f3e10a901f1f9d43e6010815c8b27164c3a350f78a5e0d2484d50f58836130a3b9c2290ee541d63328223084241d20fbc21103ed171e2f185c69ffb01fc7fe475f83a23c243af82e4a07f182425690af15021182223c09707a2178c7c587210dc2306c22382490b4a126481f50f3811a05723b9c60308421dca878c5d104c943be2f68262a1db17b4132508d8af24232875c3830162315a874cf070545439e4a581ab13790c7e0ab831ea1cb40ac83286388eef3d343bb50e380d20f5a72ac221055a3952820c52d129104f609e90409a5736e4695819518794386870835306a225227a3c2ad1e8d43864fc835511f1437e7d983dd082618ca86dd0db147a0d3c54b50dd86aa0cec54b50cd8cca3aec86650af895a42bc8414eeb8c163baa86dc33d066e294a799c60b1e6540ee305903aa1b3083416250d78c263cca86ac6131dd5434e05e90d180ca0422867c1ab0fb7055c3ed50a7a14e0cca866c5c30f05420e2f584ad2105298e53183d114e5432e62c8d49032a3792864c41307b9431e0ab8d5ea18b05fc5b250c38dee1c4a819c23120654306306859ca17f10541ee50bd86da25aa0f5cbbb03d63c8a85dc2370c160aec43e822b07223d4c15081eb1e4640ea85cc4b70bd614cc85bc42708cd42d60588c16a16714ac2978926a163182c1d050af80fa125a856c221055a0922855cff7014d426e169909aa153102435950a784620d9a852c6611cbb133472e45c38b86191418d509b899a426a851c4071ec5427e84f8de4a143059c5c5509f864a3762220c3d108814276210875ca13719542dd5099808e01242d146d98ba6098a0f2c1e50db2)))) (q (q (ReplayFast.packedGroup 6 0x19162bb91268b7f002c20c8f548a0704bc274846f0a050c861908faa806b0b4401a434386861912220c5e10881090e2df82428ceb182433a433f8a4a3e4a045c08b067d1d7e1bb90e681ff04a407f43e987220fa23a6c0c3224505260a381490cbd02360468ef48dc717ac88c4675884642ba2eec5eb207d16ce2e68d4c8af7198484e42e185a20b82264c52f1a8110762ee90928437002c20e821b1ed503fe07580fe8857420419e835312b5092e1aa824a83d7002c0ad85cf085607aa21fc043009210fc264842b092e18242bd8679116d15ee264857b0ce222ea2bdc675099113460c88bf68993132421f860911c222fc33d88e68993010c024843f0856125a21fc43f22e622fa21fc679087d127e0cc81a11a3910fe438843f110902b6210849f015a11ca21fc01900b610fc1ec88bb084e11842f584c8887f006402d886107ae22ec295843f07a222b2264c671116d10fe02480431d32317c2378e94867f002c11d8fa886433b4c2d88fc91f850b9624a848d0ba90b765e884951b55003e2f58091100e0f3c47f800f05023bfc7d842b5916202f405c84c90986021c305900a843b002c10e424b869e0d4c47a424781d63faa080c313060102ee81580a304b23fda031c58f0ed211c2030ce8f18b211bc748405f84e609c4715405d988630dc1378c58800f2bb40e885e305a2088c19f800714621d7c3ac8763098e1b8c190824b02ce24f2003c33f04460b4457681d10bc6225c57b805f06b2017416f82e500c2082409983210e163e2c3708eb52282092c2018181000d01762f1889700be0d6428f85a5067e088c0e886f31f161b8475a824704960f34155861d011e10f457a8aab00ba18ec3469103096a173c25d846880c3178c57b889700be0d6419f822305a2074444982df05ca082409980ed02d6040435780610e163e2c3708eb522821d32030c3a71f59017e19f822305a207442f187990f2e1e447c586e10de2131c75a82472282092c16f82e50642100c1028167026624a202ec33f044607442f186f30de23e2c37087971d6a091c1258359055610f45138aaa8073031c0668b3c806f0c0c3bc83048067002c0228f8480233a445dc84391d15003e2f58605096a16cc319400d96b60654598400b801a0174005803700c2003c008805f017600cc16580631042236443c886900720acc462880d03a215ec6134063801e00cc031867d10c9018e007803900c619f440440638cfa00e4006805d00c2003c1658011006e230415a83671bfd00e6006805d00c2003c1658da506c2421a01ac34321f900ce02f800f006621d433e8878806700cc006800f103a003433e88208067180c210805d00c6003c02f8433098a002c00680bb002200d401980370072018426887cd18ba2cec6168bdd0f5e10fc16e84730e4e1a1433382cb18820acc46c47cd81621f3433e87ec89a31274007849b116a14ec26847cd801e02c43f447af806600e462e843d16751b7e2e9846489a31f34472800f09a1017e3e6800f00be462c46e46ab988e09c470d45d783320684688405f80be150400788d90d0222e202fc67d0a82003c33f88b48023003c418867d1069003e3e6800f1072004441a400f8f9a003402f88e51042231434d800f0bda203403b903d03a20d2c42c86df07261bc47ca884a80bf1f342eb8895107a1f34030805f00ba018c464822b101e17b400745d7801a1a6c00783690bae17b435587af10362224402834f0a56088433387990a8e3c3c4398f510fc91ebe355800d001e17b43d787fd102e08ac3fb47fd801e17b42f585d70d360174031834f0ffa1ffc65485a50c7614ec88a47fd869e01dc81e81d10456214c36f83930de23e5442046ab801e17ac34d800d0ffa2054431834f00ee40f40e888510dbe0e4c3788f950d5520f6447886a8d57223c41e4007800e1aaa789cf130ab2157464f4f1399e2157c6504b8f82e6057c5b44b298a8214fc1f547cd8cee19cc0068033006e208446c800f118a17ac2f68869101a1ebc15687cd012e2ca45c74e438876390a6e0c0fd19453696006805d006600dc03085ef04620b2c13140918c0a02423fec5eb0bda1ff2115c3d10a5608aa447c5eb001d08ae1ac8f871d69003600686730cee2364462822b001e17ac4478869101a1f343438834972317a47a1488f911e0032463c03d2159228614383048d6b00f435a43e99ea60fa40f787de913707445c8488399422e240b38d6890ab0dbc19c8dce8fc3369416e8dc08f7f0cf488644479ac23c4c68b400d801a111a090c3d11bd50036006800b02423ca40ae41218242017c02e87bf0fc206ac0db87e100be00d4019800d1e061514441811f1082044459547c3994642846b541218a7604843e1867f0f99210e6f790911945048602f805d0c2614ec0dc800d00163c0c79485450cde05741b481211136215442188b921ba14bc84d412180be00340908035006606cc595867f1096228408887ec8fab17bc1314447912a239433e88dd118e45ac00785df06a617ac435852b07a2199c3cc8f8b0e423adc12184470fa9463e5a58c9702c23202666c137199946361f28f10a31719f4472488f8ce6223a8c4c0470086174c2e782a88d3b00ac01d869ca30f0df41b78a149273093c6b14935926a245433f8916926b245c29d86731231079612a836682270794089492981da) (q (ReplayFast.packedGroup 6 0x3444354447888e1f4c5fd81a119f50ee61dc8c9e81ab21ac06a88528773324c30f8ca4875f0ebc1dc8e3891270f241f5488f807e00ec5f2488d807a22323f0c7e105b20b6c6d34881988e065c5f4457d80762fda1e1c57d078521664408858911b00ec5f1488b8f923332444cd0b032e364a38dc0430e35221e0238070910322040c8818f17952206634819b179d1fae3e987eb0332065c5f048779746186c5cf40cb819621e443b486f90de307a43cc0cf01922cca43bcb870186307a065c0cb01a6031459d48758d0219f44dd4873880e231a437c49f1bc121ae7bc8f0d188121a66dd861b1b7d20ce663861b1985207e419881f1795219e33e867711cd21963408a9690c71a0433e88ba8c97192c3354861876a234a42fc6190cee0fb241cc131107121665e68c79032a319a429c0c7183d2146604884b832a3422424cf031c2521061228584907b00ec5f847e9807a1fa241cc1350252347a41ac12b027231d2419c195033231ba418c19717f120860ca81991a95207e0cb8bda903b09bc1398bd2903718845e348178c4233d240acb8902da35a2407c80f1c6a07fc703480f8402081470142098412428a406c80d12ee0e2c4b1480d871e0e3450444798b1a05e423c480b982e357c0cd8d148fe305a40b68b408b1b16348c747eb9a0635840ca8c028fa71f4c0cf8193033a2f8a3e9c4470322063c5f6400184e200023e5c7cb12de06cc47447cb835e06ac48446fd877a0efc65e443b887610e462f41cd89321bf40e68e948dfb10ec21b8bbc8b83078c1f285c08c6f0f943c6863708e908760a580e704391706058860305f2170437e85c522490a465e8854905220a3433747c9826a04e409d8c948917093412b848a8d2300b434847c181b23f84248904c898b03a4318841b0989141627480eb0a091ef65ff8d5b032a33fa108c21103911eee81b8ebd1ef51ee626686551cd91ed66418d6102e62dba3d6cde519c6057c6ca476d82161dbc0c7819518191d8e60f8db304e236ea325c64f0c96193453747619b36157c6b4473782ce058464c471b81b601c238cc71916a6034c5a04719819e032c64f46899c224552251c0b10d11126e251849b125d1c5e4a3891f093a24aa37ac6f50c4218746cf46f59af6186c6bf4007949e27c40038a908de717342e4917e8d7f3f7c0f845e39b8636a416d8c988bbf01bc03585148bb317fc3358f81061e193c5374589852a22c42ea45858b0a27fc33989fc8b0b27f433f853b13ed0fa6168833706350aa60328316810b183c11b839103de3d4c1f48bbb010a0aa2270cff70e3112a609783fb09d2141a0f5c62101aa12a208ac12f0229044e11b8f53072246240f540058c9619344d785370cf226da000c1f9000a1aa405980010006044a171d1270f45082e1059096821f01fc0ae402f85c600bc1aa834f0f6900be171802f021e19cc29d87d2821f14bc339853b112500be171810f0f7a00bc3dd85410ce61f4a017c031005a13843dc8537005e1f043e484e30bb629d2270c5e5102e3c7c333402f8a6614dc21384b70bd64524233802f0f81043e17184e10cfa222c2c2886f0b12217c2998427096e17ac8a48467103600be407802f09ce0f940878e151cf2096c1b345898bca205c38f871b101a221a2c2c5410ce6224a270c02b005a13840c681ab0a7619cc3f844e1806200b435f873b09c619cc29b853b11490b9e2ef8815181d0b8e17182e711ae161440588c3111a00bc01885e30b121d842704585901e1eb42c285870fce0b042d3c5670c75161e25f82c30c7516163d6851301f621dc446850b113e133427e85a50b6e002c40e87fd0eaa181c47140fb8bda209400580fa85cf161417388768b0b203c285889f0ca2223427e83e509c21cdc38b8f1085c714e417142e78a822082171c80f10ee16142c385d9113e0b9c42488c30b4e235c44686f50de60b8c41946f58ca200bc0188f8b0ed63adc2c48f1910ce178c0f1910310160aec40f45bd9cc218ea1d1c3771f010b8e017802d061a0b3c17142e790ee203c2c385d9113e161441986510f5a00bc01688c30b4e235c32f888d06160c5418988090b7a1db44338eb70ec614ec37a88e305ce0e8c7c0476d9f763cdc30588e322a2207a2dec02f005a16f22ecc585101e21dc2fd802f005a14fc32f88e30616192c41987eb06fa19ac2dec7a50de20b9c1a687ca8b0f21dc40788c30b0e1d643a0878d113e20c43f54587805e00c42c34585901e21dc2fd8031005e169446187eb1062227c1f2878d0ece1db43ab8f570b0a16f42ec85e10bc611dc46b8867101602c4775881e906317ec018802f0a7e238c325837d0cd61e9c7c58586904319dc471481d8bf22efa3d7c38b0f5d206e29b888089c300c401684fd0a161384266889e901f203c46548159f0e2032407c815101d205e015803120f12056339853b11a1203e33f88ae901b00bc0188588839b3a8c21c8bc08017002c0e64429801610a2259c00b096520260058f76900b002c7b443d580160f52400c00b1d951ffe00588008fbb002c3ee47e780161f9a3fec00b11790c2600583088fef002c79147ed80163b3a013c00b004d01c600580708fd304bc8c2443d8fd210f472484391c8910f621e8e428fd32e845cf843717391f9629d81ba8f9b015c0db47af83c61da23bcc60721611da63218f211f01) (ReplayFast.packedGroup 6 0x163433d86f516ca060463c46f582de05ac5a046e58466414230fcbdf167a059c60645db82d6176a0e3c01d038e1e3a309cdfb077e3932148c861052100360b9800c8b833b1c84c459f8a6214bc4c642918522234a28ac91f02c2057c5a444198832321c4ff8d66883310644ff816116a510662cf8c9e859b1b9413d405f859a3ef402f42cd8a760b321dbc61b0c4238f21cdc3bd076e34ba166c61907363b1c166439b8cae0e6a20ac3890b810e6e02f85191d8e177c20a842700be0e6c0dd84190cda145403f88c3210a415a28ac4b9201d106630c866f0c260b2c20c441580be10541cd441992b621a21cdc1bb00be106428c839a883310648be805e883306ec02f86190cde146430985df1d8e0b2c434881b099605ec1dc44159d8e11421cdc4a107710d0e0c18a7502d6357a02fc53b00bd0ce619c88f706a6245a02fc6191d8e017c166c547213108ce2f782510ba9050e494839a80bf017c7818e131d8e1fe42ef82330c320b340a186ad10ed0b3686a82cc8287017c7948ec70ff208cc39f90d50f01017e32d81430bbe186476382cb0e7e1fe4119805f0cda105428f844f043e358c11883690cae21a413a87050f960d0c49a44159d8208ca02fc1430d3e177c30c8ec705961fe420a8e1300bd105633785d11e2a0c0c1b08fe90042006c0eb878e82873b1c39f87f90466151c21381430cda1dbc20c41439d8e02f430c85df05961fe43378fa3082a14540a1887684eb21a437a827502be187a3c0c36308311dbe47183668cf71e042c6816502f62cfa2edc18103062db229ec16702d605a45d944df8bde099206ac7d301a9126e3df89e2883311e41dcc68111b10eb63b783ad0322212a1d6cc09031e2fca148c3b7076236d2119c53b0a6a151c119849b0a7a186476384190bb61cfc2ef84df075a0a441658849168d0eb630c8ec708320ee432e83ac84671cfc2a386191d8e106426f853d094219ec05180a916622e34119808304b219b42ea44df8ad2137a5accc431a5a066c6be4b4f851a2f420c2cb87030a37523b6ce3f0c4219ee33d876c875f23441d78dd8968f1dbc4adc67d0e0921de42888749067058c0af8cdc903721dc30e881a902f123480a47859066187440b453d8e7e14f2265c4cb16b114f629d853c87671e141d98191031e2fba428c7bd16e22d1c5a788508cf719ec4ad8c9e96b70954832453d8a8e14f2265c62116b5106620c84ca8a7b14d45b78ec70bbe186416682cb04aa094c12b824d1e5214f25c6c66f16ef173c28e467b8cf61db25b7c65716dd2dc631087bc96632cc424d4b6f89be0ee630c84c110d21c141dc827516b2176c0d7900c8773186426083b909352d6e30d8e4c96b3392430e8eaa969f06440c7862117e52d1e310876e8f7b1ef45a38191031e2f9a5a3cc13033634423e1cd2d20ba35f23b7cd1d183e066c6b3461f9066187c40b458d8b1a1f0a3b6cd9d19e6057c6fa467b82ee059464344d18cf61db4268876e9663188471f42758dea21a4598815f0c3a33d202fc44710e9017602f805d04ea390259dc33306c52cc66bd8cc302be36ea57ac3ab077a38ba576ccf3178a059c6ce48699bee21a2548c19703322faa53ac17702fa05946404a6f9a4206846114a4f9bc234740ce8d66935f293c537817d135d29be5be81851b79293e71d8db702f62e6a000c12d0001029603f80a48dbf173436f48dd854a3f1436f48d191a223745d981611b1528c60b8818516c923460b1817d11a1278e1aa835113c527f60be817b175d22be45789fd02f605dc5a34a09807a353a472c8e514123232494c929171e05845a34a0982e62dda4ffc15f02e62dc245ac8b517bd27f65d0817319890d2e12588fb0696242a1dcce3f0c3e0ee211ec23d004d27de6fa8e7d02f22f124d7c179174109d613a8e1892eb05a46b5495b82d6359a000c2ef000124be14382ca907b00f441e47f1808200f468d467b8eda34322edc8ef0cf623c21a1c5db068502be12b80ae8b1b1e04645816116ad11e623c858d0fe2431463c4929971e31f248fcb6b02e631fa47ac33b06aa2622474c1b303562612472c15f02c22d62471c6eb06c123760bd816516d9236633e894891a305e45ba43af971605b46b5405f80be01721d6c3af0759232e0b98177178122be6de88af192523260d581b30fc5231e7838304918b093c12c85d49187118c05148c199ae057c6c348bd917a23040ba817d19f12306742817719b922f66ed8ca5030637ea38bc5c921e1128645e84a10e2e2d040c28ca2917b22f40bc817502fa2d5a45ed07702ee05ec5a5471783063c245c544a197023c2464b43b9877212846d1815f19f112860bb816519190ee61dc8d6d02d637ea24dc6190e2e126c250891a912732945c681671ad9103e20783f08b3f059c5c3459b8b3e4304449859a917317bc23348b582e605dc59e4089811202fa457c18116f922b63af897506e2260236cc5cb0db11f863f08c8f192a0b5c64b403f808200fc01d8c34914b00b4018802b169d227e0cb819518a920f6020883c912f309469181a11bcd22566348c9903422f3a447c88f1cae35141778e28911f223c69982eb1a4d223e17682f31c3d1fae17682f31c41111e3f5844690d706746af4853807a223a1d9cc05032a34121d7c3af1ca20ecc71843ad9b76371c1d68dd4893f2fcc24f8d448fa7))) (q (ReplayFast.packedGroup 6 0x32340ba8d6c8f6b36344198dda85eb182c15d82f48e6f1ed439b8b8302be2d3201ac36d00692ac664a8b7f02ce357241fc3bb107d072611d81c88003031c0004a758b96173c31946938d2638da253c46f094d293e2e585cf084e419a03cc0c300f128261738839194127fe5048c98842b00b40158b4a83ab08540ea43fd93fe293a0cec19d18b235240cd8d94833b0ff4606819d17ed28265e7819f18f122264448d691bc6067468f48418aba2822349c6931c1621045d4496792ce378c4b38d69033e3082537c8b10c5e18a476148a191420c0a530c5b122cd2406480914c9423156468e4a098ab2359a4ffc9ff0326063c6a249ff9b22065c68449fd8322063c5f548899c3a22224b3c9671b26064462b49f98abe366a4b3c1930332302a249c967092508ae1158a6f2195278e7d9865e930f2e040b78d5e85b34034558904115d10b5e16c82d71959259e73884d509ae334a4b0c3dd07b601bc7f2495b99c23a22494c0e9125104ee097813a8e37038c38d902a827704ec689412b826e04ac69a49298176231438dcd6303a51ba638d86e89197040c37a438b8c7a24a41c7838b11d50e061c088ca9253244c1c488f2923f038c22848cb8d0638b44e643818d060e0448f427384e6232a48fc38d130d24060cb819917e9029607180a491ef04b468f48d9958e288c56f8a6b0f5e2bba469cf75070e450a45acd211be213a46fc455b85a20cdc866454d8a9a156a442c36f14c11c0638089b8905f20bc6ab48718ce6252a19cc49b0671156e7408dd90ab639f22aac4bb096a01c22a8c06d1b8915362a685510aaa39ea430c5570a9e378a417c5530aae153c6f9481d81e643ca40cc4ad203a420c2e8824f05e91ef642f891e8f6316d4469454d9bae15346ea471b8a9e155c6eb46e99d0215746ec463f8ce62a622cec8b51845150e0e986388a1f338c6ca8167177109ce31f838711ed09be287826f04e62ff2287cc0304e235d211ec81d197209c45ed40f781ee457411e8332856b037415a450d8c0e0bd21fec19f034234321e9c3fd08063a52115c22b032e065462c422b9a9206645fb409b813608ac287850d0a8615141e9890106ce0b0415d8f2f0c821c6c40c873f0f8a1f8c442882f10e202c40d5904487a71434287822b0136150c1b183d30c81150e2a2809b10c23cb458943d3917619cc45f409b87a6026c115850f0a1a167402a85450dd2150c21f84c30c523b041938ee88dd31434287822b07a6026c2ce80130142006429a8367084e093425c8fb120ae3e8a2cec64106cd0fb633989a687a715141f6409b8a8a19e42ce822b0a1e1434480836305820aec16186410e36026c1e9839f0fe601140ae8446857b0af415f80708c830b0416180708b3b21842ce463f930e0e144b343ed8cf20fb22ceceb10cf22c9a27ac7bd07760efc3d8422b8a8a08ac2ce903115d50d7e1b8837b12c109b61bc9174845716744ad822b0ce62ac4529853503761cfc38289490a5a3702115c35f12b6150c2ce8929066a2c545698ab314aa198446c85e50842199c3cc87910e42278c27a8091161e423411589fb207614d40dd8f3f145a14746de826d213d08ae1158b0886bf256c2a1859d12520cd41af897506fa19cc2868ab1152e2b442ff863f145619045868579061e1e9c7c5907513f217b481d822d13ee3f2c583914f04c5190627a80908c7f10842ff8229016218fc58685790c821784583463f900e02440ee83df04fe1ba423b435f92b6150c2ce8929066a2c544de8ad315662a6446c85e506de18fc33387990f221c843b98a2d13c640ec1af49e3956627dc24c84411611256e2ce8929084e1a344ad89fd225a1cfc4ba867303762b4452987051292278c51549fd92b624a42ce84f5012225d4339837d152e2c3418787a31d7627f40ab894893fb3d74529495b92521a34213859d137a2b4c4ad912d14aa06ec39f8f3f129628b44f1c0fd13f9256e2ce89290d1a2b4c54c89bd066a3cfc1b1894b1dd61f6c516459d8cf2278c0d7859d22f214d40dd873f12b6328a2cec92906c2278c0d784270d1a06ec896867f0e7e2b6c2ce8a3713fb02c45e78c850cae18ea4fbc5cb0b9e18e24f1c67f139d25d633989ba92b719fc2ce4449889218e2497c36d222124a6430891f9d623d22291c8fd121a249c115894e803b007487c43418a460d0247bc38f1421238e8b6858491b314ac2918ab291a71a8c00548cb953e27341c18a34914f0a3c1cf4285914e0a12212c467084a422a141c283051e1752461c3bf15e9225e44b8c1d1a36066c6b24897912e301c0ca8d06912f06440c78bf0801b057c006488b82ee207a43cc52d172121de106892e90d304c44454835869a3a1a173c1311069034e069887880130b9c00440638bf6018a2ebcd2b0bae2f9c0cb8c1290c3151442f484b86f2461a418c897104220c2119cff704651b5e1b786d69093010450447f999de36640b38bc08fa72d740c08c688f972ccc0c08bce8f030bb41758d288edf2f5461c82db184d08ce1198ed68b3f167c4ca852d134d132e26587850302206a062c0c501a2310a33dc8cb0cf50d0e198839e82e31dbc1a181711946058c645417194ea05c463c43438ede0d0c0ba89748edf1dbc64b8a7519b51dbe1a18dd902be362a0c2c9f713fa0612109c21303b51bd681084a08cf72d440bd8cee8b1b) (q (ReplayFast.packedGroup 6 0xd5483748518ca627622e4c9a50b9221424d2c25920c917262e485cb141217c23d7c99d136225a44bf87af138d266e4cb899b135124e624e899c8c9719c432589a48fd3264c3388994823f145c08f4121934e19f44d2411f8a7614dc29c84ef0242047a14cc9cf0cfa273208fc51901ae169449c89bf0fd2196414c89c11392183c7e385b91fa6047a4e4c617073e165c18049c1824642540924299888e0e741cf8299060926fe2e88330927324e4428c65905211fa647689a2824314ec29b853909de04843f442f190a20b22090cb5b066a14642d2851f05e2183c4d189bf10ae270456d8959164e2c7c24e81ab024127068b6867d163926fe08786730cee0b245198a9d219e2b5a4d6c673160d268e1f68981133727148b689ce9303192c33b89ca8c9745b433889c085e317cc2e880d70b4a3f1c2dc86170cb2028c00d811f09ea0cd44cd836106663d4c1b483ed0c960bc44d943ed87da26a2178c9c9138a273c4c0899f05e2303a4cdc7a70f463e2c3b5868511ea306c4d689bf0f1a266a47ac9a3181e269a3f4ca09215513be285916487e70fcc27746378bf618da004c5310011164e32885928a07032428147bb87f61fa237ac6f502e114161fd8504870f0e1c3dd48ed91ea23c419e88ec96a72f445a782bb1675295e5268a4307a2295a589c90b0cfe242245bc8db0cfe22da285c6731625026e285809a9693016c02a84c2821f19dc339895481eb03d40874b458c1640ec85548e5802a015c082481d8c0e2072435c6070bd62104044cd6f011121062468609090a207676186388fe3189c89846a5890a13022eac01f0d4911262f584490ba91a962f586a51fa218ea2aac5550afd150e2e885cd103912c65e48b531b410bae303854285cb0b9417682eb16be33f40b08d0e85cb1fc41778b991b6205846ba40898baa0b9404440bf817e0b7425880b6885b10b42a447f19a2e2d840b08d028083010401e8b490fe11f4e83d82908f9733cc0bf8bc48f931f24293852913291f264c88531137516762ce87c7033206843e9822a8b3b16743e487ca83272d140c9886b1a291d8642087608273100457f81391e2615645b441c78bda181c83380e30ea905e60bc8aff11ca21042ac81c69043316c4108de696db11e428c84a084df2db460b423d84de057c11e4b4b9a0206546004193832e064c6804b459b9e34e40c78d828fd71fac7354ad39d8215422edc5db169605bc64048f78bd642da33dcad30cf632740c08b8482732d14789412b827204ac47b8dc896d708140ff8e04902b03cc087417996fe20540bc816316e52da60b48d68876f0edc73f861d1c7107ce2028f6516d107160e281f28b3300dc14841ed83da16624fcc2311ac5220e1dd8e3a82773f1409d417382e6220a472c55f0aba2f0c0b089f882d705ac5fd489391ca224a5b3c4190ab2157c441457f8b9a15fa5b2ccc11c5e0b6c7004b4998e2057c6834b458abe15740af8d9a9273038449c90668b3316648b34b2f9e8239aa3f5cba9030233423c0c7eb0f0234da518ccc9174a060472947c982f605dc59744e181c61382000c0011b010b9e0ff820503f237f2097c2e7025d08fe3e4823e9413094412e85d4930f2ecc5b28d8a91a3288c3398a2491833a9c67984d91d3100066868c0d1afa00046bb4869a0aa21a40b7816b169121a65b5818118fd04ee116813b04c50ebe1d788d11462261a41ccd6102d63262097c839141204bc6344407880e2e0475484031d2d05ce0b98b5502c232220b9c17302be2dca3e4c7c9168a058463d47c982e6057c5b3440196de23021ffc3ff1be610046f543ff880a0ffc6f64407880a101a09dceef176a0a7a09bc8690f9204da09cc13902752dfe6eb8b7f1b112e1e036810491bb3e8c46e41379b9204cc09b8ca0880f0ffc2038e9e970310042048e9a93b3373c6c1815f19a1092e12589d8826304c464b81351bad04c609c813119b123064608dd496ff05845d84b7d975e361c0b08dd4838f05b45c341c5838a071a5b8c5950c2d2dbe5b7816302ea321a5b7cd6702d2327a329c34d0ca51ed641987b48d2b101434a4b6d97b2057c6004b69880a141a49cc0e11272113a5b2c16719b51b9622586e48553019c154465386760d5451f42798ca609e25aec05523052d4e0b38cf684f317f413c4af5859e0c3457a4b518ca246325a6cea719e205dc6f9435785a20d5a5a3cb89030232825a0ccf71bf205cc5e44b3f82be2f7a4f5cad514922a944f5868715912cce5998b3f02f605945b44b3f9afa05845d04b339ab636f40b78b7c962b2e9c58a817b02ca2daa58acb151ab92cc65988b3302ee059463f4b339cbe333a598cd5d1b9605ac64a4b1582de2dfa457c8af075213262c683250f8d0dce26684c884f3078c1b982cf061a09e2589c67715791a261b985fd1ca90d5e1ab868888cf12dc2f58466961f0d3452e455b8c9a0dc42ad8f808d1315dc0e886888ab7156c3d14b078cee2bca43cca370cee28ca2e3c5c710f11dce1e884c889d70f9427544ef9df60fc2178c4cd07ca19443cc87970ed61d14852878d0c860bc42d28c9109dd170e263836d0b861dca1b5c36b21ed2bd632a81e306e6393c321455b899a156a558c3e500c5145628a8ab0810702a476b871b089e11342f5808308c12b4e33d8df0956708dc87f48339066058c0b48ca49067) (ReplayFast.packedGroup 6 0x1043d287a3017e2d6c39d8685019605cc11f889303fa42a42d78c0f12e223d407e84e28473265c4e789b3135225cc2f28372806f1464003803706c609d41c28478806f00dc0068143853219dc0a1400d85aa001c00685190a2e09d41ab82f504710d5e19c836316da0d5c05390650baa2d121c2c0a70152007c8714275820e04240118274801b001c16a83c5012200bc29c85190a6e152c4f1803707b63ecc4b083dd1f9a02e42f682f50462007c012863b0b0e1fb41fa812f0082414c5a98fff019621640b9823f112600340fe8b2b0f661acc0cd8cae8703210424b42f185ea0e8216ac00705aa0e0429b853905e22bcc54e8b2716022b5c2ad8a5885e314e429b83cd0a3e0bc21c0c2d5000e0f3428f82c90a6e14e4178c67715822bdc5828adb099a107438f873b0e62297216ac00705aa146428f83c50a6e19f40d583550ce60bc455f8a9f1cde042c1b781570f221b140d142f1835619f43398a9f1606055c65942d58cfa0b2213ac06d07ad09be32385928487066469840ad988e30cc1778bec807f11e406b826e800f14ec29b8007007e09d4331851f0a7219cc49d89250f9e250447889310c9a17fc1be866b0f4e1e9437380ad129a1cec3908f8b084213342bb85e107a2306c75b84410eba3dc426e844509c60b5410184050486140434842759286146429c893311e6256449385e5127a147c4a781e1221e2464607916d0f2216942e1863b0a460aec48141e1929e249c210851f03c23d4c48685230c7a0d3c2f686030162303c47f879912a61b9c75c41e18fae147c48981e112a616c447f88070cbe18ec7958219205d0786088865507a215dc21085e50cc213342fd83e50f72164c3a3874303c23e2c39086e70af61ce43228eb71836111405684e31962090c2d481350d21077e2ec830f125901ee1aa906c800f14dc01f800703be146429c851700f617b481d88ff108e08e44e7899d11da26544e1898912d2234c2f0913e8473194c1ff409d9382111a03dc5390a320e041b1833904ea01ec1ff82f110ba182c7da823506fa027432c859917260bfc23c80d7014e419411c4275873a09d47b9809c8703269c4e7899d132a270c4af8989084217fc2e3407b80f62b020efc007007e147c28b83810bda40ec47f81df134e273c4b88995138626c44b4881301fa0f448a885e709c5077e28c85ed11fe00bc28b8ef70be640ec11885390a960a14196833106d2077c7e680b90cb20bec09784070b0e18ec05e8b5b10a6224c11f8173019607f428a8f6683bf186432f87f103be2b045548aad15462ae4409866b099a13aa0efc65f0daa16941c288130cd61e9c3d48f8b0ed61b3424d858f0e5a287c0ee81df03560c140858b930eca069c09b80d518561d8a24dcaef18362c5a1c2cb05163e2c9457b8adb03560f441f28de8870300dc01f410f8f5e273a03dcb1f140a29743438af6800f00fc28f85190a2e01ec003903b0ca60e041ff899712c625b44c1898d131e0e1408743818bca199c3cb873b07fe19cc1c043ff86c20d5e1cf884b0139001e03d849b06ca146417885b10cc2001c3398aaf15762adc4f38a4515122aac266865106ad001e28c82f10b62169429c851f0bca199c3cc876b0ce6001a13ac39d04e90bc632f863b1f9a0bc2003c9eb0a16001a178d06508f109d61be809c831b06ac6b0409d83262e4c4ec407b8a2e14e428c86190a96147c01b82410bda08c481d8ef711fe17cc196833106d20cd417882750ce62a945578abb156e29145558a1903560f9460780fd01620ffc3cc87910f361b9c36286c108ea11dc0d2818d00f60272178c5190a3e00dc11885170bda3bdc47f8331066a0cb41b485f30bca199c3cb87910e761e7c1788381000a19aa1c0c973135227144d980fd07a2138a178c6730a3e146429c80370462145c81d85ed1dee23fc19883350bca199c3cc876b0dce17cc17884210702142c2d2865f0b0e18ec7e680bd16b605cc05c851590b213641d9450ba2da2bf43c68b1887032b845788edb14490bc62f28ac9159a2b5452484cd0ee50a161d0832c806f14641b38f9b050a44741988b6d0b9a15fc5c98fcd11fe00da142c3671ae509d6339899683cf2f4408fc0db0509014e1ba8ebe807f00fc02981490211014e01f853b0a6e14e402980d28173373419640538a3202e40f383610ca6047c0a182751e16014a13ac9ad0ce6296454e8ad70ab62c020f3c0b90a32047c1648143939619cc4e6411f8c3609d42008b5b083102e628c88330f6a224c1b08b5b04ea0b244e589930c96273201fc03f0a76034c29c853b0a32047c5c98109020e019400d80b90146079c1b0839d0ca6111c5be82990286142c1c08ec483cf2e4c7e6810906063f1c844839e823f14e429d811f0212041c032801b0172145c28c8b930b4a35cc196833506ce0e8409082f10532268c3f4412184ae0a0a08fc519172616947a981091f9a434c77182f10242047c14c89810fd1047e19a8290807f047c01f41c386fa0ddc475403f8a96146429d8539007e11e406941438ce224e43f4410f85a23b2201fc5170a32229432c803f01a7043c8538958807f04dc0b984190a2a0d841b383bb065a050c12b80af04a610145a7828301a62dc430b83a10b16165c174823f007e07ec79d86971ece1c0c36d83bd0622079c07e81c3191d047e2e4811e934b))))) (q (q (q (ReplayFast.packedGroup 6 0xa4781898512ca01dc4b7414991de26ec23489ab029226141b581ca829326e423482e912ea26f403a895d1e52259411082ad0292003c4db827912dd052647789bb136a01d44ae835113221f248389039181d01d64dd8975137a26e434d81bb0bda181c3f1807505c2027c527910909723ba450488c5073213947d3829080eb23bc1aa8469135625d44de89b90a8e26640dd8149136e0f944da85ed0482181c10686330b4a1b543c680750ece06c434288f70f92303a106c8ef06aa11a44d58975137a26e42a38999037605244db83e50482181c8148075036219ec1b084b90aa204220d8c5ed0c0e145c77b836080eb374c5d681b100ea05ec6c285191cf105262a385ed012216c440383cf11fe0834161840d110e166c0a4824d049e2db2234c9750a8a26f2233c48f08150d5e1ab848908d1107e00d8b868827165424786d4856b121415a435788fe102a187c4850ac6104c15a42e78a5639ba160c4bf0ea90896268832520c507de32a8356823319cc55441018ad618ea064c11909f502b657b830f15dd01061df9048803f17ac21186090d1a3fdc4628fc0803314dc29985eb096e01043c48019103219d200cc4b7044a15d42139137096e14ec112842721721ab40208575003e00642d2901105ea07dc06483a1015a043c080867312d5040602e83ed0ce614bc05c40c98c4e2312056c01f096e010400c82250aea42e480882f503ee09042f5853b228e109c35687891f22037c2d2802f0c32152c3d89013082e049c0a5802507423fbc05680c9141619cc50640c986f2107c1608b64815b20f44478375015a032405881010ff60b061dd86aa8193032446887fb05ce0adc5bd84051d19089632b80188203286c5628225148d007e00f84b70582040424d42c18aca007c37141c580ae01540db41018ac21b8a038c6730fe9007e00c84b7003e195c24d401f803216d42db84b70082037c080801f13ee0b0403887dd027e0c0c18281c522fa44da230c67315910b062b2801900ae040400f911701be12dc3d890588203037c89c87a0803f006431380df0b6e0b1421388c4803312dc2f58a750a66118427184b714ea14cc23391030032007c0f280e10bd618cc30585d11e6e0b04162901121b20d0c08042c1a20612dc53a853308ce038400c82c10fce128a00fc019220612dc53a853308ce03842f584610c6613ac00f82c10fce197c280c14b19c9007e81283d9003e3fea275c4b714ea14cc2f5846109c7016c35144a39dca197a00cc4b714ea14cc2f584610aea128c00c90568947440c25b85330aea144c288864114ea119c2f5846107b2007c7e0441f947219cc51d43538ce61f62175c67f11e10b362af8d1e84f7105c249424986da0b3449741cb95d2128c8188aeb0d3609244f6903115d609ec51082eb05560acc573860721f6072c546903115d609ec1758a2105662b9c525839314d2169411285b115c90bae5258ae920622bac0e58a8d13420e4c5348369069e0c341758713078206ac49b42eba0622bac0e58a8d13420e4c53486f709d5092657484a3126e40c45758ae30d36181c574835303962a341248799181e147c16c85eb1dd23bcc79c424983962a348188aeb0d3626840148a6906d209ec51082ad04421b8478782491c461a245538ac315ca12b4020427b95d2072c54686731e522baa0e5ca4b03962b9c33e8ae883970cdc1688ae90ce62bac34d860715c60da40e58f030a02288436e89a109c624bc114903d15861c2c4f680b10c063c3c373876b0bda09ec20f854505562b9431b8adc83972ba43398aeb15c61a6c19b82d1063229a4186850b0e121bc47ca8ee7039627b41cc85ed057608b47e482f509c6098c2da82eb1f95142e574867315d61a6c1b48607066e0b444978fad144227b415d85ed0a1a3f2427183cf1156435487a450185a20cdc263892f14423c0c7be44eb85ee151456e44e38a8e3df2251c67d15cd126e0028574892f18147c78f1b0c6911ce4618473074e0ea46da447391863e72222c3bb1661110643c86730cfa28d220ec6731425101e339899e87ff15fc15143f58cb60c0a1edc56100090e16339890c87030a0c31c43738bda3bda1abc64905ed0c7617a903b11622eda170c607038e439216ac8351eda0bda14cc6f105c10a160d5833b218d09d616880fd063908fe07e872284730c8c14840058ac600120f0c6511561035e1c784a281972acc7d840bf990a0a742c440b9928624f4489893311e602744a940058a66001204ec7b91e2e1e32020c5eb11fd001629d8004800f108420e849d0e3a1c9423940058a6e147c00380050082027429c86731282245c49d89310ab6242a04ec09d0a6e250a04ec8f3127a13344ac8919078a034c04889530ca2443c36b85bb05a22432020c007078a001429b80410a72024404e8673124a250449d893112a223c42ff842107ca0df47c087690f4e1e940ee86e70e8a11dc3dc80ab016224445a1863c813b14644a1893d12b223cc0f089328083001406940378c1217342e98380800b14ec002400d81ae0272002c037000e003428c800502860bd41e68537073e09d41b0823906be2142002c519006e08c40068007079a152c28f81430c3217b417a88ff005e0f1413a85370a2e269477b85f304720a14002832d0662278c1b483db1f660f7405c82fb0cd6007c31d83f5025e) (q (ReplayFast.packedGroup 6 0xccc14f835d147a08f42f1419181e20704223415f895a07dc0dd83cf00ea111c27b8967045e057c4ff81cb0a6a136422d8ddc82bf01d40fb84b302be06445ed44b383ee01d40dd822f079e111c27b89671906072c29a84d908b6363a0b4c16902c605d464144ad80ea15141a343cf83ee06ec2a280750e6e0d1e1be837906de0dd45168a991ea629e20fbc1f70772251a169c36720c107de25681f70c7a0b4c775903b057617b4305869b079e0e5c17a8fc91156106c46642d380ea0b4c48a894903ee18f447c869b0a8a0e5c49f890f068e1c2437d82f712110b4e0fb863d05a612b20fbc4ad129225142bb84b3122a00a448780750cc224241678545127e07dc26681ca8967252443889451292181c114833d063201d41bc826b037624241b083e900ee1c2c47c8f0f0bda151c044892b0162388c1df8c16895b252c3398948836701d40d9821c81ff03fc20ac61901a509be20a811107ca09ba07fc53b0771026648d864312450136498864312a1000e01e820105b61a4407f804d0d5e000c04c40438d42250c021853b127d128e2b88004893f0aec11690ee891f0d5458744698e7e3f5c24d443f8cfa2a82214ca5b0cfa29721acd16106b1107683d8e6087ab0a3c1d0437f8d0219fc54e435d86ba107450a435d8a76283c33f8a1284a309440e9435397261cfc084810709f601b468c42678632212c85e422f8f5a3d1441c41699ac205a464c41b582963b9473080d9036a441a105c22f0416099a19bc74516a10c2605885fd229611dc2d28308863702c42fe83e50f1a11d423b85a509320c262e28e250c750bae83090bb06cd0b4e1ca869a82330464555853b039619fc55440718b0e01c487d42cd8cfe072a161c57f038a13920ecc1d9113503762e885cd01ba2de210ec8f1043a19cc47942bd85a60c6a10ec2eb043714ec03a4037a03a12b400f80370dbd004e0098554838b004c10e41b980260af207bc01301ed062e009864081f7004c07d408b8026022a0c3c0130b7d057600990008293004c10d400b8026002a082c0130851032e00984b2812b004c404407180260f5202dc0131fd90166009880080af004c3ff405580261f72024c0130ff9011e00987f6804f004c013404593f21c42021c67f1281005e00b855d1421005e1668d508027005c0098522802f14ec009886709d6238200ac58d09420c942ce401380aa1f340658071012a005c1a9805700aa0054009805900b6011445f85290086028c436815d0fe606b428c814917163cbc04b8810808702540c5887f06a6005c02288bf0a5201c402b8055002a004c021805900b605743f98427035a44b441480b10a32308a022c071012a0d4c02b805500920054009804300b2016c022818b0bd612dc43f815d0fe614dc2998427115242dc8969171105212e4058860511aa0f940d58c1c808b0d4c00b809510da14c4038805700aa011c00a80130086016402d815d0fe614e443f8105168620a40588045064a0d540d58c16808b010c0228186820b0254021835300e2015c02c805500b61fcc00b886d0a62011408281878a3208aa082c05700b2015402d80950fe60d4c03880150026057400b886d0a62010c0228105064a20441ae851920c5041604a855b074101c602b801506a604140228043012a01c442c80cb107603f444c40cb8ce6005a038c09500e2005a04ac01706a6015c02a853b019606e40e280950a160cdc0c383610586431a0e2c3530a76015c02a81b90d36181c00a80130a3605741b983250a323b5c47284a0812b14ec065833700ae01540dc8095002e0c240e28468866f23241a94309819614ec02b835300aa06e400b869b072a156c0c383630509071633f88b3203e2112065c53b0a2a005e0248353038a2d7404888bb0366011c1bf848f0a36005c0658607066e1a6c1b9850d064a092c6d740cb893e22ea00bc353038a2d742478519002a146c1bf805700aa011c009805900b600a421f8309020a45f400b80cb06521e3c5b6448f86fe012404881c51176123c01484a2891f010c1a981c5117606cc3f7804516ba11a4223850d072a128a234c047008601142b1437f8fde0d4c0e28b5d002a004c42d815d06c20a120e2c353002a004c02180450af6216c0e2815d0fde11a4223828506c6156c1cf837f0a7e123a2bdc05700aa06dc1a98047008615ec0a987ef035614e443d85370a76228c473864d1cc617fc41186cf0b1d15ee2bd87ee891f228c2a0848e8b1f2d0c426457b86a6010c02288e51122216407e88368ac7343c608819b1ab1156e11682bb0c1621f2247c48f10f513ae33b867311b50cde1ca84ea85870b0c2ad833710b5156e1a782c28a47218c45b45158cfe01d2286c823119e078c426450b87261eda275d1890de6435a271c7a71f01128e7bf849f8cf2239a1ffc60b07fd123e1f288ce86a70d4c3e842ad8c160ab21bfc049008e18142d1435386fe0d4a234c0490086011444b437f8a7619fc3e242e18f7e0b821b5c6071dd10d463008f7a85c30b84329891685c30cf41a7865312090b0e41b833d10550ab62f682f51f9240ec15d83cf1156106c3c34037950200da13cc56507b5093682d83d6841b21bc44f849e836336e461e81911af105265a4843e80a70cec0d5815706fe1c1c029405f8a8a017a03ac9bb0cfa01d44ae8975137a26e44da814912f6) (ReplayFast.packedGroup 6 0x57e7d990c90c750126024863a819b03340639006819b30ec0668b36826b25fc4bb897922da25f2099c18f0ab23082047c14b011d001e2fb8006825b26b442b411f82d22762049c093165d047626484a0816b125405a41178002187a05dc0e1017503e6074811e81df0df41af40dd8ada128a06dc25f0d2502d606d881680130d6c00440b38166155c2a98dd4816737642af8e7c812f3a3c7498d4919c63a2c26c8504811f05342d6405980b2061c32f403b8f0200ea041ca6d150501ce6b1808280d3176c4c340518002362c0cf8c4e80031ab4000810900ca3f8c28e404b890e162406e847c807738ac3c08d4905de3962000c0010b1a00ec028804b01b23b940dd886905da143c29c83bb169e1172028cc7702ce2d8a025c0010b1a03647ec81b7037605342a584b100d2059c5b1804b1782409c3a584a88097163406c804b0a1e0004034853d1dca21a43a8805080d3163406c81b7029a12c4093905b1fb2000463b80ef00d2045c81384e7011d01a60008b5702da261c2c680d90096143c7ec8c771dca21a40db814d096206ec2a587510d761d4c25487f900a30144674848b169d012e2c6804b02960e9c434404b9f4a1632000c58d01b206dc2c681bb024e163409f8d0d19162dd400080eb012e045c35d8753029a12c40a58869009601cc03440978b1a0534258813f1a1a01b427384e9011f1f043fc407383f608046bb8f071ae1012e2a5804b0a0d01a6093858d027e34346458b75000203ac08b86b9007a0534258802b0d6a3f741fd872b15021fe2028c3bb08b9000607c808f02ce04d4000403b81b23f62000c0f9011e16340008269096100060b380f9011e1634000815f020e343402884e7007501460b380f9011e1634000815f020e3434075814b05d21d6c6b8861f018601443bf86b91f12368c0e28aed080a156408a403b81f2023c2c6861f00a200ec27480b50ff211b40dd840b0ad61cac2358aed09b210e408c403b8252059c07c808f0b1a00040a582e90eb635c430f80c3007601443548f6f0d6e01a4258809715da10147308efd03fe1172034c0f9011e16340b3802d037e2bb477280e508ba197409690a31b4500060b3808f01f221a42c6815f00023f6468682ef1aee187c02882e920b61d440db81bb029a12c403486a90ad601ca034c16705de35dc061803b00a20ba404780f9005a1adc811877f048e0582000c08f01f221a4099858d02be187c061803b00a20ba40b3802d00d2019c07280e702c61174576854b025a02cc6bb800104e23e443a684e70d5204747b184b107f213e43fc40b381f2023c0b3815f05d204b457681330c3e030c01d8051005a01cc3548f6f1ec608240b7868f07f2368c68684b10ff213e45ca4073811e2bb430f8073018602cc7f9826b0ff207c41d08025165105be09980c3007601441748167011e03e401686b71ec608243bf83f902c305846d14163811e03e40b7415f82be023c07c850f0b1a052c0db808f0b1a03941d4845c82bf023c07c850f0b1a21a40af80e5074a11720afc0f9011e16340b3886905da3f646864051811e03e40af861f018601420afc0f9011e059c09ac58d01b20ba43a881b71dca04fc4348d0d05de0bb46bb850f052e1afa028c0f9011e16340b780510ad212c2028c0f9011e059c174816f0a96187c01d858d02c6063408e8d0d0ad62bb40af805108b9047607c808f0b1a1d4482d813502ce00b409f8107023a2014730886900462bb422e820521521a546d184d9082e1caa0c6c3750a1d05be0dd858c82c7139c17481111f2234320afc0f9011e187c01d80cf02fe261c2c68167005a03947308ee50376049c09f814d10d2152c686819d096210140b186b30222057a0b1c1fb040235dc6b8828704a643620afc03b005a1a747b3870301fa0c42028c08f01f2059c30f810b033a101406780511aee057c0b182fb077621a20b1c16700a235dc04780f90c420aac2c681bb0a96033c24c80eb025200b4341812d0c762dec35a81618ff2139c5ca415f811e03e40b3858d0376152c094802d007a0ba408886b3025b163410281ff10d20fdc6b8409781f2023c2c680e70efe091c27387f908fe10342b5835680a3023c07c80c30b1a04a41dd886904e207e4016803d03763b942a580e70ad22bb42588621080a014415b8735012e07aa05dc71b0176093c0e9411f8c5236b42258928820f1dc40338ee4812744040bb81831b9d00367ea800c804308040b18da8801b06ec006401b825200b401e83fb22ed003600681f7031a01d2006c07503ee00340dd873701e2058400d8fcd1b85006e03a81bb03ee003439b80f1088e05845c1816f1bca047c027815f032600ac68b803d0042055c185812d012636a41008f630e6611cc03a8447020e0ff400d8bd105ba11b424885b304ae1294199809713c1006e0e782890035047e06680cf1b723784083ca6f0d4a40d42428455023d024e68b812d170600ac22381f70e6e1cfc4448163020e03340498db92242094c17289da820f013c01e86b309ce13a408481071bbe01b40118fe082c708140fd8db9224236c20b0c18f02c22d820afc16d02c62e0a010c1bb03ee0034868873680370b9452f400d80ea07dc0ab81bb00ea1ab40c881f7088e08bc0b4815f1f72048c09289d9001a01ac03280210036028476e842708be08cc0d885d103ea))) (q (ReplayFast.packedGroup 6 0x45c3fc872b08de286c50b83d1143900ce5ac80331a5230dc0cd8d76806707e41388c6518c22f7c00d8bf680633b94002c659000900be1b3834b19b63a0469f8e7909261412002c49b097e12f402a8fcd005e086402680330062126c3178005003218a486f84af0a6e12f41f880490082076c1b3803d0dea0d2a020c49b097e18a400c8dad0c5e3f2402082311de10106002804906c20e64250853b0716025a01ece0f1d0a3a0469f8e731cf2124c1e140319f9a126c25f84bd000a00bc10c80330c5200c4024801909a236b42c6821c8063126c31784af03cd00be24d84bf097a01540028fcd0a6e00bc3bd8fb90092000400c854b006200f46fc8d2101d614240af8dee807b012403180490032152c01e83bf1af900f60768fdb007a35547268ea101a20f1436984e91d4900f620483bf1a5a1f0c7228115078a13a4723403199460efc662402f9f9a126c25f84bd00aa00140178041007900be0248019005a00c40178ceb078a0242020c49b097e12f402a85371f7100f600280490c260014024803d040e080c0fe8e030642386201ec049000a00f4097849b003214dc2a5861900ae03140af80412052162c2d5840908063a7201ec03d0af9010600280c5025e152c42483d300c601047b34063877e392a02bc12f1bf222346de8c230812031c3598f67116a0f14421404d8122201c29b84bf097a12bc02a83eb05020f247d8404980920064026806301220f7c2d880490a762bdc05680570c7612bc56385ff01f5015e0318807015a083c024853b15ee02441ef80710a722b1c2ff80fb093603940a5805680e3018c40380ad009214dc56f853b15ee19340ee86050b62144c2888071012902b602480630a6e2b7c29d8af70c9a201c0ee86050b62197c28985110b4e063c04ac1b913de1e2c511406380920254031853b15ed018e29c8049012a2bbc33481030a6e2b7c328801902322b1c21083e5025216947d986d50f1a018c78e84370f4a396c1d380ac825314dc024809515be006408c84210cc604a40818aef0ca215e431d865f0a2614440dc818b144627bc8a885e907de1e9a094c1030a6e012404a8adf15de194400c8119093212bc563842107ca17ec29d81e108e2169439486e70cbe1d1478e87a709fa190c05684f103ba0da4179830114d5040e02480950a6e2b7c5778651003214ec29c8af7158e17e41f280fb0206293449d859f070e0df454780ad05d61e9c5118f0f0dce1dac18440578a3e015c00585bc82070254024851f0a762bdc29c8ac715de17e429b8adf07ca03ec00c8119084229ac46c837707461da43d381dd0dce11dc05583ff057e0864772805681f700640248119084214dc56f8499097e12f423880550dce29ac3d383a2812b012400c804d833e14ec339893c8093013428885130092062c1b386570a26196c28881b9031614e45e885671cc2006428f81d30a6e29d480b851d0206084c483839b0fc101260268095025203ec1488fcf0cba012207dc04d0a2604a40c880fb012a006428f853b03a614dc2b3863b13ee15fc32e901708e60e7c1d08325060a13d47838f9921dd04a604a804d01320d9c14840998cba169a04ac569009b013404c8313062a025424d8e61021f196431d40b989ae34f46268e0d1cee3a0c73d81290406129a04ece6909ae334204cc65f0032147c04e8575095e13143158625097e01344f18537123a36b414884730a7613341b0836922fa02fc0e98f5309ea042c09e88af0c7a02641a8864d0f4a1d1427684d709aa1bf464d409d809a197c2d8801913c6147c29b856b123a11a4483853b0a72027428e89f71cc204fc181830506d207740e080b90a5a2b045518769157102e649880990ed2254204ec51f19963d3c181830522fa3c1c16b8492809b14e400c8537123a074c29d84cd009a14bc2968a65156a2a8c56085770bfe07fc521404d8032147c29d809d021e02640e1804d012216c47e683c51f920d9c1a58492813342cc4ac404d8a3e043c04e801903e214ec29b891d0c1607d424d814b20b63b940dc80d90c7615fc15185a503ba02e40ef87a70ed60134295809883eb006428f810f013a43247e6849306ce19647e441f18c16006419a81f10aea12fc6d68ef9069507c60a581eb8ea20c5a04ec0190cbe16942d88537123a074c04e853b0172070c0f5409d8a5e14b45328aa3013a2ae20f5c0b903be1e9c7c58673124a306c4a641d38b3e0872087c1d303e207ac00c90c9095e14dc7dc90350a760e8408781f503f6203413641fb83f613540e741f5932e19cc4ca410f8a5607d44e1810f1362273c4bf89710aee201c82584cd0c9a198c0ee8f4c83eb14b429583a1071607d488281fb09aa134c52b83d1165a29ec0ffc6630c9e0b8c76641fb9a8631440ca8ddc83eb2a0c5828adb163e28dc08880b1226907c632f81d3095e006426281eb0a760e8423941eb8ad6074e24d81d30cbe140431d41d38a6e126c00c8f910b623ecc234891d0a7614e41d081d30daa1dd426a8ce083a70e2c297904a839f444c6a341c596722d840ca8b82838319cc85941b18ce6249a0cfc5310a5e04620c9c99b0ce626720c8c60b1f920b04005418f831643ea0c6c01f210505be0b7890a830f19e40fb416f870a14ec589416d8cfe07da0b4cde31a2e13a46ef416781fe25520b1cccb077641220b0c3a90021) (q (ReplayFast.packedGroup 6 0x6dc492853b036106de29b8043126a06dc4988421129a15dc2f081c30c7a073429d8958839b10842ff83711f021e9c83a88fb05ea3f2424c85a50b6207844a841c38cca08a4301836d0a761d7427189588383067c2c18fc8836f0f6c0248935067a0d846ec83bd1ca6196c00241b59c82066462141b396021a0c4e58a3315ae0674590418f831e32ac199419f8c1617b411682f509c2127a0cac195151219cc543419d83c617f41374195950e19fc29d8a848327039476f41918cfa21920c0c1d1069e088c7d682df074a213a000c00103021632077c0ef1609063e11b8d6e83032e4c268417f80f2002c672865e810f1b7c043900282d70e7489683a082cb0aa477684c282c719f4567416182c2058c74584d719bd058e26c84d519c505864ad8e92829f3ce4199413b9a76399c0d08c4a814303448b14081814209540408b3a826b14b407f412f809204b2094cfbf0039049e2bf808122890466112822a822f0cd4676824a822b308c2688c0d17262cfa083c10702ee05aa087c00109a1041e5e781651799040e5a3817702f62d5207dc0fb13be19cc4ee40fb81f614ec4ed40fb8cfe2772077c9cf02222a0a05fc0750cfe19e44e7404b809602fa076c75f115a0df444240eb9f2e138202bc0ef00ad03160628d13182a06846e140e78c160e0206dc5a50ac200e2066c0cd108637b426b8c9a81b3022c0d981af03ed034633b843e819f0d243ed40cd9086135426d8ca0818b22040ca8242818314dc5d540b98a4e149408c40ad82ae09d2045c1ab036501ee33f8a7300f614ec53e407b8ce629ea03cc00b0c7501c61a6835514a5018e29781ca80b701ec10e40118296004201cc0050cbd00ce26b81ca805f1f94084802f036e036482d875100b606ec0088e61006609e4031839d074200e411b825f0e2e43a2031c0630496365c329406394620e9c3f540339cc2004482d8751036e016c0178269200a06ec1b380e700c6197c06c905b0b7201c4019813b1dc245f478386d9226d00ce0dd8539006501c62f784248067278c09684ef006614b459e843b18c5018e0738825000500e61258a3111060eec045402f821206ec13c81bb0ad2004403181b701ce06ec32f8e6120b61d4402d802f0a7214dc28d901700060c1418185b91e0e07bc8be859704be0e7c2f88ef2805f039c06c81bb20b600bc211807904fa09e40a7402f81ce036401781bb0032039c06c803300e201e47a585b90ad2197a017c1bb00321d44213853311720d9c12581db012200e45ec8b37187600bc61440798a661ac2031c1b720b61d4402d80111cc2039c3a881bb20b6401403185370a7244bc1b385690006197c89b85cf09121b647838fa080af212c133898a8067050c22080b1009900460088e610ea206dc07381eb01b2030482d805b1fae06ec13c805700c644bc7a9832d06ce041c17d80330d6212e2019c1bb04f215a429b853b0a96416c89b8489028613bc09684410a5a00ca031c3610ca601a2026c04d15ae19dc56d404d8cfa19cc56c40118ea206ec0268361064a14ec1938e61036e039c02b80d920b6016c1b3806303ae098c3ea8fc507ba050c09684ef088214b413c83790021018e0268e610ea2416c02d81b701ce06ec13c80250376015c1b0832506ce14ec82d851b11720f5c277843d025a14b40b0404d83d639843a8905b00b606dc06c80e700c601e439e81530376015c05c80ad0cb2013205cc1bb0e2e06d404b40ad86d20c2c04b8f03028602540969163068a1ddc384829914b1025e29d839e80f307ac730875120b6016c0db865900f1025650186731401024661d8621189501e6073873d009a01e2045cb9b030232fa03cc0d901ce018c194839320c20bec083873d0376015c060875120b601e426f824b0ad2110409682150a96076c2998427029e389c29780b913a632fa03cc39320c2036407381bb00f2092c12f82791fce13bc1da843c80f304b422084ef0a5a09e471340638e7a06ec02b905b0cb2018c7df8d97065607542e8866f00e20f74026824b01b6050c1be844280e314cc3884063a0b606ec39e865900ae1d4400e90850a76194c0a181d707b2013412f80db04e60df446e844280af001432e863a809b1e1440d817f076d010629c901a807b0bfc195403b998a32ec1388bde80732cd45eb817f188900be16d824513ad006e2f584648007159400284690092006429b854b0a76000c09f90191cc227da001c65f0b6216dc4f180390daa0c141818f0700063ff428d901b22fa00ec149802f0fe2092c066801a807717b417a820a80070c14174865f0b621b542db85a50a3a172c4fb843103ce039473088a101463c94093824104160cd4020803b007a332c460804d00ae02c459e8bdf17ee30bc067800280af24c43398932809b12c4395811709b202c463b8b5700f2322a01ec119007a045c0588461158d00f6026874f039900ee01e863c80731b542d28f910072147402b85cb13ee10c41ce82e103ce0394051819d008100e62d28ffd0a36406c1e580390fe20a04045839d05c20d8401d8031026900e62bf8163023210f401c801b22fa058200dd0ed03b600bc407824b19b63a0469f801b1cf1015e79e832d05e20d9a026cea71182354c751850519e5010610e8aed022e1fe42378192806339ac69f81a1189d00160028031097e0394087403d95da) (ReplayFast.packedGroup 6 0x14429d8e09029208a418c866f0be619a402d8383016211d439487270e5e0b8478e8ebb0d161e343538e230c3a2962028c66900f6016c2a2866f0c22382434d8f590a76052402882e903661a0457d8ad1033a2c32028c53b0d36382403d81490cd2016c3378611012a2a5c56880510162063c382902c812b01ec2a2866f0c22174434d853b06fe02541958f150a320cd438281bb0012427c43085c102b902863408b20812b1a0453f407b8cfe1a6c29d807b03222a5203dc67d0a7601d434d82c914a2053c0fb81bb06b63f540e580090e024562004c00900a3014433c837d12e9014602887bd017e0dbc1bc837500f60c7404a8aa105a62a0a04ac0510f7a02fc1bc807b063a0dd41b7867f15320b4c53c407b945a19fc51b40518d363824028867f0cfa01d41bc8a2880a3016c1bc8148801314ec04c837506f20df41b783ab00a21104050807b00123d4a03dc6830cfa2a0a004c53b01320dbc1d583a900a202841bc844101a60df404290610012147c1b385370fbe0774089812d0a7214bc296804d164a2c1427785fb07ca13342f784b90536164c1f9828b034230fa004c53b00122c7433e8b1e801314ec06985370fbe07748308367010a00242778167009a01ec33e8c0f16463edc581407b8bde2c9458283e5097214cc14583f31c8d00260a9853b085200245938b25209e17d403d80950a6e2c1204ac4e7227a164203dc5f50bc21d9c78e87570d7a1df42c086230311002633e88df001204b2028c37906fa0dbc29d8049003201440a9807b012a28dc31e8827143228bc50380091449025618e904706ce41840948035032a279452081d9153501ee1ba837d04da244c5418a67063a025475786c30f3a303c03d405186fa14ec02880ed04da41ac11b831d1675014629d8051065a015a028c53b06de0df41bc83750362012418e8f5306c6025401a8a4115360d6406d805083632a8451b8f53150505260a486811455062e33f867d14520db454a418188f200d20aec5570aa6378205ac0b503cd0526519867f1451040633f8b00813300140a1405b801e273a023c4510a3201fc231400b82263cca002c181000a002c02380390a263982023c005001618c40a485390005002e002800b007218c424d400b800a002c02485130ac214440c581b9085637641d580971cd50016023829101320012023c101001601240e088ed037d002e0db81c10b6e060402d81b10c5a18c424d80e500162acc09f87f106620cac0ae8fb51e4a0724023415d80320aec7cf88c70a760e8202dc1b7038216dc2da81810522016c2f6823104ca10d40ae856b0005016e0db81c10302012402d81bf84f238ec1dd8e52836f060401c81b10c7606fc32d8290836314442b085130302062c79e821d1cc2232a0c0c0190a6e060429d81b7139e26544d886630c9a070c01c85130a22062c0dc895f12d217a41bd82210a7206c42108f810f161e9c0ee908f100e271a0e1c537036e26c400c89950a7616942d889c3138e07341f641b78a760cd400c8673036e00e42d2899a836f006433989970a6e26cc02484fd07da0b9c26687970e7613741e889c4830301240e181c103a2150413c8181036d07460e185b10b4a0cd400c853707da266c33989c3132a26c44e381cd98361d643a0878d0a7206c20e1c5a70071070632e8004836f20fc6e583bf1c69032640181ed0191003e29d800f10ea272a007c1b70a7601d42a285471e5200a44d889c3036225a44bf89a70a422654007897115ea271a0dbc5451362269c30381b71dd2087c2f589890cca07044b4907f12e20b441f4870b0e12151c7878e5d0362271c30185b1092d070629d8075134e15144d884ff036e26247758f0312be25fc00784810a8e271c3848337036106de4ca853b00ea15144d889a70a8e06c429089c283632674203821b0cfe26720b3d0610c2a0d9a07dc80b13fa2d2a04ac06f01f619fc33e8673012a27ec29b801913ea279c4f882e70f2e1cec0b3803909fa32c41e8858482cf169447140fb8cfe06c40b3853b0a8e01d44e8854513e607dc07d89e90f261b2437d82f713a906c60b381b1072614ec2a389d100ea06ec06c89e9031e1b1a0d8c53b00de059c01a89d100ea03644f0831f02ae1c3436685471da227a20b3c06f0a7601d40dd80d902ce03ec1cb82d313c20d8c42a41678a8a0dd40b3839506ce373a0b3c9f302220ba40fb89e106c60a145d58d14811319fc3398a5480df0d541a7816e80b313042a880e9098601bc0148eed00b101de236826b21d61d946558f8d111100d603b803502cd01de01a867f03ee14ec0694043837603646ec4035926a00d40fb80430c7a022433f88fb129a01dc0b74089926a00d40fb80430c7a19fc0d886070bda08740dd870506c21efc2a38931011242d20d8c03503ee19fc33c89588087010c01a816c808700d40fb893503620ce447d86790446256434d8f0306d2244410e82bd0e121bec2a2804305ee05ba0d8c60b0bda0bd411684e106c23be201ac5370086006402489350cca06c401a8925129a05bc1b087bf05a206042a089590c9a06dc2b790bf1d6624ea0dbc57700322494002865f0b4a1a6449d41818ad615a40014035806a19cc29d894e806b05bc0248935067a303c3c884c70f2e1bc43cc86e11f1600644908673006a060431e81c10a7623f20d8c5390032)))) (q (q (ReplayFast.packedGroup 6 0x4fc017407586c206ec29d81bb05c200d4002802f028a09e42b5856900ea14e4001407581a204b40ab8d8b1b12135c64040638d5a00d4002865301f62e4c0b882790086357c0ab803f0cfe28fc11f8a8e807f00fc54b4043806a00140d68705007f01d42a290db006a00140218a3d1526151c5458361037623a40c8806314be3c0c1ae80b1182e32ac86981c1007d018e00282d50395010e1b081bb000a00d486d82850a32018c02140758c7e00d486d80890ce601d4387879d22f2303c5844075a2be0012007c1710b1a094412e80ea800b003c33e867f000a01d2007c00f0115014e885805280a3186402840998c320262005c00b00a50016002805282ff05fc029419f833e014a0b5c16b00a5049e093805283eb186483441f18586014a024c04900a5013630c804c83df186427741ed86d6014a00dc01b00a5000e001805280f301e402940398072014a0c6c18d00a5007e00f805282bf057c029408f8c32023a07cc0f900a507ae30c8eac806f00dc02941e98636014a0f3c2eb00a5078e24f805283c30dcc02941df855a014a00cc01900a5077630c844083b70c7402940e781ce014a0ecc2f500a504b630c812c83af207402941d59082014a0e9c6ed00a5004e009805283a31fc402941cd8892014a0e3c1c700a5070e2168052838321ac029407380e6014a0dfca6100a506e68998052836f27dc02941b39e6a014a0d8d0fb00a506be30c887683570c8402941a98ef2014a0d3d16f00a506965138052820b041402941a38542014a0cecf3300a5065e2ee8052832b37440294193a076014a0c7cf2f00a500a6014805283173ec4029418991fe014a0b3c69b00a5058e780805282bb18c402941558c5e014a0a9c62b00a5053e31280528293182c02941438c12014a094c60700a5045e3028052822717b402941118bd6014a086c5b500a5042e30c86168207186416541018576014a076c4bb00a503a625b805281b712d402940d98c72014a069c63300a502fe31d8052817307a42d040519e5214ec02880530cfa0522056c0b905b100c67358d3f0062065c80d8dd8814320c4410409983263b7c074849a80a314ec029868100a60acc04c805104d6028405682c70376036487083671b6d02b61c98a7700ea0da4118833114a6151406c8335061a2bec1e090c305ed028633e805281330144192839300a60ee40dd88750cfa03643408a770a8a01c45d5915b15f5000e001849a812b040c5a04081a23e0202045c099017d01de125834a80a701dc02982cd00ee14ec096407780a619fc03b40859faa0cca03bc08500ee022a042c53b0109022e4ab8a5b01fa014c29780a101162c0c04282d50d0609e40d580951fae00440178ccf00ca04fc1dd8303060a21dc66240ab9f3203ea050c5370109022e042853b0285021603a80a100a607dc0458349010a0dbc0568a50814307dc0428a950376022c52880fd059202566518fd51726043a042c34100a501de339805380ee2c9c02985371e4d01de2a2805380a6025402986790a722c42029cb0115ae034c593864d00ee02840a9805314fe25544e581ab06fa398c7c08a330f521eac042839120c21b3438a8b21066a06940d187690156042c0ee8307053e0c2c15583c081a701dc0298a7f019f0e4c0284077953a2b5c050805314fe2c044e58955210a036c51983e700ee2c8459385fb070e2962050c0cf164e034c05040db83560cec3ed40d3819e2c9c2a38ad7019e2c9c0298a7f139606bc7818f1514662a7417087db12a9033e33c8b110a722b5c4e580d3153a17fc58080cf14b1034e2ff8b010c9a0df433587ab0e2a1ea436687a50e761e9c787805314fe235c7a98a3301623d1c500823112aa0cc452c81ab022e06940d3815502162bcc07e833f1622034c0ee830506163f3400883c110b20aac34f8279115d034e05885ff0c9a0df433587a71e1e3d8413f827707c20f8c11382b1055e043203bc0531e0629fa029c9cb16020ba40298b270a762c4408880771e5228cc1c481af01a62b5c0d980b10c1a069c3658f0f0dce3d1c4168a0109722af2069c053012b151c593407b9a42153c68f405380a619a43de838d160201ec7c0809480f72c0457984cd022219543d2874509e614e43348b0115ae01ec1f28b2080a7014c58040cf870e255204ac53915ad01ee56b8b271cea1e943a28af31602044456b865505d2133404a84f307be01ec2d140959636272c341837516022bcc2bb89cb0d0613340ee8655012a0be437c86ff0f061d243318e17164e028629d8b10812b1a0c1678a5880f7272c34181110caa1744307860d22762c9c7af838f01621ea436681a902a645ea03bc9cb16021a0c029ca9d00a6255202dd1050cd5014602d867f00b6151434d853b00ee014433e8af880ef016c33786110d3614ec0b1405180b61a6c29d8f591c12014433e806f0632062c58583e50cde28a42f98075016229441688f0504921c2c384870d055e0efc1dd82b10dce1dac85286cd019e069c377847510e61e3202dc051063219bc30885f31c121a6c29d8669029201dc5888ad10566294c86d82d1049202c402d40778a8a19bc308869b00f601dc340810080f71a0456b40779eb21a6c050853b1c12052402883190a8a19bc308866907ca01ec2af855920fe016c03b80b1081e377c7c68c5280f73d6434d80a107ca) (q (ReplayFast.packedGroup 6 0x1b94828825b00fe3fe422580e909561744009815900be197c20983cb004e01840e480cb0b2e054408582351755017e00281410cb2175c30e80a080af0cd42b5827900121f1a01ec12d019a124c0be819900cd00ee2b38279007645f425080bb01f20a3c04c403ba2fa00143bd856704f2128448f8019007622f432f861d2012017a01dc2790942414402b891f08b209842b3807f0a7600647fc877b042e032c32c8151025a004c060803d00860334249906101fa05f401d81dc816b09e406180b5015602fa061c279017b3ef42ba40b5816a09e400285751fea017c30e8657117902d613c86ad0ef626bc31081848157195c2ba409d813a004c65a8d9708390276730814d037603941538fd91dca004c13c805900a206bc0298043082a04b429b849301fa2a0466d8cd918da32dc66a852f09d229c41778cc8810f05bc0f382f7122101ee1b384a0800f01b40438ffd0a6e3d3c39e8539203601642b285690ad6001429d800680c3085c108400780f607bc026812d082a0f34205849d0a5a1f2c0038d531cfa06841928060810f01b439e853900b215942b4856b0a76021c03d408989ae39f2043d085049901b682d806d00b215942b4856b0a7614e4234807b83de0134096849d118201ec67884db1d2d01ee26b84d519cd01b682f913680b314e42b4856b0005014e0fa91691141012e089822d033e04040ec81db009606ac02940018a76004c000851b025207847ea81bb06ce01645b6816700d706548234059813a00040dd81290a36078403b83670a321ba40fb40018002004c7948547025207dc0dd806d00b100060098f290052001403585470a8a04a40dd806d00b201c403d84b9038e0b6429a800080f706ec002836701f61f4c091406d8112410c0f0836680d702d4035842703da04442a28fb90a8e01ec0368f9903ae021c187851c80f73e0c0f8406b8a8a3ee42a3809d00f60594154817f1daa3ca40a380bd00d501ee04e85450a8e059c1cc8fb902ca0aa40ec8ed502fe051c055406b80d60ba4036800510b201640b381cb0a8e04a41ca816505523bb41ee83b309b6134428b81e120e6196405f406d80b2059c002812903da109c00981e10646438407d406b80d602d40f6805902ce001453b806f01f60c8c1cc90d506c501ae002807b07660f1c0af83dd0a3a0864036806b062d01ee002885900b2072c26d84d114c601ae28b80050a8e04a401480ab05c219640d880af01f5016605a8167000a151c04e812900d601ec28b805903da004c0f08323012d016600280170186055414180590731030e0b284f4802f005c1d68761033604ca035c5470a8a0274091806b15a620ba035c5450246059c6e6806500d614d40f68013156608e205ac029002501ee268855700f5027609485450bbe3b1c04e81ed0cae069455980128157001417083650156060204ec167013a0e54009409d8a8a3b1c2a3911b013a029632b80be813b04a42a28ec70bbe0b14089865701a501ee268854f00f630840cd8d68812f01dc07d40898b9602d4044408f80a21052044c8b1036d013e48081ce8057207c44a4021888e16745cb80c5025608ac0e28089005605ec23f840b1832013c4468de3004207ec0618f6681130314095883d04560714015817b004230640278de302d2030c3594075864a08c43568075036632aa03ac1e31e0e068a02fc05f20f9019e0ba8bde80bf133c0be81831925015e1188012808719f433b8a5c80830224529403fa2ae0076548805e8027004c0dd801d012e00fc009803504d20074017905b210a14ec29b8539073a0fac0de80318ad6023c001401d807e004c39e803506c2194c0178269027e06ec2a5905b210a001428c856b0a6e14e4020813b07d600c40048c491cd2399469c809d08de13a428185311595004e01f803506c2004c00e865300ae00d401f83610026194c002853b0a8e010c0338dcf172603cc68a91291f5d015e02b8fd500cd015e29c885e805b05f40c18894803b00fc0168143029232ac00e801306c200d4002865300ae019c5c99156805b029401a8075007e00740098361000a194c021802d1b9e2db4425807f0d5a1e547e280e301b1029603a803f0a36146400e801306c200d400286530086373c425819301a21bd203ac03f0a36146400e801306c200d429c865300ce3ef42a1802d031615d2033c519000a2db404980f50d5a00c4445805f9f5e3452016c0350ca6004c1b0803f000a2e4c079854322520a9402b9156803b059c009c361007e00d432980eb102a146428d805f002614ec33685470a8a010c08a8815192e00b43568c1701ea001428c9063210a007426780c700ce195c32c84111fde1ba45b5807480cf069405f81b10149004e02f803f01d6146c03f839f0292064c3ca9021014e019c03280130371017e01f80350ca60d8407580f5000a1ab428d8519102a421402f8107114e045646286f4820f418c267861d10be22f4097865704f5017e01f80eb0d5a00d432980f506c2001428c9063102a14ec02f80430dd2375c0198c9681d700d41b08b6d01a33f5401f4075992e375c6e98d1509ae1eea031c107022900fe1b0807505c200d400280d101d6357c0ab8279007e018c23c8b930e7e03ec57f8191856a107c801406380ea018a075c0d104f2010a068c07505c200d400283af02e22e4c35680fa8117) (ReplayFast.packedGroup 6 0x5e02d801104f2001c00b8f5b00463b6482d83d908d601b200bc73d0179001e02d8279002e006c003858c8037005c02d8279002200840b881e50ed9001e7608006802f016c29d801300b6002c008801700360384810825904aa093c2289147089a0f546cb401b802e016c29b800b1756001413c801b09420054653848d092a02bc1b3401b802e016c13c801103d619dc00d8257216e001a00dc48f0139005e096805b0a6e002c5d582790022006c19286770086123c07e8cbf0c42005a00dc12d00b614dc0058bab000a09e4008801b0d5a01fc00f80df0cee3b944fc832b00863b7407e80170c42330463581a10edd007e2eb86210419006e02d82790022132c32b801100b609e4096853700162eac24d8677005e052c02180fd002e18846608c6b1c6633141768082802f002c6398cf30a5e03ba008c05b0ad6016c06e803b00222ddc2c6800f0e350046009805b0022038c4fc80170e36138412e9152802f00ec06e8b768023016c06e800b002200ec1d7801300a20d9c7e6865f162a0cb420d83a1002e0eec59940178572048423d84270ae500462b3805a80170044009801b0016005c00881bb004e007c00980290a32128482890470dea01dc0cb854909ce02942a6802d0396335c0448b4c805b002c00b80110376009c00f84a1208e10cc828807d0dea035403b81310a9a07cc66c8e8102ee375a00bc027003e004c0058011037611e40b89181223a005c200402780160d9a00fc00b06ce2e4c7ea80110376002c002810900ca004c7a98f31016e025a008c2790022002c00f9011002614ec00285370a72001c7a7803b0ad2406c00186b106ce014c44e807703ba0244058804c803f09e40088027003e14e465540278026002c169401f8022009c01d8011017a0044009800b000a007c00a902106ce02d2013c011003e3fd424d401f807a004600580050a6e09e4008856b004e3d4c1b38077206a007c0b84027801600141b18339075e05c403e801f827a03ea008c01104f2126c289800b02120d9c0b8401184f2002c1b38013005e01dc032814500d20cc402280a88017002c00f802d002614dc2b48f4f005e0044182865f0a72001c01885970971002e00f802d002608c40059061004e146401d8537016a02ac8a9851b1e622db429c80e1118a028c02384670032040c05c810a805b009c0168027002608c40059153003e06ec28c885f094200dc37480b30cb603e41484037802608c40059153003e06ec28c80270082072c07e8c9719b614bc382402d80e219e42474027801640cc009401f801633b4009400b8026007c00580cf0a92217c0c7401f803e004c008808b06060c94010d12b00d9007e009800b003e0cb4010849b1fe20fd200fc01304f214ec0058005064a0e44013858d04aa38fc00f8049088a3734087401f8b1a1ab400f800503ba1db4058800f09060132013c0051726043c0978049026a44ac0f7401f80c60012005c5370026006c29b81bb0026044c118809b001606cc00f85190a6a005c28b86eb022e0d4c0138419029e036c0768036804f026c22b805c803f004c11885370366044c005809b066a007c01c8fd51de2056c016802700ba027c0a781a7006f015432f402d8376002408e402783760cd412a891f02be20bc0e5800902c1007e0dd8013000a0c94760851d086210bc00f80ad021d007e1b480131726046c17f811d004e096c0e4401b80a2217a00bc0170a3206ec01a802d0932004c39f801b06ce11e442f81270661006e42f82310bde070c04d8330802f06ec02d8519022200b424c8189002e00dc1a98548802f12640168017022200d4213801b16ce049c00f81c30372004c1b3832d00ba05aa00dc01b00730cb4009401b839612640168017006a0444213843302d6039c1b380370a92139c02e80390036010454080fd09f61c6417e813703e5017612a809f017e01e408680c8802f001401a8427002e04e423c8347024e047c0dc8342802f00d40028b93002e017403880fa80bb2e4c08886ad03aa006c2a48a8109f5005e0028035002e05e202dc02d10bd005e356801680af0744239402d80020144009401d803a00b4115403982e6146404a4035807201744ac800506fa00e402e8959006a14e40c340358072015c4a08035000a01744ac805b11f603fc4988f810f4e1e9478786fb1e8e021c31e40578a6e00e402b805d81fe000202dc035007203fc0008959030e00e407f818f126200044ac81130a6e00644a08005124a1934210803f06fa18f402d80d70f4e126478786e70ed606240f4895080af061c4ac403f80960e440ed40398ce603fc000806f01fe05b429b80190092250c49385e50cce1e5c39d893d129e0f448b68cb10b4a13f401c403d807a0aac01d877b0ace09e401a8057009200e428d815902a6053c01f819d011a08ec31e81bf00b900f601d8035000a00f43bd85670ad609e402b803902b205740a9814f1b7a02340da4057807603fa01ec03b006a023c024403b804245f4009856b004200ec01e9152807f074c01c403d8652150a010c0050ef6159c2b58279004200fc29d80930942247c229803d01d100fe2b5877b004200145c9803f172e0ec40624021800a14dc3bd85670ad609e42a5805717262e5c062805f074e008202fc91f0dca20542e8808480af14ec29b877b0ace15ac02b891f0102))) (q (ReplayFast.packedGroup 4 0xc00480070a9206340ad818f014e01ea008cfd50005003e28c8002801309e400180090076030a004c003000e002c0098019009214dc0028bab001200541159047001b012c1d040098006001c35684a100ea0d9a001c0070002002400580130006003c8bd4003800e005c00880130a6e000c000800d00163e4401f83a101ed000e00b80070022044c0048023004a006c2b4856b020a000a00dc0170016001429b8279024a006c08740178376005c007800b074200e2007c00700220034005814903be003c0ec401186ce001c0098009065e004400f800d02e2002c1ed81a9089e14d200fc0070016037c0d480728023003423c8077037609e40344009801a001c2e8801f004200240088478801300842e880070022007c006833500420d8c19180090e6d008600385d30ba2008200fc5d30ba2001c00f802183c2004a00fc5d10b9a001c0098237083a058c0dd40118e36049a006c01104f206ec00580f1000a007c22380170e7e064444483fd0ab20d1c006401f8022001c00b801f00420a3414e8295039a14d2010c00b0741007e0dd800b01e2001c002800b073a0e8401f8367012d006e0038048802f001c00040119d8200440568011001603c400281bb021d004600580f1000e0124003800500b2043a003c05b0022001c00b873f0935) (q (ReplayFast.packedGroup 2 0x1400680031faa001c002800b0352000c1b480070a3201ac08e4005801e0024001800b002200540028c3100ca005c2508d97201d005e004800b0006004400a80050da2349432f851b000e0c9c02b4005800a000c0038017066a0d9c04d8075009e0464015854f0065005e00284a101261ab400e40158022) (ReplayFast.packedGroup 0 0x6a001c00280010005001600380590375000e00980070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22553 : (runProg 6 (evenMask 217) (s22553,get4 s22553 0) p22553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h109 h111 h122 h123 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22553 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4154,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z5188 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z6922,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2821 53),Z7503,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4553 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,Z5505,Z1156,Z1156⟩,⟨Z2010,Z7058,Z2010,Z2010⟩,⟨(R u64 (R u32 Z3284 32) 64),Z7759,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩,⟨⟨Z462,(R (R Z4782 u78 78) u126 126),Z462,Z462⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z5812 u126 126),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2246,Z7178,Z2246,Z2246⟩,Z3579⟩,⟨⟨Z670,(R Z4965 u79 79),Z670,Z670⟩,⟨Z1566,Z6783,Z1566,Z1566⟩,⟨(R Z2581 u58 58),Z7349,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4246 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z5270 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),Z6941,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u64 Z2879 64),Z7584,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4614 u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1177,(R Z5586 u126 126),Z1177,Z1177⟩,⟨Z2038,Z7077,Z2038,Z2038⟩,⟨Z3376,Z7813,Z3376,Z3376⟩⟩,⟨⟨Z543,(R (R Z4843 u78 78) u114 114),Z543,Z543⟩,⟨Z1472,(R Z5864 u126 126),Z1472,Z1472⟩,⟨Z2359,Z7198,Z2359,Z2359⟩,Z3675⟩,⟨⟨Z722,(R (R Z5014 u79 79) u106 106),Z722,Z722⟩,⟨(R (R Z1604 u79 79) u96 96),Z6825,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2663 u113 113) u123 123),Z7388,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4330 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z5339 u90 90),Z1076,Z1076⟩,⟨Z1945,Z6976,Z1945,Z1945⟩,⟨(R u57 Z2922 57),Z7656,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z334,(R Z4678 u114 114),Z334,Z334⟩,⟨Z1221,(R Z5707 u126 126),Z1221,Z1221⟩,⟨Z2077,Z7109,Z2077,Z2077⟩,Z3456⟩,⟨⟨(R u68 Z580 68),(R (R Z4874 u78 78) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1506,Z6733,Z1506,Z1506⟩,⟨(R u111 Z2435 111),Z7255,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3716⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5043 u79 79) u114 114),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1627 32),Z6865,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u53 Z2729 53),Z7434,(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4488,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,Z5430,Z1124,Z1124⟩,⟨Z1971,Z7018,Z1971,Z1971⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7723,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4720,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1311 u58 58),(R Z5760 u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2160 u58 58),Z7140,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3531⟩,⟨⟨Z654,(R Z4923 u79 79),Z654,Z654⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z6755,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u111 Z2481 111),Z7298,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3782⟩,⟨⟨Z926,Z5108,Z926,Z926⟩,⟨Z1770,Z6901,Z1770,Z1770⟩,⟨(R u53 Z2759 53),Z7455,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4082 u79 79) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4174,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z5210,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z6926,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2835 117),Z7520,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4566 u106 106) u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,Z5531,Z1161,Z1161⟩,⟨(R u111 Z2014 111),Z7063,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z3337,Z7771,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4792 u78 78) u90 90),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z5842 u114 114),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R Z2268 u60 60),Z7182,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3593⟩,⟨⟨Z676,(R (R Z4977 u79 79) u126 126),Z676,Z676⟩,⟨Z1570,Z6788,Z1570,Z1570⟩,⟨(R Z2585 u58 58),Z7357,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3854⟩⟩,⟨⟨⟨Z35,Z4252,Z35,Z35⟩,⟨(R u53 Z1038 53),Z5294,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1909 117),Z6949,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2895,Z7599,Z2895,Z2895⟩⟩,⟨⟨(R Z280 u78 78),Z4620,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,(R (R Z5670 u106 106) u126 126),Z1181,Z1181⟩,⟨Z2056,Z7085,Z2056,Z2056⟩,⟨Z3385,Z7835,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4849 u78 78) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1487,Z6139,Z1487,Z1487⟩,⟨Z2364,Z7223,Z2364,Z2364⟩,Z3683⟩,⟨⟨(R Z731 u47 47),(R (R Z5020 u79 79) u106 106),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6839,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2669,Z7402,Z2669,Z2669⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4361 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R Z5372 u90 90),Z1100,Z1100⟩,⟨Z1952,Z6992,Z1952,Z1952⟩,⟨(R (R u57 Z2929 57) u58 58),Z7674,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4692 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1232 u96 96),(R Z5716 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2081,Z7118,Z2081,Z2081⟩,Z3463⟩,⟨⟨(R u68 Z587 68),(R (R Z4887 u78 78) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1510,Z6737,Z1510,Z1510⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7261,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3722⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z5050 u79 79),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u65 Z1698 65),Z6874,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),Z7439,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4033 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4506 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,(R Z5466 u106 106),Z1128,Z1128⟩,⟨Z1975,Z7038,Z1975,Z1975⟩,⟨Z3211,Z7736,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4735 u78 78) u79 79) u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1341,(R (R Z5772 u106 106) u126 126),Z1341,Z1341⟩,⟨Z2198,Z7147,Z2198,Z2198⟩,Z3542⟩,⟨⟨Z658,(R (R Z4935 u79 79) u126 126),Z658,Z658⟩,⟨Z1553,Z6767,Z1553,Z1553⟩,⟨(R u111 Z2487 111),Z7302,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3787⟩,⟨⟨Z952,Z5141,Z952,Z952⟩,⟨Z1808,Z6906,Z1808,Z1808⟩,⟨(R u53 Z2763 53),Z7461,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4106 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4188,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),Z5231,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z6933,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2846 117),Z7531,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z237,(R (R Z4584 u106 106) u126 126),Z237,Z237⟩,⟨Z1165,(R Z5550 u106 106),Z1165,Z1165⟩,⟨(R u111 Z2021 111),Z7069,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3352,Z7783,Z3352,Z3352⟩⟩,⟨⟨Z512,(R (R Z4811 u78 78) u126 126),Z512,Z512⟩,⟨(R Z1418 u60 60),(R Z5848 u126 126),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2285 124),Z7190,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3613⟩,⟨⟨Z707,(R Z4995 u79 79),Z707,Z707⟩,⟨Z1590,Z6796,Z1590,Z1590⟩,⟨Z2635,Z7364,Z2635,Z2635⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4298 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5305 u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6960,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2904,Z7637,Z2904,Z2904⟩⟩,⟨⟨Z301,Z4654,Z301,Z301⟩,⟨(R u32 Z1190 32),(R Z5691 u126 126),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2066,Z7090,Z2066,Z2066⟩,Z3418⟩,⟨⟨(R u4 Z557 4),(R (R Z4857 u78 78) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1498 u89 89) u125 125),Z6715,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2368,Z7239,Z2368,Z2368⟩,Z3690⟩,⟨⟨(R u32 Z770 32),(R (R Z5027 u79 79) u126 126),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6843,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u124 Z2697 124),Z7414,(R u124 Z2697 124),(R u124 Z2697 124)⟩,(R (R Z3974 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4374,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R Z5399 u90 90),Z1110,Z1110⟩,⟨Z1961,Z7001,Z1961,Z1961⟩,⟨(R u57 Z3013 57),Z7691,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4705,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),(R Z5736 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),Z7128,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3470⟩,⟨⟨Z595,(R (R Z4896 u78 78) u126 126),Z595,Z595⟩,⟨(R u32 Z1514 32),Z6741,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2467,Z7278,Z2467,Z2467⟩,Z3729⟩,⟨⟨Z882,Z5066,Z882,Z882⟩,⟨Z1729,Z6887,Z1729,Z1729⟩,⟨(R u117 Z2745 117),Z7445,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4044 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4528,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R Z5479 u126 126),Z1135,Z1135⟩,⟨(R Z1998 u47 47),Z7046,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u64 Z3266 64),Z7743,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4749 u78 78) u79 79) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,(R Z5782 u106 106),Z1355,Z1355⟩,⟨(R Z2214 u47 47),Z7158,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3566⟩,⟨⟨Z662,(R (R (R Z4950 u79 79) u90 90) u126 126),Z662,Z662⟩,⟨(R u32 Z1557 32),Z6773,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2495,Z7316,Z2495,Z2495⟩,Z3799⟩,⟨⟨Z964,(R Z5156 u106 106),Z964,Z964⟩,⟨Z1816,Z6910,Z1816,Z1816⟩,⟨(R (R Z2805 u114 114) u126 126),Z7470,(R (R Z2805 u114 114) u126 126),(R (R Z2805 u114 114) u126 126)⟩,(R Z4117 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4228,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z5257,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),Z6937,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2859,Z7574,Z2859,Z2859⟩⟩,⟨⟨Z249,(R Z4588 u106 106),Z249,Z249⟩,⟨Z1173,Z5571,Z1173,Z1173⟩,⟨Z2030,Z7073,Z2030,Z2030⟩,⟨Z3359,Z7804,Z3359,Z3359⟩⟩,⟨⟨Z529,(R Z4825 u78 78),Z529,Z529⟩,⟨Z1447,(R Z5856 u114 114),Z1447,Z1447⟩,⟨(R u111 (R u109 Z2325 109) 111),Z7194,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3633⟩,⟨⟨Z713,(R Z5005 u79 79),Z713,Z713⟩,⟨(R (R Z1600 u79 79) u96 96),Z6809,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2649,Z7379,Z2649,Z2649⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4310 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5325 u90 90) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z6971,Z1937,Z1937⟩,⟨(R Z2909 u128 128),Z7646,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4666 u126 126),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1211,(R Z5700 u126 126),Z1211,Z1211⟩,⟨Z2071,Z7098,Z2071,Z2071⟩,Z3427⟩,⟨⟨(R u4 Z564 4),(R (R Z4863 u78 78) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1502 32),Z6722,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z7248,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3708⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5038 u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1623 32),Z6852,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2715 u114 114),Z7425,(R Z2715 u114 114),(R Z2715 u114 114)⟩,(R Z4001 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4414 u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1118,(R (R Z5413 u90 90) u126 126),Z1118,Z1118⟩,⟨Z1966,Z7005,Z1966,Z1966⟩,⟨(R u124 (R u122 Z3093 122) 124),Z7701,(R u124 (R u122 Z3093 122) 124),(R u124 (R u122 Z3093 122) 124)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4714 u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1300,Z5749,Z1300,Z1300⟩,⟨Z2151,Z7132,Z2151,Z2151⟩,Z3503⟩,⟨⟨(R u109 Z644 109),(R (R Z4903 u78 78) u126 126),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1518,Z6746,Z1518,Z1518⟩,⟨(R u64 Z2471 64),Z7294,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3775⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5086 u90 90) u126 126),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6891,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2754 53),Z7449,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4546 u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,Z5493,Z1151,Z1151⟩,⟨Z2004,Z7053,Z2004,Z2004⟩,⟨(R u64 (R u32 Z3274 32) 64),Z7750,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨Z440,(R Z4761 u78 78),Z440,Z440⟩,⟨Z1367,Z5798,Z1367,Z1367⟩,⟨Z2224,Z7168,Z2224,Z2224⟩,Z3574⟩,⟨⟨Z666,(R (R Z4956 u79 79) u106 106),Z666,Z666⟩,⟨(R u32 Z1561 32),Z6779,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7334,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3808⟩,⟨⟨(R u4 Z976 4),(R Z5176 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z6915,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2817 53),Z7479,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4162,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),Z5189,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z6923,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2822 53),Z7508,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4554 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1157,(R Z5508 u126 126),Z1157,Z1157⟩,⟨(R u111 Z2011 111),Z7059,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z3317,Z7761,Z3317,Z3317⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4783 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1390 u89 89) u123 123),Z5813,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2264,Z7179,Z2264,Z2264⟩,Z3585⟩,⟨⟨Z671,(R Z4967 u79 79),Z671,Z671⟩,⟨Z1567,Z6784,Z1567,Z1567⟩,⟨(R Z2582 u58 58),Z7353,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4248 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R (R Z5275 u106 106) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),Z6942,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2882,Z7586,Z2882,Z2882⟩⟩,⟨⟨(R Z276 u78 78),(R Z4616 u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,(R Z5661 u126 126),Z1178,Z1178⟩,⟨Z2044,Z7078,Z2044,Z2044⟩,⟨Z3378,Z7819,Z3378,Z3378⟩⟩,⟨⟨(R Z544 u79 79),(R Z4844 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1475,Z5865,Z1475,Z1475⟩,⟨Z2360,Z7200,Z2360,Z2360⟩,Z3677⟩,⟨⟨(R Z728 u47 47),(R (R (R Z5015 u79 79) u106 106) u114 114),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6827,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7393,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4342,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R (R Z5361 u90 90) u126 126),Z1082,Z1082⟩,⟨Z1948,Z6978,Z1948,Z1948⟩,⟨(R u57 Z2926 57),Z7661,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4685 u114 114) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1224,(R Z5710 u106 106),Z1224,Z1224⟩,⟨Z2078,Z7112,Z2078,Z2078⟩,Z3458⟩,⟨⟨(R u68 Z581 68),(R Z4875 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,Z6734,Z1507,Z1507⟩,⟨(R u111 (R u109 Z2438 109) 111),Z7257,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3718⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5045 u79 79) u114 114) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z6869,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),Z7435,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4022 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4490 u114 114),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,Z5447,Z1125,Z1125⟩,⟨Z1972,Z7023,Z1972,Z1972⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7733,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4729 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1312 u58 58),(R (R Z5768 u106 106) u114 114),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2161 u58 58),Z7141,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3534⟩,⟨⟨Z655,(R Z4925 u79 79),Z655,Z655⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z6760,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u111 Z2482 111),Z7299,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3783⟩,⟨⟨Z935,(R Z5113 u126 126),Z935,Z935⟩,⟨Z1776,Z6902,Z1776,Z1776⟩,⟨(R u53 Z2760 53),Z7456,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4096 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4181 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R Z5220 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z6927,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2836 117),Z7522,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4573 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1162,Z5535,Z1162,Z1162⟩,⟨Z2016,Z7064,Z2016,Z2016⟩,⟨Z3339,Z7772,Z3339,Z3339⟩⟩,⟨⟨Z493,(R (R (R Z4797 u78 78) u90 90) u126 126),Z493,Z493⟩,⟨Z1394,Z5843,Z1394,Z1394⟩,⟨(R u124 Z2274 124),Z7183,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3594⟩,⟨⟨Z677,(R Z4978 u79 79),Z677,Z677⟩,⟨Z1571,Z6789,Z1571,Z1571⟩,⟨Z2613,Z7358,Z2613,Z2613⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4260 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1039 53),(R Z5296 u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6950,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2897,Z7601,Z2897,Z2897⟩⟩,⟨⟨Z281,(R Z4650 u114 114),Z281,Z281⟩,⟨Z1182,(R Z5671 u106 106),Z1182,Z1182⟩,⟨Z2058,Z7086,Z2058,Z2058⟩,⟨Z3413,Z7838,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z551 4),(R Z4852 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1495 u89 89) u125 125),Z6163,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2365,Z7229,Z2365,Z2365⟩,Z3684⟩,⟨⟨(R u32 Z761 32),(R Z5022 u79 79),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6840,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2670,Z7403,Z2670,Z2670⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4362 u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,(R (R Z5375 u90 90) u106 106),Z1101,Z1101⟩,⟨Z1954,Z6995,Z1954,Z1954⟩,⟨(R u57 Z3010 57),Z7678,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4701 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1233 u96 96),(R Z5723 u126 126),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2082,Z7120,Z2082,Z2082⟩,Z3464⟩,⟨⟨(R u68 Z589 68),(R Z4888 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1511 32),Z6738,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2454,Z7263,Z2454,Z2454⟩,Z3725⟩,⟨⟨Z864,(R (R Z5052 u79 79) u126 126),Z864,Z864⟩,⟨(R (R Z1706 u105 105) u113 113),Z6884,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u117 Z2740 117),Z7440,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z4041 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4510,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,(R (R Z5471 u106 106) u126 126),Z1129,Z1129⟩,⟨Z1976,Z7041,Z1976,Z1976⟩,⟨(R Z3237 u47 47),Z7737,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4736 u78 78) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,(R Z5773 u106 106),Z1346,Z1346⟩,⟨(R Z2210 u47 47),Z7148,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3543⟩,⟨⟨Z659,(R Z4936 u79 79),Z659,Z659⟩,⟨(R u32 Z1554 32),Z6768,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2489 111),Z7303,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3789⟩,⟨⟨Z954,Z5147,Z954,Z954⟩,⟨Z1813,Z6907,Z1813,Z1813⟩,⟨(R u117 Z2782 117),Z7462,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R (R Z4113 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4194,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R Z5233 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z6934,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2847 117),Z7544,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z242,(R Z4585 u106 106),Z242,Z242⟩,⟨Z1166,Z5552,Z1166,Z1166⟩,⟨Z2022,Z7070,Z2022,Z2022⟩,⟨Z3353,Z7787,Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4812 u78 78),Z514,Z514⟩,⟨(R u124 Z1429 124),Z5849,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2287 124),Z7191,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3614⟩,⟨⟨Z708,(R Z4998 u79 79),Z708,Z708⟩,⟨Z1592,Z6797,Z1592,Z1592⟩,⟨Z2639,Z7365,Z2639,Z2639⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4305 u90 90) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5308 u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,Z6962,Z1924,Z1924⟩,⟨(R Z2906 u128 128),Z7638,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z302,Z4656,Z302,Z302⟩,⟨(R u32 Z1191 32),Z5692,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2067,Z7093,Z2067,Z2067⟩,Z3420⟩,⟨⟨(R u4 Z560 4),(R Z4858 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6716,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u109 Z2376 109),Z7242,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3691⟩,⟨⟨(R u32 Z774 32),(R Z5028 u79 79),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1620 32),Z6844,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2698,Z7417,Z2698,Z2698⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4382 u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1113,(R (R Z5401 u90 90) u126 126),Z1113,Z1113⟩,⟨Z1963,Z7002,Z1963,Z1963⟩,⟨(R u57 Z3014 57),Z7693,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4706,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),Z5737,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2141,Z7129,Z2141,Z2141⟩,Z3471⟩,⟨⟨Z599,(R Z4897 u78 78),Z599,Z599⟩,⟨(R u32 Z1515 32),Z6742,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u64 Z2468 64),Z7279,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3732⟩,⟨⟨Z885,(R Z5071 u126 126),Z885,Z885⟩,⟨Z1734,Z6888,Z1734,Z1734⟩,⟨(R u117 Z2751 117),Z7446,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4530 u114 114),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R Z5488 u114 114),Z1137,Z1137⟩,⟨(R Z2001 u47 47),Z7047,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7744,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4750 u78 78) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R (R Z5784 u106 106) u126 126),Z1358,Z1358⟩,⟨(R Z2215 u47 47),Z7159,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3568⟩,⟨⟨Z663,(R (R Z4951 u79 79) u90 90),Z663,Z663⟩,⟨(R u32 Z1558 32),Z6774,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2498,Z7321,Z2498,Z2498⟩,Z3801⟩,⟨⟨Z966,Z5158,Z966,Z966⟩,⟨Z1817,Z6911,Z1817,Z1817⟩,⟨Z2806,Z7474,Z2806,Z2806⟩,(R Z4118 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4230 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z5258 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z6938,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u64 Z2876 64),Z7579,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z250,Z4594,Z250,Z250⟩,⟨Z1174,(R Z5576 u114 114),Z1174,Z1174⟩,⟨Z2032,Z7074,Z2032,Z2032⟩,⟨Z3372,Z7806,Z3372,Z3372⟩⟩,⟨⟨Z535,(R Z4838 u78 78),Z535,Z535⟩,⟨Z1469,(R (R Z5858 u114 114) u126 126),Z1469,Z1469⟩,⟨(R u111 (R u109 Z2336 109) 111),Z7195,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3641⟩,⟨⟨Z716,(R (R Z5006 u79 79) u114 114),Z716,Z716⟩,⟨(R Z1601 u96 96),Z6819,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2658,Z7383,Z2658,Z2658⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4312 u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5326 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1939,Z6972,Z1939,Z1939⟩,⟨(R Z2910 u128 128),Z7648,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z330,(R Z4668 u126 126),Z330,Z330⟩,⟨Z1212,Z5701,Z1212,Z1212⟩,⟨Z2072,Z7103,Z2072,Z2072⟩,Z3430⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4866 u78 78) u106 106) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1503 32),Z6725,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z7251,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3710⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z5040 u79 79) u126 126),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6854,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u53 Z2722 53),Z7428,(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4005 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4416 u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1119,(R Z5414 u90 90),Z1119,Z1119⟩,⟨Z1968,Z7007,Z1968,Z1968⟩,⟨(R u124 (R u122 Z3094 122) 124),Z7705,(R u124 (R u122 Z3094 122) 124),(R u124 (R u122 Z3094 122) 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4716 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,(R Z5752 u126 126),Z1302,Z1302⟩,⟨Z2154,Z7133,Z2154,Z2154⟩,Z3505⟩,⟨⟨(R u109 Z645 109),(R Z4907 u79 79),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1519,Z6748,Z1519,Z1519⟩,⟨Z2472,Z7295,Z2472,Z2472⟩,Z3776⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z5095,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R (R Z1763 u106 106) u114 114),Z6892,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2755 53),Z7451,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4050 u79 79)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4548 u126 126),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1153,(R (R Z5497 u114 114) u126 126),Z1153,Z1153⟩,⟨(R u111 Z2005 111),Z7055,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u64 Z3278 64),Z7754,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z456,(R (R Z4766 u78 78) u126 126),Z456,Z456⟩,⟨Z1372,(R Z5800 u126 126),Z1372,Z1372⟩,⟨(R (R Z2239 u105 105) u123 123),Z7173,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3575⟩,⟨⟨Z667,(R Z4959 u79 79),Z667,Z667⟩,⟨(R u32 Z1562 32),Z6780,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2573,Z7337,Z2573,Z2573⟩,Z3823⟩,⟨⟨(R u4 Z978 4),Z5177,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z6917,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2818 53),Z7484,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4166 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R Z5192 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),Z6924,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2833 117),Z7512,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4564 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,Z5525,Z1158,Z1158⟩,⟨(R u111 Z2012 111),Z7060,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z3331,Z7764,Z3331,Z3331⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4785 u78 78) u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z5816 u126 126),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R Z2266 u60 60),Z7180,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3589⟩,⟨⟨Z672,(R Z4972 u79 79),Z672,Z672⟩,⟨Z1568,Z6786,Z1568,Z1568⟩,⟨Z2583,Z7355,Z2583,Z2583⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4250,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1033 53),(R Z5276 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1903 117),Z6944,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2891,Z7589,Z2891,Z2891⟩⟩,⟨⟨Z277,Z4617,Z277,Z277⟩,⟨Z1179,Z5662,Z1179,Z1179⟩,⟨Z2052,Z7080,Z2052,Z2052⟩,⟨Z3380,Z7828,Z3380,Z3380⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4847 u78 78) u126 126),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1476,(R Z5868 u126 126),Z1476,Z1476⟩,⟨Z2361,Z7204,Z2361,Z2361⟩,Z3680⟩,⟨⟨(R Z729 u47 47),(R (R Z5017 u79 79) u106 106),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1611 32),Z6829,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2666,Z7400,Z2666,Z2666⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4344,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z5362 u90 90),Z1088,Z1088⟩,⟨Z1949,Z6982,Z1949,Z1949⟩,⟨(R u57 Z2927 57),Z7663,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4686 u114 114) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1229 u96 96),(R Z5712 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2079,Z7114,Z2079,Z2079⟩,Z3460⟩,⟨⟨(R u68 Z583 68),(R (R Z4883 u78 78) u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1508,Z6735,Z1508,Z1508⟩,⟨(R u111 (R u109 Z2439 109) 111),Z7259,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3719⟩,⟨⟨(R u65 Z840 65),(R (R Z5046 u79 79) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z6870,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2735 53),Z7436,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4498,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,(R Z5452 u126 126),Z1126,Z1126⟩,⟨Z1973,Z7027,Z1973,Z1973⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7734,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4730 u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1313 u58 58),(R Z5769 u106 106),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2162 u58 58),Z7143,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3538⟩,⟨⟨Z656,(R Z4930 u79 79),Z656,Z656⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),Z6764,(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u111 Z2484 111),Z7300,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3784⟩,⟨⟨Z938,Z5114,Z938,Z938⟩,⟨Z1782,Z6904,Z1782,Z1782⟩,⟨(R u53 Z2761 53),Z7457,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z4098 u79 79) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4182 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z5221,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z6928,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2843 117),Z7526,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4581 u106 106) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R Z5544 u106 106),Z1163,Z1163⟩,⟨(R u111 Z2018 111),Z7066,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3341,Z7777,Z3341,Z3341⟩⟩,⟨⟨Z500,(R (R Z4798 u78 78) u90 90),Z500,Z500⟩,⟨(R u32 Z1395 32),(R Z5845 u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2276 124),Z7184,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3595⟩,⟨⟨Z678,(R (R Z4992 u79 79) u106 106),Z678,Z678⟩,⟨Z1572,Z6791,Z1572,Z1572⟩,⟨Z2623,Z7360,Z2623,Z2623⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4286 u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),Z5297,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),Z6953,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2898,Z7633,Z2898,Z2898⟩⟩,⟨⟨Z290,(R Z4652 u114 114),Z290,Z290⟩,⟨(R u32 Z1184 32),(R Z5678 u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2059,Z7087,Z2059,Z2059⟩,Z3415⟩,⟨⟨(R u4 Z554 4),(R Z4854 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1496 u89 89) u125 125),Z6581,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2366,Z7234,Z2366,Z2366⟩,Z3686⟩,⟨⟨Z762,(R (R Z5023 u79 79) u114 114),Z762,Z762⟩,⟨(R u32 Z1617 32),Z6841,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2691 u60 60),Z7412,(R Z2691 u60 60),(R Z2691 u60 60)⟩,(R Z3966 u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4364 u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1104,(R (R (R Z5380 u90 90) u106 106) u126 126),Z1104,Z1104⟩,⟨Z1957,Z6996,Z1957,Z1957⟩,⟨(R u57 Z3011 57),Z7683,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4702 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1234 u96 96),Z5724,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2086 57),Z7123,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3465⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4892 u78 78) u114 114) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1512 32),Z6739,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2465,Z7265,Z2465,Z2465⟩,Z3726⟩,⟨⟨Z873,(R Z5053 u79 79),Z873,Z873⟩,⟨Z1712,Z6885,Z1712,Z1712⟩,⟨(R u117 Z2741 117),Z7442,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4512,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1131,(R Z5472 u106 106),Z1131,Z1131⟩,⟨Z1977,Z7043,Z1977,Z1977⟩,⟨(R u111 Z3257 111),Z7739,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4737 u78 78) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R (R Z5778 u106 106) u114 114),Z1347,Z1347⟩,⟨(R Z2212 u47 47),Z7150,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3550⟩,⟨⟨Z660,(R (R Z4940 u79 79) u90 90),Z660,Z660⟩,⟨(R u32 Z1555 32),Z6769,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2491,Z7305,Z2491,Z2491⟩,Z3791⟩,⟨⟨Z958,(R Z5150 u106 106),Z958,Z958⟩,⟨Z1814,Z6908,Z1814,Z1814⟩,⟨(R u117 Z2783 117),Z7463,(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R (R Z4114 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z5234,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z6935,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2848 117),Z7548,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z243,(R Z4586 u106 106),Z243,Z243⟩,⟨Z1169,Z5568,Z1169,Z1169⟩,⟨(R u111 Z2023 111),Z7071,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z3355,Z7799,Z3355,Z3355⟩⟩,⟨⟨Z515,(R Z4819 u78 78),Z515,Z515⟩,⟨(R u124 Z1430 124),(R Z5852 u126 126),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2290 u106 106),Z7192,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3619⟩,⟨⟨Z710,(R (R Z5000 u79 79) u126 126),Z710,Z710⟩,⟨Z1594,Z6798,Z1594,Z1594⟩,⟨Z2645,Z7366,Z2645,Z2645⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4306 u90 90) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),Z5309,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1929,Z6964,Z1929,Z1929⟩,⟨(R Z2907 u128 128),Z7639,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z303,Z4658,Z303,Z303⟩,⟨(R u32 Z1197 32),(R (R Z5696 u114 114) u126 126),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2068,Z7096,Z2068,Z2068⟩,Z3422⟩,⟨⟨(R u4 Z561 4),(R (R Z4859 u78 78) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,Z6720,Z1500,Z1500⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7243,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3696⟩,⟨⟨Z780,(R (R Z5036 u79 79) u114 114),Z780,Z780⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6846,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u124 Z2709 124),Z7423,(R u124 Z2709 124),(R u124 Z2709 124)⟩,(R (R Z3985 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4394,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,(R Z5402 u90 90),Z1116,Z1116⟩,⟨Z1964,Z7003,Z1964,Z1964⟩,⟨(R u57 Z3015 57),Z7695,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4708,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1296,(R Z5742 u114 114),Z1296,Z1296⟩,⟨Z2147,Z7130,Z2147,Z2147⟩,Z3495⟩,⟨⟨Z601,(R (R Z4899 u78 78) u126 126),Z601,Z601⟩,⟨(R u32 Z1516 32),Z6743,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2469,Z7288,Z2469,Z2469⟩,Z3756⟩,⟨⟨(R Z911 u90 90),(R Z5081 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1736,Z6889,Z1736,Z1736⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7447,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4538,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,Z5490,Z1146,Z1146⟩,⟨(R Z2002 u47 47),Z7048,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u64 Z3272 64),Z7746,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4752 u78 78) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,(R Z5785 u106 106),Z1363,Z1363⟩,⟨(R u111 Z2220 111),Z7161,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3570⟩,⟨⟨Z664,(R Z4952 u79 79),Z664,Z664⟩,⟨(R u32 Z1559 32),Z6775,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2506 u128 128),Z7323,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3803⟩,⟨⟨Z967,Z5164,Z967,Z967⟩,⟨Z1818,Z6912,Z1818,Z1818⟩,⟨(R u53 Z2807 53),Z7475,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4120 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4238,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z5262 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z6939,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u64 Z2877 64),Z7580,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z251,(R Z4598 u114 114),Z251,Z251⟩,⟨Z1175,(R Z5582 u126 126),Z1175,Z1175⟩,⟨Z2033,Z7075,Z2033,Z2033⟩,⟨Z3373,Z7808,Z3373,Z3373⟩⟩,⟨⟨(R Z540 u79 79),(R Z4840 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1470,(R Z5859 u114 114),Z1470,Z1470⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z7196,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3671⟩,⟨⟨Z717,(R (R Z5010 u79 79) u126 126),Z717,Z717⟩,⟨(R (R Z1602 u79 79) u96 96),Z6821,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7384,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4322,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5333 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1942,Z6973,Z1942,Z1942⟩,⟨(R Z2911 u128 128),Z7650,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z332 u79 79),Z4670,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1215,(R Z5703 u126 126),Z1215,Z1215⟩,⟨Z2073,Z7107,Z2073,Z2073⟩,Z3452⟩,⟨⟨(R u68 Z574 68),(R (R Z4867 u78 78) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1504 32),Z6727,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2432 111),Z7252,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3712⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z5041 u79 79),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6856,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u53 Z2724 53),Z7430,(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R (R Z4009 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4418,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1122,(R (R Z5417 u90 90) u126 126),Z1122,Z1122⟩,⟨Z1969,Z7010,Z1969,Z1969⟩,⟨(R u124 Z3098 124),Z7707,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4718,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1305,(R Z5754 u106 106),Z1305,Z1305⟩,⟨(R Z2157 u58 58),Z7135,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3527⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4914 u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1520,Z6749,Z1520,Z1520⟩,⟨(R u64 Z2473 64),Z7296,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3778⟩,⟨⟨Z917,(R Z5100 u126 126),Z917,Z917⟩,⟨(R (R Z1764 u106 106) u114 114),Z6895,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2756 53),Z7453,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4054 u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4550,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1154,(R Z5498 u114 114),Z1154,Z1154⟩,⟨Z2007,Z7056,Z2007,Z2007⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7755,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩,⟨⟨Z459,(R Z4767 u78 78),Z459,Z459⟩,⟨Z1373,(R Z5806 u114 114),Z1373,Z1373⟩,⟨Z2242,Z7175,Z2242,Z2242⟩,Z3577⟩,⟨⟨Z668,(R (R Z4960 u79 79) u114 114),Z668,Z668⟩,⟨(R u32 Z1563 32),Z6781,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2576,Z7339,Z2576,Z2576⟩,Z3828⟩,⟨⟨(R u4 Z980 4),(R (R Z5181 u114 114) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6919,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2819 53),Z7490,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4170,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R Z5207 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z6925,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2834 117),Z7518,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4565 u106 106) u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,(R Z5530 u126 126),Z1160,Z1160⟩,⟨Z2013,Z7062,Z2013,Z2013⟩,⟨Z3333,Z7769,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4787 u78 78) u90 90),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1392 u123 123),(R (R Z5841 u114 114) u126 126),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2267 u60 60),Z7181,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3591⟩,⟨⟨Z675,(R Z4975 u79 79),Z675,Z675⟩,⟨Z1569,Z6787,Z1569,Z1569⟩,⟨(R Z2584 u58 58),Z7356,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4251,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1036 53),(R Z5283 u126 126),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6947,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2892,Z7593,Z2892,Z2892⟩⟩,⟨⟨(R Z279 u78 78),Z4618,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,(R Z5665 u106 106),Z1180,Z1180⟩,⟨Z2055,Z7082,Z2055,Z2055⟩,⟨Z3382,Z7833,Z3382,Z3382⟩⟩,⟨⟨Z546,(R Z4848 u78 78),Z546,Z546⟩,⟨Z1481,(R Z5871 u126 126),Z1481,Z1481⟩,⟨Z2363,Z7221,Z2363,Z2363⟩,Z3682⟩,⟨⟨(R Z730 u47 47),(R (R (R Z5019 u79 79) u106 106) u126 126),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6835,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2667,Z7401,Z2667,Z2667⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4346 u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R (R Z5363 u90 90) u106 106),Z1098,Z1098⟩,⟨Z1950,Z6983,Z1950,Z1950⟩,⟨(R u57 Z2928 57),Z7669,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4690 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1230 u96 96),(R (R Z5715 u106 106) u126 126),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2080,Z7116,Z2080,Z2080⟩,Z3462⟩,⟨⟨(R u68 Z586 68),(R Z4885 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,Z6736,Z1509,Z1509⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7260,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3721⟩,⟨⟨(R u65 Z849 65),(R (R Z5049 u79 79) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z6872,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2736 53),Z7438,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4505 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,Z5453,Z1127,Z1127⟩,⟨Z1974,Z7037,Z1974,Z1974⟩,⟨(R Z3183 u58 58),Z7735,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4732 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1314 u58 58),(R Z5770 u106 106),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2189,Z7146,Z2189,Z2189⟩,Z3540⟩,⟨⟨Z657,(R Z4933 u79 79),Z657,Z657⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z6766,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u111 Z2485 111),Z7301,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3786⟩,⟨⟨Z941,Z5137,Z941,Z941⟩,⟨Z1803,Z6905,Z1803,Z1803⟩,⟨(R u53 Z2762 53),Z7459,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4102 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4186,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z5228,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z6932,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2845 117),Z7527,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z228,(R (R Z4582 u106 106) u126 126),Z228,Z228⟩,⟨Z1164,(R (R Z5549 u106 106) u126 126),Z1164,Z1164⟩,⟨(R u111 Z2020 111),Z7068,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z3351,Z7778,Z3351,Z3351⟩⟩,⟨⟨Z506,(R Z4806 u78 78),Z506,Z506⟩,⟨(R u32 Z1405 32),Z5846,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 Z2278 124),Z7189,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3596⟩,⟨⟨Z706,(R Z4993 u79 79),Z706,Z706⟩,⟨Z1573,Z6794,Z1573,Z1573⟩,⟨Z2634,Z7362,Z2634,Z2634⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4288 u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5302 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6955,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2901,Z7634,Z2901,Z2901⟩⟩,⟨⟨Z297,Z4653,Z297,Z297⟩,⟨(R u32 Z1187 32),Z5679,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2064,Z7088,Z2064,Z2064⟩,Z3417⟩,⟨⟨(R u4 Z555 4),(R Z4855 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1497 u125 125),Z6713,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2367,Z7238,Z2367,Z2367⟩,Z3688⟩,⟨⟨(R u32 Z768 32),(R Z5024 u79 79),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1618 32),Z6842,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2692 u60 60),Z7413,(R Z2692 u60 60),(R Z2692 u60 60)⟩,(R Z3967 u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4366,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,(R (R Z5381 u90 90) u106 106),Z1105,Z1105⟩,⟨Z1959,Z6997,Z1959,Z1959⟩,⟨(R u57 Z3012 57),Z7689,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4704 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),Z5734,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),Z7124,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3467⟩,⟨⟨(R u68 Z592 68),(R (R Z4893 u78 78) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1513 32),Z6740,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u64 Z2466 64),Z7274,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3727⟩,⟨⟨Z879,(R (R Z5056 u79 79) u126 126),Z879,Z879⟩,⟨Z1726,Z6886,Z1726,Z1726⟩,⟨(R u117 Z2744 117),Z7444,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4043 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4513 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,Z5476,Z1134,Z1134⟩,⟨Z1984,Z7044,Z1984,Z1984⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7741,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4744 u78 78) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R (R Z5781 u106 106) u126 126),Z1349,Z1349⟩,⟨Z2213,Z7154,Z2213,Z2213⟩,Z3563⟩,⟨⟨Z661,(R (R Z4945 u79 79) u90 90),Z661,Z661⟩,⟨(R u32 Z1556 32),Z6770,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2493,Z7310,Z2493,Z2493⟩,Z3792⟩,⟨⟨Z961,(R (R Z5155 u106 106) u126 126),Z961,Z961⟩,⟨Z1815,Z6909,Z1815,Z1815⟩,⟨(R u117 Z2789 117),Z7464,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R Z4116 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4214 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z5247,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z6936,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2857,Z7559,Z2857,Z2857⟩⟩,⟨⟨Z248,(R Z4587 u106 106),Z248,Z248⟩,⟨Z1172,(R Z5570 u126 126),Z1172,Z1172⟩,⟨Z2026,Z7072,Z2026,Z2026⟩,⟨Z3357,Z7803,Z3357,Z3357⟩⟩,⟨⟨Z517,(R (R Z4824 u78 78) u126 126),Z517,Z517⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5855 u114 114) u126 126),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z7193,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3620⟩,⟨⟨Z711,(R Z5001 u79 79),Z711,Z711⟩,⟨Z1597,Z6807,Z1597,Z1597⟩,⟨Z2646,Z7373,Z2646,Z2646⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4308 u90 90) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5312 u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1935,Z6967,Z1935,Z1935⟩,⟨Z2908,Z7643,Z2908,Z2908⟩⟩,⟨⟨(R Z328 u79 79),Z4660,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1205,(R Z5697 u114 114),Z1205,Z1205⟩,⟨Z2070,Z7097,Z2070,Z2070⟩,Z3425⟩,⟨⟨(R u4 Z563 4),(R (R Z4861 u78 78) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1501 32),Z6721,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z7244,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3707⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5037 u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6848,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u124 Z2710 124),Z7424,(R u124 Z2710 124),(R u124 Z2710 124)⟩,(R Z3990 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4396,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1117,(R (R (R Z5406 u90 90) u114 114) u126 126),Z1117,Z1117⟩,⟨Z1965,Z7004,Z1965,Z1965⟩,⟨(R u124 (R u122 Z3092 122) 124),Z7699,(R u124 (R u122 Z3092 122) 124),(R u124 (R u122 Z3092 122) 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4713 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1299,(R Z5748 u126 126),Z1299,Z1299⟩,⟨Z2149,Z7131,Z2149,Z2149⟩,Z3501⟩,⟨⟨Z602,(R Z4900 u78 78),Z602,Z602⟩,⟨Z1517,Z6744,Z1517,Z1517⟩,⟨(R u64 Z2470 64),Z7293,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3763⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5084 u90 90),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z1760 u106 106),Z6890,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2753,Z7448,Z2753,Z2753⟩,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4545 u126 126),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1150,(R Z5492 u126 126),Z1150,Z1150⟩,⟨(R Z2003 u47 47),Z7049,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7749,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4754 u78 78),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1364,(R (R Z5788 u106 106) u126 126),Z1364,Z1364⟩,⟨(R u111 Z2222 111),Z7163,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3572⟩,⟨⟨Z665,(R Z4954 u79 79),Z665,Z665⟩,⟨(R u32 Z1560 32),Z6777,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7328,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3806⟩,⟨⟨Z968,(R Z5172 u114 114),Z968,Z968⟩,⟨(R u4 Z1822 4),Z6913,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2809 53),Z7477,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4245 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5266 u126 126),Z1023,Z1023⟩,⟨Z1871,Z6940,Z1871,Z1871⟩,⟨Z2878,Z7582,Z2878,Z2878⟩⟩,⟨⟨Z270,(R Z4613 u126 126),Z270,Z270⟩,⟨Z1176,Z5583,Z1176,Z1176⟩,⟨Z2034,Z7076,Z2034,Z2034⟩,⟨Z3375,Z7810,Z3375,Z3375⟩⟩,⟨⟨(R Z541 u79 79),(R Z4842 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1471,(R (R Z5862 u114 114) u126 126),Z1471,Z1471⟩,⟨Z2348,Z7197,Z2348,Z2348⟩,Z3674⟩,⟨⟨Z719,(R Z5011 u79 79),Z719,Z719⟩,⟨(R (R Z1603 u79 79) u96 96),Z6823,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7386,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4326,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,(R (R Z5338 u90 90) u126 126),Z1070,Z1070⟩,⟨Z1943,Z6975,Z1943,Z1943⟩,⟨(R u57 Z2920 57),Z7655,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4672,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1218,Z5704,Z1218,Z1218⟩,⟨Z2076,Z7108,Z2076,Z2076⟩,Z3454⟩,⟨⟨(R u68 Z577 68),(R Z4869 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,Z6732,Z1505,Z1505⟩,⟨(R u111 Z2433 111),Z7253,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3713⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5042 u79 79) u114 114),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6859,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u53 Z2725 53),Z7432,(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z4010 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4473 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,Z5424,Z1123,Z1123⟩,⟨Z1970,Z7012,Z1970,Z1970⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7708,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),Z4719,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1310 u58 58),(R (R Z5759 u106 106) u126 126),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z2159 u58 58),Z7137,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3530⟩,⟨⟨Z653,(R (R Z4919 u79 79) u126 126),Z653,Z653⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z6751,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u64 Z2474 64),Z7297,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3780⟩,⟨⟨Z924,Z5101,Z924,Z924⟩,⟨Z1765,Z6897,Z1765,Z1765⟩,⟨(R u53 Z2758 53),Z7454,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4062 u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4552,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1155,(R Z5504 u126 126),Z1155,Z1155⟩,⟨(R u111 Z2008 111),Z7057,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7757,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨Z461,(R Z4777 u78 78),Z461,Z461⟩,⟨Z1384,(R Z5809 u126 126),Z1384,Z1384⟩,⟨Z2243,Z7176,Z2243,Z2243⟩,Z3578⟩,⟨⟨Z669,(R (R Z4964 u79 79) u126 126),Z669,Z669⟩,⟨Z1565,Z6782,Z1565,Z1565⟩,⟨Z2579,Z7341,Z2579,Z2579⟩,Z3830⟩,⟨⟨(R u4 Z982 4),(R Z5182 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z6920,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),Z7502,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4150 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22553 ok22553)
