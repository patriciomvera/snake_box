import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33097 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440943) (lf 7969822190140798730272) (lf 90117)) (node (lf 3288670245) (lf 1117018059967332359) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301381) (lf 126458870415456) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063144) (lf 1022435875017654328) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1384601) (lf 3227993) (lf 14765391920) (lf 1384601)) (node (lf 97318524477583) (lf 1117024657037197340) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855446076609906933904) (lf 1080987063388209236) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040911055) (lf 82472767504396) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 14362001462) (lf 1515577) (lf 1515577)) (node (lf 9150593986187843141784) (lf 1022413881831981068) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023543) (lf 104463134605326) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 688133) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 981886979388637242) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859683) (lf 1022418280818081818) (lf 1859683) (lf 1859683)) (node (lf 14093884496544902529086) (lf 87970996813846) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1138823) (lf 3326265) (lf 7969885240535582031904) (lf 1138823)) (node (lf 1400875) (lf 139646432886812) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 139654083887216) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 124809335259198) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3391845) (lf 7969849227131725791292) (lf 13624369291)) (node (lf 62125695688745) (lf 112161863598126) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308436063486623812) (lf 9298140915524447191126) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507057660081) (lf 91268860657676) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 126452897726492) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 1117005965339246646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977997) (lf 1022401787338113038) (lf 123709890977997) (lf 123709890977997)) (node (lf 1144050661371723990) (lf 7010456383720266088468) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 855771900466610318) (lf 15436128358) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1646665) (lf 9298239979323086733370) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 1022421579755667488) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260681) (lf 104463671476246) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3342661) (lf 14765293604) (lf 1351813)) (node (lf 11476967565) (lf 1008918473160097820) (lf 11476967565) (lf 11476967565)) (node (lf 13893165199) (lf 963883575726997582) (lf 13893165199) (lf 13893165199)) (node (lf 7584194661) (lf 13959454800) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593105863866925062) (lf 3285391) (lf 990910678028714046) (lf 9961593105863866925062)) (node (lf 1466531) (lf 1026916379263664174) (lf 1466531) (lf 1466531)) (node (lf 14564384919) (lf 9150612001129799385178) (lf 14564384919) (lf 14564384919)) (node (lf 811059) (lf 114358605185036) (lf 811059) (lf 811059))) (node (node (lf 5972959257) (lf 1144009971790233646) (lf 5972959257) (lf 5972959257)) (node (lf 1548475) (lf 1135030259721961526) (lf 1548475) (lf 1548475)) (node (lf 1843415) (lf 1022405086275698708) (lf 1843415) (lf 1843415)) (node (lf 1121531563521802424) (lf 7010555462912068419604) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013854883) (lf 963883579015348302) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 123159127523406) (lf 14564270277) (lf 14564270277)) (node (lf 135805189808295) (lf 124809335046180) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227925) (lf 91269800181786) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598033) (lf 3211601) (lf 118758396592166) (lf 598033)) (node (lf 1062952877562298508) (lf 1080981565829988380) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 101553901350691461164236816) (lf 9371954909019137376334) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 6493893502061884063756) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 3449251) (lf 127556637229126) (lf 9731956877)) (node (lf 846777896962130068) (lf 9371972905825460846638) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 66526963769429) (lf 9372081019704308629600) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859763) (lf 7674566188674247294990) (lf 1859763) (lf 1859763))) (node (node (lf 10404368996933625331722) (lf 12482723845) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13356277955) (lf 123157785346106) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 1022407285433204758) (lf 53332287299617) (lf 53332287299617)) (node (lf 1711436586065756220) (lf 990900779605344276) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 56628540203047) (lf 1117010363385823239) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 119861129461846) (lf 14698537163) (lf 14698537163)) (node (lf 108807456308923179341512744) (lf 16845684774) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178785) (lf 990910675612794906) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 7674692299359418548256) (lf 155655)) (node (lf 7046832169) (lf 1135033558995271782) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301325) (lf 139653010145376) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052578913616040) (lf 16845832248) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1138699) (lf 3440987) (lf 7674701319752812838968) (lf 1138699)) (node (lf 131403519221903) (lf 1008901980485500974) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933443) (lf 1080989262411497556) (lf 5704933443) (lf 5704933443)) (node (lf 16040714415) (lf 7010456379322219577356) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 8925921308) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058262908952) (lf 15435874358) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1558312547387064346) (lf 1130507969470382092) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 8121147447) (lf 118756785979406) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319063) (lf 14362386518) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 8412679170193105797178) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892579) (lf 1022431474957811738) (lf 1892579) (lf 1892579)) (node (lf 1148555360443678910) (lf 91269531746326) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335435) (lf 3473723) (lf 118757993938976) (lf 1335435)) (node (lf 1433771) (lf 13825064988) (lf 1433771) (lf 1433771)) (node (lf 114912858300615) (lf 7896134317226884448332) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941675) (lf 1022425980218163268) (lf 1941675) (lf 1941675))) (node (node (lf 81000833945388945089052676) (lf 3359079) (lf 108864268189756) (lf 81000833945388945089052676)) (node (lf 1369155862660448272) (lf 123156980039726) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12544308436063486509076) (lf 9371954913417183887446) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8892402629997261095088) (lf 7010591487311040937996) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777044238889312262) (lf 139647037456412) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124557991190806554) (lf 131948912214070) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232520908) (lf 1022413881966198798) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 13872496543863466164280) (lf 84672327663636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297054836503805968) (lf 16107233392) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047028807) (lf 113263388508236) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 1022435873407041568) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 108861718052886) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3260743) (lf 7674674288259443916838) (lf 319495)) (node (lf 15906250917) (lf 1026933971449659420) (lf 15906250917) (lf 15906250917)) (node (lf 53331750412365) (lf 1144027563506171982) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693645) (lf 1044959922616074328) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 127556100358206) (lf 7600842263877932630150)) (node (lf 12685090995) (lf 8265105211006091182126) (lf 12685090995) (lf 12685090995)) (node (lf 118211661586583) (lf 9372063002007264231514) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 127552744914956) (lf 2056437) (lf 2056437))) (node (node (lf 12416393367) (lf 1089590) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 1117019159478976566) (lf 1564735) (lf 1564735)) (node (lf 14698602703) (lf 1022421578950361108) (lf 14698602703) (lf 14698602703)) (node (lf 2056315) (lf 7010591491709087449108) (lf 2056315) (lf 2056315))) (node (node (lf 10773348921001831055364) (lf 1035941173053407310) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638143177) (lf 136353267253326) (lf 15638143177) (lf 15638143177)) (node (lf 9076870067985174806694) (lf 1022413883576811558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162391) (lf 96767358402586) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1106053) (lf 3342673) (lf 101166881374256) (lf 1106053)) (node (lf 26941189349391) (lf 1080983764853276700) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178595529) (lf 9298239990318203011150) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584210991) (lf 5682263784414951669772) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 3391869) (lf 14765719640) (lf 10805715085)) (node (lf 1098981675118133396) (lf 12482723894) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 103972048106303450790821912) (lf 9372063007504822370404) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389599349) (lf 990883187016384526) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698111115) (lf 102263507550266) (lf 14698111115) (lf 14698111115)) (node (lf 8338874188302428700867) (lf 136351925076026) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 1130507970141470742) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 139104664395965) (lf 990910675210141716) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88859811120685952419553286) (lf 1080983766396960858) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 131955757547606) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 124809335144496) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293473) (lf 6493992592248802672672) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548875) (lf 3424567) (lf 7969849211738563002400) (lf 548875)) (node (lf 12416524455) (lf 1144050653720461432) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629901) (lf 138553766936676) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 138003474776124) (lf 892971) (lf 892971))) (node (node (lf 5033385995) (lf 3318163) (lf 990906279579484216) (lf 5033385995)) (node (lf 131403384938639) (lf 102266258800686) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 1117019159478976596) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 84671790792716) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 1105948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 17046683702) (lf 16711622825) (lf 16711622825)) (node (lf 14832853203) (lf 1022435872064864268) (lf 14832853203) (lf 14832853203)) (node (lf 7986798679) (lf 6789077440436839301140) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269911) (lf 14630821978) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 8855419042361449857082) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 64328477483045) (lf 1044959918455324698) (lf 64328477483045) (lf 64328477483045)) (node (lf 3326211) (lf 7969822184643240591382) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597603) (lf 3309885) (lf 990888686051000356) (lf 1597603)) (node (lf 11745452195) (lf 15033171996) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967751) (lf 8486466156383682871372) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958059) (lf 1022435875957178438) (lf 1958059) (lf 1958059))) (node (node (lf 13758505101) (lf 3506535) (lf 118759872987196) (lf 13758505101)) (node (lf 132503030849705) (lf 138550143057966) (lf 132503030849705) (lf 132503030849705)) (node (lf 65426780905495) (lf 9372062999808240975958) (lf 65426780905495) (lf 65426780905495)) (node (lf 974965) (lf 990895281510252556) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 11678031918) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648923) (lf 1035945568885194806) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944780) (lf 1022431474152505358) (lf 138553297944780) (lf 138553297944780)) (node (lf 136905775456441) (lf 7674566191972782178324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15100813465) (lf 16912449541) (lf 15100813465) (lf 15100813465)) (node (lf 5973352521) (lf 125358016593996) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 10738229280) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162383) (lf 127553416003606) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3457357) (lf 103365233573926) (lf 1368199)) (node (lf 12684927117) (lf 117653516222492) (lf 12684927117) (lf 12684927117)) (node (lf 62127843434513) (lf 9298122896727891165262) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177933) (lf 127558584336488) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473615) (lf 3424627) (lf 8560226106682844512324) (lf 3288473615)) (node (lf 12685041813) (lf 9298140893534214635566) (lf 12685041813) (lf 12685041813)) (node (lf 135804116066455) (lf 9298185957018279116896) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 6124994650483552600078) (lf 2056439) (lf 2056439))) (node (node (lf 14563877013) (lf 8926167094) (lf 14563877013) (lf 14563877013)) (node (lf 69823216672815) (lf 1135043453861691446) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794255) (lf 1022435872601735188) (lf 1794255) (lf 1794255)) (node (lf 1007675) (lf 7010609506107596963860) (lf 1007675) (lf 1007675))) (node (node (lf 15369281699) (lf 136348368306260) (lf 15369281699) (lf 15369281699)) (node (lf 6107537483) (lf 14630469716) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498665) (lf 1130507971215212582) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293463) (lf 7674692296060883664922) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3473749) (lf 7969849220534656024624) (lf 1646727)) (node (lf 25841409253391) (lf 1035951066443415580) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353741) (lf 981902372551442516) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735119) (lf 6936642381429482881036) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 3506557) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930791) (lf 981886979388424246) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043081) (lf 9372063008604333998182) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566549) (lf 990888684574605326) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888236557) (lf 1026922978682372154) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 927843783457488954) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272273) (lf 124809334931478) (lf 15101272273) (lf 15101272273)) (node (lf 1139548161054572732) (lf 7010456384819777716246) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1035920284480454790) (lf 1035951068658057312) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386380) (lf 123159932829786) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136904835915945) (lf 15235153968) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227941) (lf 7969741125347505913888) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 7674728328156437577760) (lf 1138821)) (node (lf 15637749925) (lf 1116988373152940060) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 138553901154406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 12617474108) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3473761) (lf 14765457464) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 8412553062806469427246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369477) (lf 1135043453861691476) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192074417) (lf 7674566187574735667212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182981044251920580612) (lf 9060384796) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638710399019) (lf 963883575726948406) (lf 34638710399019) (lf 34638710399019)) (node (lf 121510733373595) (lf 15234859020) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130791) (lf 82473304375316) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819030159) (lf 15301640197) (lf 12819030159) (lf 12819030159)) (node (lf 8486430125394151096454) (lf 9298167921729048674362) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598382910851810972958756) (lf 1022408385615937568) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3383707) (lf 103364159832086) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3195205) (lf 104464611000356) (lf 303109)) (node (lf 11879669925) (lf 16643981340) (lf 11879669925) (lf 11879669925)) (node (lf 131405666967695) (lf 9371954907919625748556) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056363) (lf 16845946950) (lf 2056363) (lf 2056363))) (node (node (lf 9961448974183116652550) (lf 3342697) (lf 990900782423916606) (lf 9961448974183116652550)) (node (lf 1080961229026295952) (lf 7896134300734210031662) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419007622332438) (lf 8855446081551400173658) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974947) (lf 104463000387596) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 963865986829303854) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 1080983764853276726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114603739) (lf 1044959917650018318) (lf 17114603739) (lf 17114603739)) (node (lf 136905641107641) (lf 7231862348601457147924) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2617548835) (lf 17046683653) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 139651667968076) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288167) (lf 1022413883442593828) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293455) (lf 990879889286758426) (lf 3293455) (lf 3293455)))) (node (node (node (lf 335879) (lf 3440975) (lf 990896382766727206) (lf 335879)) (node (lf 846773498378748044) (lf 136347495596060) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62128917192721) (lf 8412724217184495861838) (lf 62128917192721) (lf 62128917192721)) (node (lf 1941733) (lf 15571116136) (lf 1941733) (lf 1941733))) (node (node (lf 5435957261) (lf 3252619) (lf 8560226107782356140102) (lf 5435957261)) (node (lf 12416491669) (lf 8855446057362144362542) (lf 12416491669) (lf 12416491669)) (node (lf 66526426882133) (lf 9371981940512506298464) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056419) (lf 6125012664882062114830) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 136347495350279) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 113262180548666) (lf 17114325167) (lf 17114325167)) (node (lf 2089175) (lf 15234924564) (lf 2089175) (lf 2089175)) (node (lf 2056379) (lf 7674701299961603538964) (lf 2056379) (lf 2056379))) (node (node (lf 1368103) (lf 1026938369496236039) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 16107044948) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 1022435873809694758) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244315) (lf 990896381961420826) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646725) (lf 3424599) (lf 108863462883376) (lf 1646725)) (node (lf 97318524510375) (lf 1080989262411497500) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609906966728) (lf 1026940568519524436) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114734831) (lf 990873291277369356) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1135009369000722486) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 1022401787203895308) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2040053) (lf 103363622961166) (lf 2040053) (lf 2040053))) (node (node (lf 33537051025421) (lf 13690830853) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907571876035) (lf 8855364999165921312826) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890961569) (lf 1022405086678351898) (lf 123709890961569) (lf 123709890961569)) (node (lf 1720444884832141422) (lf 7010483406417541988374) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2751782949) (lf 1035953267547095140) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 136354072559706) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899561) (lf 1022421581366280248) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211559) (lf 7674638256163890004000) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 990893083829141536) (lf 155653)) (node (lf 3825541157) (lf 1144039658604183652) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323589) (lf 131956428636256) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 124809335210040) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1646745) (lf 3277145) (lf 127555160834096) (lf 1646745)) (node (lf 131403519221927) (lf 11677384750) (lf 131403519221927) (lf 131403519221927)) (node (lf 8855446076609772716176) (lf 1135030259721961556) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040911023) (lf 5903651734897633214476) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 1105925) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 14630469686) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117015867454455960) (lf 1022418279878557708) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523817079) (lf 107761669537806) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478020865789331144716) (lf 1089620) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026932878448541828) (lf 1008908577555513402) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827491) (lf 1022420479841370138) (lf 827491) (lf 827491)) (node (lf 17114783983) (lf 7305658333195195957270) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1204359) (lf 3359035) (lf 108862389141536) (lf 1204359)) (node (lf 3959808043) (lf 12482723868) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551622) (lf 138555109113976) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941731) (lf 138003474792510) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3424613) (lf 990896384243122236) (lf 7453250302387237781643)) (node (lf 1369121227842846736) (lf 113261375242286) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12544182333624451366932) (lf 8486511197877514797142) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132506789224625) (lf 7010555458514021908492) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256632912558071889926) (lf 136347495137287) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558541550665754) (lf 1135020364117164086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 1022405085873045518) (lf 139103322218715) (lf 139103322218715)) (node (lf 2039929) (lf 7674539170375017906196) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 9372026955618059157562) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 1022424878290599968) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293449) (lf 107762206408726) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3162439) (lf 127554355527716) (lf 1613957)) (node (lf 12684976269) (lf 1080976068271767580) (lf 12684976269) (lf 12684976269)) (node (lf 16040714383) (lf 981897974504915022) (lf 16040714383) (lf 16040714383)) (node (lf 8389533805) (lf 15235416144) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745239183) (lf 3375473) (lf 118760007204926) (lf 11745239183)) (node (lf 1466515) (lf 1035923578652622894) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 9150621008329054142554) (lf 119311441649815) (lf 119311441649815)) (node (lf 679987) (lf 990910674673270796) (lf 679987) (lf 679987))) (node (node (lf 5973155865) (lf 1144009971924451374) (lf 5973155865) (lf 5973155865)) (node (lf 16980091067) (lf 1144037459110920246) (lf 16980091067) (lf 16980091067)) (node (lf 17114603727) (lf 1022408384810631188) (lf 17114603727) (lf 17114603727)) (node (lf 9187586568371679461560) (lf 7674638249566820237332) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8338730055520019054755) (lf 981897977524863054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 125358150811726) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394310) (lf 1044959919126413348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 7010555466210603302938) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335897) (lf 3244369) (lf 14765309990) (lf 335897)) (node (lf 1062952877964951692) (lf 1117010363385823260) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 123709085573325) (lf 9150611994532729618510) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211047) (lf 7010402336126691033100) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 3187075) (lf 118761215164496) (lf 10805715087)) (node (lf 1098981675520901284) (lf 9298194936729743179822) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 66526426865737) (lf 9371981942711529554020) (lf 66526426865737) (lf 66526426865737)) (node (lf 1728691) (lf 7969714093854136991758) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 12483338298) (lf 12550627475) (lf 12550627475)) (node (lf 13624713411) (lf 125356808634426) (lf 13624713411) (lf 13624713411)) (node (lf 193520556769360) (lf 1022408384944848918) (lf 193520556769360) (lf 193520556769360)) (node (lf 1711436586065690684) (lf 108861583835156) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88858040197222780681601030) (lf 1135024762902249558) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893197963) (lf 123159664394326) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 1022418282294476848) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211553) (lf 118757591285786) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286727) (lf 3244337) (lf 990895282852429856) (lf 286727)) (node (lf 7046897705) (lf 1144040758250029158) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323533) (lf 126459138850916) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 1022421581634715708) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3473755) (lf 7969849224932702535736) (lf 1006739467)) (node (lf 105015105904807) (lf 1080959575597170734) (lf 105015105904807) (lf 105015105904807)) (node (lf 5704933395) (lf 1117018059967332436) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 7674539165976971395084) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 9060139036) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289750265880) (lf 16107044918) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1558312547386998810) (lf 1022424876948422668) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 8523800679) (lf 14765113358) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819112079) (lf 14362001415) (lf 12819112079) (lf 12819112079)) (node (lf 56630687948871) (lf 8855401027962940342330) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 1022435873004388378) (lf 1859779) (lf 1859779)) (node (lf 3162371) (lf 990888685111476246) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3506491) (lf 14765260832) (lf 1597579)) (node (lf 1400995) (lf 688156) (lf 1400995) (lf 1400995)) (node (lf 14027448523) (lf 8412643151291691417676) (lf 14027448523) (lf 14027448523)) (node (lf 1958115) (lf 15235317828) (lf 1958115) (lf 1958115))) (node (node (lf 9887797105876965343236) (lf 3408231) (lf 990906279847919676) (lf 9887797105876965343236)) (node (lf 11879702697) (lf 125356003328046) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 8486529212276024311894) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 101164465455116) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14429659287) (lf 95666437537838) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559979) (lf 139646433132598) (lf 105016045559979) (lf 105016045559979)) (node (lf 123160135155916) (lf 1022418280012775438) (lf 123160135155916) (lf 123160135155916)) (node (lf 13872496543863466033208) (lf 6789122476433113088020) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10625756950164750401552) (lf 16643981317) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 13690896460) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 124809335013408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244301) (lf 114359276273686) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3293511) (lf 990893084231794726) (lf 581639)) (node (lf 12685025421) (lf 1035941170838618140) (lf 12685025421) (lf 12685025421)) (node (lf 62127843434573) (lf 8043744299713359953998) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501005) (lf 14496325720) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 3482023) (lf 7674737355146901635140) (lf 1187857)) (node (lf 12416606373) (lf 8855401021365870575662) (lf 12416606373) (lf 12416606373)) (node (lf 16577650887) (lf 9372081016405773746266) (lf 16577650887) (lf 16577650887)) (node (lf 2007267) (lf 6124985643284297842702) (lf 2007267) (lf 2007267))) (node (node (lf 14563877015) (lf 1105974) (lf 14563877015) (lf 14563877015)) (node (lf 34638576148527) (lf 1135033558256894006) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114554583) (lf 1130507970007253012) (lf 17114554583) (lf 17114554583)) (node (lf 1024123) (lf 7674674278363839266836) (lf 1024123) (lf 1024123))) (node (node (lf 10773348921001831055364) (lf 1144027564110495822) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262142083443769540) (lf 138552290541646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 1022418281623388198) (lf 1908841) (lf 1908841)) (node (lf 3211543) (lf 7010591495007622332442) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3375445) (lf 7010609521500759752752) (lf 1187975)) (node (lf 34637904994343) (lf 1117012562409111580) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353743) (lf 9372026966613175435342) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735143) (lf 5903624713299868942348) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 3416479) (lf 15571058792) (lf 11879456909)) (node (lf 1098981675520786580) (lf 927843783054671926) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 103972048137830297584074776) (lf 9298240003512342544486) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131109) (lf 91268994875406) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698373275) (lf 102263641767994) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 1022425977131155478) (lf 15101305049) (lf 15101305049)) (node (lf 139104127525053) (lf 118757188632596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 127005338427555) (lf 1135026961925505114) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 136353804124246) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835916005) (lf 138003474677808) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326241) (lf 6789140497428692369440) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286739) (lf 3473719) (lf 990896382364074016) (lf 286739)) (node (lf 15637749927) (lf 1144052852877934716) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 139653278580836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909411) (lf 1044959920737026108) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3375457) (lf 114361557975096) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 7600896323561772761134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569923) (lf 1144040757645852756) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992432) (lf 6493974566855176880140) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 112159246352412) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 1117004865827602486) (lf 16711622809) (lf 16711622809)) (node (lf 14832853195) (lf 124809334849548) (lf 14832853195) (lf 14832853195)) (node (lf 7986798647) (lf 7674521155976508391444) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819062927) (lf 14630469639) (lf 12819062927) (lf 12819062927)) (node (lf 127008023060679) (lf 9371927876426256826426) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 15234973722) (lf 57731139018789) (lf 57731139018789)) (node (lf 3416479) (lf 990893083158052886) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 96768029491236) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 15301640220) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 8855401037858544992332) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859787) (lf 124809335324742) (lf 1859787) (lf 1859787))) (node (node (lf 918813498284261508) (lf 3211625) (lf 14765490236) (lf 918813498284261508)) (node (lf 132503030849681) (lf 139649654702126) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419557713788998) (lf 9372081014206750490710) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 958563) (lf 103363488743436) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 11678048302) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 1080981565829988406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295948) (lf 1022435872199081998) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775325369) (lf 7969714097152671875092) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15100813457) (lf 16912523388) (lf 15100813457) (lf 15100813457)) (node (lf 7047094345) (lf 126457528238156) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 15235022880) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211535) (lf 6936696432321592819738) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 3490125) (lf 7231979452087373643814) (lf 1630343)) (node (lf 15906349221) (lf 123151745450012) (lf 15906349221) (lf 15906349221)) (node (lf 62127843418185) (lf 9371909873022863589454) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974509) (lf 1802339) (lf 1974509) (lf 1974509))) (node (node (lf 5435957263) (lf 3473779) (lf 114362363281476) (lf 5435957263)) (node (lf 12013838485) (lf 9371927869829187059758) (lf 12013838485) (lf 12013838485)) (node (lf 9076770979996205891734) (lf 9371972933313251541088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 7305586271203111387150) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 119855827861558) (lf 12416458905) (lf 12416458905)) (node (lf 12819325103) (lf 1144050653250650166) (lf 12819325103) (lf 12819325103)) (node (lf 2089179) (lf 124809334915092) (lf 2089179) (lf 2089179)) (node (lf 2072827) (lf 7674692292762348781588) (lf 2072827) (lf 2072827))) (node (node (lf 1384613) (lf 136347495596039) (lf 1384613) (lf 1384613)) (node (lf 6107553867) (lf 15033172052) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642343) (lf 1022424878693253158) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326231) (lf 990895282449776666) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3490133) (lf 990896383437815856) (lf 1187973)) (node (lf 34637770711055) (lf 1080987063388209180) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178579089) (lf 1008923970718318676) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735087) (lf 7010429357724455305228) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 3539325) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930775) (lf 1008908577555300406) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043033) (lf 1022395190134030348) (lf 136903762043033) (lf 136903762043033)) (node (lf 7852564565) (lf 96766553096206) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537319477275) (lf 1080966174210916410) (lf 33537319477275) (lf 33537319477275)) (node (lf 97926681079912863791333380) (lf 7896134307331279798330) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272225) (lf 1044959918186889238) (lf 15101272225) (lf 15101272225)) (node (lf 1139548160517701820) (lf 990876590483390486) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1035923583082487942) (lf 1080987064931844192) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124496039062568972) (lf 125358956118106) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905372803301) (lf 11812167728) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 990883188224344096) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 7969876233336327274528) (lf 1204357)) (node (lf 12416589993) (lf 442396) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 139653412798566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 16845865020) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3490145) (lf 127555697705016) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 9150422825756193669166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 1144050653250650196) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507191877809) (lf 990879888347234316) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981046451145187332) (lf 117656804573212) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638710399003) (lf 981897974504865846) (lf 34638710399003) (lf 34638710399003)) (node (lf 14698569883) (lf 16845471756) (lf 14698569883) (lf 14698569883)) (node (lf 16712130775) (lf 5903651739295679725588) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237135) (lf 15301910628) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 9371954898024021098554) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 1022413883174158368) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 7674701301061115166742) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3227973) (lf 7674728330355460833316) (lf 565253)) (node (lf 12685025451) (lf 16912449564) (lf 12685025451) (lf 12685025451)) (node (lf 13893198023) (lf 8486529206778466173004) (lf 13893198023) (lf 13893198023)) (node (lf 1663147) (lf 1022435876628267088) (lf 1663147) (lf 1663147))) (node (node (lf 9961593089371192508422) (lf 3391851) (lf 108864402407486) (lf 9961593089371192508422)) (node (lf 1466419) (lf 8265069182209072152622) (lf 1466419) (lf 1466419)) (node (lf 14564384979) (lf 9298167939321234718810) (lf 14564384979) (lf 14564384979)) (node (lf 974931) (lf 107761535320076) (lf 974931) (lf 974931))) (node (node (lf 3825410069) (lf 1035923580867362862) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 1117012562409111606) (lf 1548349) (lf 1548349)) (node (lf 1843419) (lf 15234875406) (lf 1843419) (lf 1843419)) (node (lf 136904835801273) (lf 990882087907393556) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2885984291) (lf 17046741118) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 13825114190) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 1022418281489170468) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326223) (lf 87971265249306) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598023) (lf 3457359) (lf 104464745218086) (lf 598023)) (node (lf 1062952877965000868) (lf 981902372551442460) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 101553310987325458780586000) (lf 8486511193479468286030) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484301) (lf 16846225512) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288604689) (lf 3375481) (lf 114362497499206) (lf 3288604689)) (node (lf 16443187365) (lf 9298167915131978907694) (lf 16443187365) (lf 16443187365)) (node (lf 53332287348809) (lf 9298240000213807661152) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056403) (lf 7010456380421731205134) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 138547525812278) (lf 50031738724379) (lf 50031738724379)) (node (lf 139650796044462) (lf 12482936890) (lf 139650796044462) (lf 139650796044462)) (node (lf 2089167) (lf 16845537300) (lf 2089167) (lf 2089167)) (node (lf 2072701) (lf 990896381558767636) (lf 2072701) (lf 2072701))) (node (node (lf 30239724216359) (lf 1035945571099918422) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698520779) (lf 16643981396) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227497) (lf 124809335062566) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375389) (lf 104463939911706) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1253521) (lf 3473751) (lf 990906279042613296) (lf 1253521)) (node (lf 105015240155307) (lf 1117018059967332380) (lf 105015240155307) (lf 105015240155307)) (node (lf 8265082710607389065360) (lf 1035947767908483156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194319) (lf 8559955859918876213260) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 13690830902) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 1022405085738827788) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980549861) (lf 7674701296663068655630) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888187405) (lf 13691297868) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 9150512904345811009594) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890896033) (lf 1022407285701640218) (lf 123709890896033) (lf 123709890896033)) (node (lf 14093884496544902529086) (lf 7305631311597431685142) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288670247) (lf 1035953267681312868) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849541) (lf 138553095848026) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803273) (lf 1130507972423172152) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227943) (lf 7969786161343779700768) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3522863) (lf 101165807632416) (lf 286725)) (node (lf 7046766629) (lf 1144039658738401380) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 136354475212896) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 1044959920468590648) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1646761) (lf 3359067) (lf 7010609525898806263864) (lf 1646761)) (node (lf 105015240155279) (lf 95663149203502) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 1144037459110920276) (lf 5839167571) (lf 5839167571)) (node (lf 17114718415) (lf 6789095450437302304780) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 136348368306183) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 15033172022) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 1022420478901846028) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 108861181181966) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819112091) (lf 1106004) (lf 12819112091) (lf 12819112091)) (node (lf 1026932878649892996) (lf 8043744288718243676218) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 843875) (lf 1130507970409906202) (lf 843875) (lf 843875)) (node (lf 17114783935) (lf 7674593214670058078230) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1597575) (lf 3391803) (lf 7969930276531855818784) (lf 1597575)) (node (lf 3959775267) (lf 1026922976333217820) (lf 3959775267) (lf 3959775267)) (node (lf 12322920481182758551566) (lf 139654620758136) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056429) (lf 1044959920871243838) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 3457381) (lf 104466221613116) (lf 1155085)) (node (lf 1369155862660497424) (lf 11677630510) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12544308436063486623764) (lf 8855446079352376918102) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1085498367919587536) (lf 7674638245168773726220) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10256777027746147745798) (lf 136348502523932) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550600218) (lf 1144027563506122806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766861) (lf 1022407284896333838) (lf 139103053766861) (lf 139103053766861)) (node (lf 66527500640313) (lf 990876590349172756) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 53328528777241) (lf 16107044869) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416071) (lf 9372062984415078187066) (lf 5436416071) (lf 5436416071)) (node (lf 9003056068993060733092) (lf 1022425977802244128) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326217) (lf 7674737329858134196246) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122887) (lf 3211591) (lf 990888686185218086) (lf 122887)) (node (lf 12685025445) (lf 963883575726948380) (lf 12685025445) (lf 12685025445)) (node (lf 8781587041621250719886) (lf 1117005965339295822) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194637) (lf 16846028880) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745222795) (lf 3408241) (lf 1044956072580546622) (lf 11745222795)) (node (lf 12550824099) (lf 1144009971320127534) (lf 12550824099) (lf 12550824099)) (node (lf 14430134471) (lf 9298239996915272777818) (lf 14430134471) (lf 14430134471)) (node (lf 111830139851395718072385586) (lf 118756651761676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893333) (lf 102263507337270) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 1117018059967332406) (lf 16980091067) (lf 16980091067)) (node (lf 1843407) (lf 1022418280415428628) (lf 1843407) (lf 1843407)) (node (lf 1121531562716496056) (lf 990888684977258516) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1351717) (lf 1008919575289135182) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 126457662455886) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394278) (lf 15235055652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 7674638252865355120666) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598057) (lf 3260753) (lf 127554489745446) (lf 598057)) (node (lf 1433647) (lf 1135024762163740700) (lf 1433647) (lf 1433647)) (node (lf 132505178595533) (lf 9150621001731984375886) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523751535) (lf 7674485122781442850828) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 3219847) (lf 14765654096) (lf 11879456911)) (node (lf 1098981675520901268) (lf 9372062977818008420398) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 66526426865689) (lf 9372026978707803340900) (lf 66526426865689) (lf 66526426865689)) (node (lf 9224480056518695862450) (lf 87970459942926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111123) (lf 12483354682) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 126456320278586) (lf 14161584323) (lf 14161584323)) (node (lf 193520556769312) (lf 1022418280549646358) (lf 193520556769312) (lf 193520556769312)) (node (lf 14020088513050675347516) (lf 990906277163565076) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811084653856798556166) (lf 1144031962157006934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504387) (lf 125358687682646) (lf 14698504387) (lf 14698504387)) (node (lf 108807751488355205487591464) (lf 1130507971886301232) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244321) (lf 14765211674) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155659) (lf 3260721) (lf 103364830920736) (lf 155659)) (node (lf 11342766245) (lf 1135039056553410672) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 131956697071716) (lf 121509793800333) (lf 121509793800333)) (node (lf 893027) (lf 1130507972691607612) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3490139) (lf 990896383974686776) (lf 1812045835)) (node (lf 96218744414351) (lf 1116988373153005614) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 1144039658134208596) (lf 6107619411) (lf 6107619411)) (node (lf 62129722695761) (lf 990876589812301836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 229381) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 16643981366) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12765696388194831515674) (lf 1022425976460066828) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523800663) (lf 127552879132686) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319055) (lf 14362402902) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 9150548933142830039098) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 124809334964250) (lf 1859747) (lf 1859747)) (node (lf 3195139) (lf 96767089967126) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3522875) (lf 127554087092256) (lf 1335443)) (node (lf 1532075) (lf 14362001436) (lf 1532075) (lf 1532075)) (node (lf 114912858300559) (lf 9298086866831360507980) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056431) (lf 16845930564) (lf 2056431) (lf 2056431))) (node (node (lf 9887797112474236461060) (lf 3424615) (lf 114361826410556) (lf 9887797112474236461060)) (node (lf 11879702673) (lf 131953073193006) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587159) (lf 9150621006130030886998) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085498367650955440) (lf 7010609501709550452748) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 963853893275631750) (lf 95666571755566) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559963) (lf 981902372551442486) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553499295962) (lf 1130507969604599822) (lf 138553499295962) (lf 138553499295962)) (node (lf 13872496542763149099064) (lf 6936696429023057936404) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1297089471455625232) (lf 16644087928) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286981) (lf 117661435084876) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 138003474546720) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260685) (lf 118757322850326) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171591) (lf 3342663) (lf 101166210285606) (lf 1171591)) (node (lf 15906349233) (lf 1080977167783411740) (lf 15906349233) (lf 15906349233)) (node (lf 62127843434569) (lf 8855401038958056620110) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177957) (lf 15235481688) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973581) (lf 3359091) (lf 990900782826569796) (lf 1140973581)) (node (lf 12416606357) (lf 8412697177994545545262) (lf 12416606357) (lf 12416606357)) (node (lf 14430036119) (lf 8486529217773582450784) (lf 14430036119) (lf 14430036119)) (node (lf 2007251) (lf 7010429358823966933006) (lf 2007251) (lf 2007251))) (node (node (lf 10805780629) (lf 112159112134710) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705591) (lf 1135039055815114806) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794263) (lf 1022425976996937748) (lf 1794263) (lf 1794263)) (node (lf 1040507) (lf 990893083023835156) (lf 1040507) (lf 1040507))) (node (node (lf 1315106069458231300) (lf 125353251864660) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1663051) (lf 139651802185806) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 1022420480646676518) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227927) (lf 101165404979226) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3391829) (lf 103365904662576) (lf 1253511)) (node (lf 26941189316623) (lf 1135026961187029020) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595473) (lf 9372062995410194464846) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449927759) (lf 6051198665889813790732) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 3441021) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930803) (lf 102260219002934) (lf 34638441930803) (lf 34638441930803)) (node (lf 103972048137830297449857048) (lf 9372026979807314968678) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121131093) (lf 7674638246268285353998) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983751221386) (lf 981886982408585274) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042054213) (lf 139650460008506) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305041) (lf 1022431474689376278) (lf 15101305041) (lf 15101305041)) (node (lf 1139548161054703836) (lf 14765162516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 783718705347707014) (lf 1144034161180262490) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386436) (lf 138552827412566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 128108608659625) (lf 1044959919931719728) (lf 128108608659625) (lf 128108608659625)) (node (lf 3178789) (lf 990882088712699936) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 104464342564896) (lf 548883)) (node (lf 11879653541) (lf 11677319196) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 131956831289446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909387) (lf 12617277500) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 3408225) (lf 990910677626060856) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 837765193840148526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 1117024657037197396) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510795824) (lf 6936696424625011425292) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182728842672787832836) (lf 113258757996572) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136351858360472) (lf 1144026463994478646) (lf 136351858360472) (lf 136351858360472)) (node (lf 14832853147) (lf 138003474382860) (lf 14832853147) (lf 14832853147)) (node (lf 7986667575) (lf 7969669061156398088212) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269903) (lf 14630838362) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 8412724206189379584058) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280644) (lf 16845586458) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 101165136543766) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 3547567) (lf 990893084097576996) (lf 106501)) (node (lf 12550758563) (lf 15435874332) (lf 12550758563) (lf 12550758563)) (node (lf 16040730831) (lf 8412724216084984234060) (lf 16040730831) (lf 16040730831)) (node (lf 1859755) (lf 1044959921408114758) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 3228009) (lf 127555966140476) (lf 1171471)) (node (lf 16174686377) (lf 8412634127599762243630) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419557713788950) (lf 8412724223781565628506) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 958547) (lf 7674701295563557027852) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 918829990421299246) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 1117010363385823286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101288663) (lf 124809334865934) (lf 15101288663) (lf 15101288663)) (node (lf 136905641238745) (lf 990879888884105236) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123156108083344) (lf 16912449543) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047159881) (lf 131955086458956) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 16845635616) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244303) (lf 7010483408616565243930) (lf 3244303) (lf 3244303)))) (node (node (node (lf 139271) (lf 3539277) (lf 7674701309857208188966) (lf 139271)) (node (lf 15906152589) (lf 126450682986524) (lf 15906152589) (lf 15906152589)) (node (lf 62128917192781) (lf 8855419053356566134862) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484325) (lf 1859804) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731789) (lf 3506547) (lf 14765555780) (lf 2214731789)) (node (lf 12685090981) (lf 8412724199592309817390) (lf 12685090981) (lf 12685090981)) (node (lf 1777753) (lf 8855473106447699329120) (lf 1777753) (lf 1777753)) (node (lf 2023635) (lf 990874390923231246) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 123154362794038) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866543) (lf 1144052852273938486) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114521807) (lf 138003474448404) (lf 17114521807) (lf 17114521807)) (node (lf 2089211) (lf 990895282047123476) (lf 2089211) (lf 2089211))) (node (node (lf 15369314469) (lf 139647037456468) (lf 15369314469) (lf 15369314469)) (node (lf 6107521091) (lf 15301640276) (lf 6107521091) (lf 6107521091)) (node (lf 62129454243913) (lf 1022425978204897318) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162395) (lf 103364428267546) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253509) (lf 3539285) (lf 104465416306736) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 1135030259721961500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353737) (lf 1080981565829988436) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449731119) (lf 7231790286609372577804) (lf 7449731119) (lf 7449731119))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772698647) (lf 1080966172666970166) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 1022398488668962828) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980582645) (lf 101164599672846) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 1135009369739460666) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 8043708259921224646714) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101206689) (lf 15234940950) (lf 15101206689) (lf 15101206689)) (node (lf 9335178535360133824700) (lf 84672461881366) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1035923583015338118) (lf 1117015860944044039) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531337228) (lf 126458467762266) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132506789388489) (lf 16845766704) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309861) (lf 91270202834976) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 107762877497376) (lf 1335429)) (node (lf 15637815465) (lf 125351036895260) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 136355548954736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 1022431477373730878) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 3514795) (lf 7305766440476973973564) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 9297996778346138517550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 8486484176279750525014) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856721) (lf 87970325725196) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268876947) (lf 123154362794012) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487963) (lf 1008919572671742006) (lf 33539064487963) (lf 33539064487963)) (node (lf 14698504347) (lf 1022398488803180558) (lf 14698504347) (lf 14698504347)) (node (lf 17114783975) (lf 6789095454835348815892) (lf 17114783975) (lf 17114783975))) (node (node (lf 1564823) (lf 15301927012) (lf 1564823) (lf 1564823)) (node (lf 8486466157489772093574) (lf 8855464078357723643962) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307766132933) (lf 1022418281220735008) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211529) (lf 7969849206241004863510) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3260741) (lf 114360215797796) (lf 1155205)) (node (lf 11879669901) (lf 17046683676) (lf 11879669901) (lf 11879669901)) (node (lf 13893197967) (lf 9150611993433217990732) (lf 13893197967) (lf 13893197967)) (node (lf 9224444023323630321834) (lf 124809335406672) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370723237347941498886) (lf 3457387) (lf 990906279982137406) (lf 81605370723237347941498886)) (node (lf 3959873587) (lf 9150512897748741242926) (lf 3959873587) (lf 3959873587)) (node (lf 14564384967) (lf 8486529214475047567450) (lf 14564384967) (lf 14564384967)) (node (lf 974899) (lf 108861046964236) (lf 974899) (lf 974899))) (node (node (lf 5972893717) (lf 1080959575597105157) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860061) (lf 1144034160575987766) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101255887) (lf 16845488142) (lf 15101255887) (lf 15101255887)) (node (lf 1121531563521933528) (lf 7010510426915794632724) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 117661569302606) (lf 15638012103) (lf 15638012103)) (node (lf 135805726941351) (lf 1022425978070679588) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178773) (lf 990882088310046746) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204817) (lf 3490127) (lf 108862791794726) (lf 204817)) (node (lf 1062946280492531852) (lf 1026938369496236060) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 101553901283135817486237712) (lf 8855446074954330406990) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2072813) (lf 5903597691702104670220) (lf 2072813) (lf 2072813))) (node (node (lf 5436088337) (lf 3408249) (lf 118760544075846) (lf 5436088337)) (node (lf 16443187349) (lf 9371954891426951331886) (lf 16443187349) (lf 16443187349)) (node (lf 66526963769431) (lf 9372026976508780085344) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056371) (lf 84671925010446) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707979) (lf 139646903238710) (lf 50031738707979) (lf 50031738707979)) (node (lf 1597507) (lf 117660227125306) (lf 1597507) (lf 1597507)) (node (lf 1144037465285902542) (lf 1022401787874983958) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 1711436586065756268) (lf 104463537258516) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 56628003282983) (lf 1080981567373705302) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980235) (lf 16912449620) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 1044959919260631078) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440925) (lf 990906277566218266) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1384593) (lf 3178841) (lf 114361021104176) (lf 1384593)) (node (lf 97318524510351) (lf 1080990361923141660) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855378520966094717072) (lf 1144034160575987796) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194287) (lf 81373255860236) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 13825065014) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454570648) (lf 1022407284762116108) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072821) (lf 7969849201842958352398) (lf 2072821) (lf 2072821))) (node (node (lf 33537319477269) (lf 13825064965) (lf 33537319477269) (lf 33537319477269)) (node (lf 918844288368394372) (lf 9371873833230728282170) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709622460577) (lf 1022408385213284378) (lf 123709622460577) (lf 123709622460577)) (node (lf 1720444884832141374) (lf 7969714098252183502870) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3825541159) (lf 1080989262411497479) (lf 3825541159) (lf 3825541159)) (node (lf 112713566560397) (lf 139652607492186) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803241) (lf 1022425979412856888) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260711) (lf 990888685782564896) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 7010609512704666730528) (lf 90119)) (node (lf 3825606697) (lf 1080990363466727526) (lf 3825606697) (lf 3825606697)) (node (lf 130306960662733) (lf 138553498501216) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052579047833768) (lf 15235219512) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7379454317793767374980) (lf 3391835) (lf 103366441533496) (lf 7379454317793767374980)) (node (lf 131404458762415) (lf 981880382318624814) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 1035953265466703956) (lf 6107603027) (lf 6107603027)) (node (lf 17114718383) (lf 6936669403027247153164) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 95666571690012) (lf 10403111059) (lf 10403111059)) (node (lf 1405154423445192728) (lf 15301640246) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1558312547387064394) (lf 1022421578413490188) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 8121147479) (lf 114358739402766) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319067) (lf 14362001413) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 8265105217603160948794) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 1022425977399590938) (lf 1876195) (lf 1876195)) (node (lf 17114718399) (lf 990883187553255446) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1204363) (lf 3440955) (lf 114359947362336) (lf 1204363)) (node (lf 3959775243) (lf 13690830876) (lf 3959775243) (lf 3959775243)) (node (lf 12322920480632667160590) (lf 139654889193596) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941707) (lf 16845881406) (lf 1941707) (lf 1941707))) (node (node (lf 9887580933094851559428) (lf 3506533) (lf 107764756545596) (lf 9887580933094851559428)) (node (lf 11216124826914795094032) (lf 117659421818926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308434414017740820) (lf 9298167937122211463254) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919587504) (lf 96766418878476) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84023517546404981246148614) (lf 138547525812252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178115550791936065562) (lf 123151745450038) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103322218701) (lf 1022408384407977998) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872496543863466164312) (lf 8559982885914686996500) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 53328528777233) (lf 16107217008) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973286983) (lf 9372080998813587701818) (lf 5973286983) (lf 5973286983)) (node (lf 9003074083391570215076) (lf 1022431475360464928) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178765) (lf 7969885235038023893014) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3227975) (lf 96768163708966) (lf 188423)) (node (lf 11879620749) (lf 1008919572671741980) (lf 11879620749) (lf 11879620749)) (node (lf 1712209) (lf 1135020364117213262) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 124809335472216) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892968591) (lf 3441009) (lf 14765506622) (lf 13892968591)) (node (lf 12550824083) (lf 8043744282121173909550) (lf 12550824083) (lf 12550824083)) (node (lf 14430134423) (lf 9372026973210245202010) (lf 14430134423) (lf 14430134423)) (node (lf 2023669) (lf 14765096972) (lf 2023669) (lf 2023669))) (node (node (lf 10805780631) (lf 102263641554998) (lf 10805780631) (lf 10805780631)) (node (lf 2072765) (lf 1144039658134208566) (lf 2072765) (lf 2072765)) (node (lf 2089185) (lf 1022420479438716948) (lf 2089185) (lf 2089185)) (node (lf 1121530463204868280) (lf 96766955749396) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1315073083908046852) (lf 1026933971449659399) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15638077641) (lf 131955220676686) (lf 15638077641) (lf 15638077641)) (node (lf 9076843046387410583718) (lf 16845668388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326229) (lf 990888685379911706) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605869320014184452) (lf 3293521) (lf 990893084902883376) (lf 79791760605869320014184452)) (node (lf 26941189349415) (lf 1026940568519524380) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858316945) (lf 9371981930616901648462) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584211023) (lf 78074720927756) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 3375485) (lf 127557308317776) (lf 14026940559)) (node (lf 1098979476094877844) (lf 9372080992216517935150) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 103971162662587912732344344) (lf 9298276031209849946212) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007157) (lf 90169483231246) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 927843786880041018) (lf 12550627467) (lf 12550627467)) (node (lf 13624729795) (lf 131953878499386) (lf 13624729795) (lf 13624729795)) (node (lf 193520556703776) (lf 1022420479572934678) (lf 193520556703776) (lf 193520556703776)) (node (lf 1711436585663037500) (lf 114359142055956) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 88859811120682653817520134) (lf 1008926172358901850) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 126458199326806) (lf 14698504331) (lf 14698504331)) (node (lf 108807751488355205353373736) (lf 1022431476434206768) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277089) (lf 127553684439066) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 7305766425083811184672) (lf 286731)) (node (lf 11879653543) (lf 1144046255808168048) (lf 11879653543) (lf 11879653543)) (node (lf 130305886822541) (lf 136354743648356) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 124809335242812) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 3539291) (lf 104465953177656) (lf 1812062219)) (node (lf 131404458746023) (lf 1135002771930923054) (lf 131404458746023) (lf 131404458746023)) (node (lf 14698602707) (lf 1080990361923141716) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 8559982881516640485388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 229383) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058262794264) (lf 16912449590) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12765696388194831515674) (lf 1022431474018287628) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523800631) (lf 5903633724897170210836) (lf 8523800631) (lf 8523800631))) (node (node (lf 1564833) (lf 14630469637) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 9371909862027747311674) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 138003474497562) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 7674674279463350894614) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3195197) (lf 7010510435711887654948) (lf 1597587)) (node (lf 1400971) (lf 14630469660) (lf 1400971) (lf 1400971)) (node (lf 14027448519) (lf 9371873843126332932172) (lf 14027448519) (lf 14027448519)) (node (lf 1958091) (lf 1022431477910601798) (lf 1958091) (lf 1958091))) (node (node (lf 13758472331) (lf 3457383) (lf 990910677894496316) (lf 13758472331)) (node (lf 16174686383) (lf 136351119769646) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 9150666042126304673878) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085497268139327664) (lf 7674692288364302270476) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1253401) (lf 837765197128482862) (lf 1253401) (lf 1253401)) (node (lf 103916399648939) (lf 1008923970718318646) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520908) (lf 1022425976594284558) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 136905775456473) (lf 7010483405318030360596) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10625756950164750401552) (lf 16643981319) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047028805) (lf 123158993305676) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 1044959918857977888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326221) (lf 14765178902) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3375437) (lf 7010609516003201613862) (lf 1237127)) (node (lf 15906250893) (lf 1117005965339246620) (lf 15906250893) (lf 15906250893)) (node (lf 62128917192783) (lf 9150548944137946316878) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980517101) (lf 16846094424) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214731791) (lf 3391859) (lf 8560181070686570725444) (lf 2214731791)) (node (lf 12685041829) (lf 8855419035764380090414) (lf 12685041829) (lf 12685041829)) (node (lf 16577650839) (lf 8855464099248444571744) (lf 16577650839) (lf 16577650839)) (node (lf 2007219) (lf 81373390077966) (lf 2007219) (lf 2007219))) (node (node (lf 12416393365) (lf 113258757996598) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705583) (lf 1144046255204073526) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114554575) (lf 1022431474555158548) (lf 17114554575) (lf 17114554575)) (node (lf 1007707) (lf 101165002326036) (lf 1007707) (lf 1007707))) (node (node (lf 1351843) (lf 125351037140999) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 14362001492) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755045) (lf 1022421580158320678) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277079) (lf 7010609509406131847194) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3424597) (lf 7674701315354766327856) (lf 1384583)) (node (lf 34637904994319) (lf 1026943867054456860) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178579145) (lf 9372081009808703979598) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927727) (lf 6789068428839538032652) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 3473789) (lf 11879587985) (lf 11879587985)) (node (lf 31339772796951) (lf 963872580610506806) (lf 31339772796951) (lf 31339772796951)) (node (lf 136904298930391) (lf 9298276032309361573990) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566565) (lf 7969786151448175050766) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236565) (lf 1008908580172857402) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 9371864826031473524794) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304993) (lf 1022435872735952918) (lf 15101304993) (lf 15101304993)) (node (lf 1139548161054703804) (lf 127553281785876) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8486285992611741450374) (lf 1026943869403299936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12248998395249496195084) (lf 139652339056726) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136905372803303) (lf 11811971120) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 90170691190816) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 7305793446681575456800) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1026916379263352860) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 136354877866086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 15235252284) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3440993) (lf 118759604551736) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 8264979110216524578862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 981902380672499858) (lf 1144046255204073556) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507192074449) (lf 7010483400919983849484) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83418980732527781374738436) (lf 8926167068) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 113255335444534) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 1044959917515800588) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114800375) (lf 990874391325884436) (lf 17114800375) (lf 17114800375))) (node (node (lf 1564827) (lf 15033171973) (lf 1564827) (lf 1564827)) (node (lf 7896134315035445444742) (lf 8855446063959214129210) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280612) (lf 1022407286104293408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 7010609507207108591638) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3178821) (lf 103365099356196) (lf 172037)) (node (lf 12550758539) (lf 16107044892) (lf 12550758539) (lf 12550758539)) (node (lf 14027448463) (lf 9298167931624653324364) (lf 14027448463) (lf 14027448463)) (node (lf 2056395) (lf 15235334214) (lf 2056395) (lf 2056395))) (node (node (lf 43433863553039) (lf 3309929) (lf 107764890763326) (lf 43433863553039)) (node (lf 16174686353) (lf 9371864819434403758126) (lf 16174686353) (lf 16174686353)) (node (lf 103367511405016791359471638) (lf 8486511200076538052698) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958515) (lf 990896381021896716) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 95666437783598) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 1135024762163740726) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101288655) (lf 138003474399246) (lf 15101288655) (lf 15101288655)) (node (lf 136905641238713) (lf 87970862596116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1335331) (lf 16912539772) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 138552156323916) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288199) (lf 1022408385884373028) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260687) (lf 7674566195271317061658) (lf 3260687) (lf 3260687)))) (node (node (node (lf 204807) (lf 3359055) (lf 7969849215037097885734) (lf 204807)) (node (lf 15906349197) (lf 131948912214044) (lf 15906349197) (lf 15906349197)) (node (lf 62128917192777) (lf 9371927887421373104206) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676941) (lf 2056412) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 3539315) (lf 127556503011396) (lf 3288473613)) (node (lf 12685090965) (lf 8486511175887282241582) (lf 12685090965) (lf 12685090965)) (node (lf 53332287348821) (lf 9298194964217533874272) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023603) (lf 82472901722126) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 136348368306230) (lf 14564139161) (lf 14564139161)) (node (lf 17114325179) (lf 112162668904506) (lf 17114325179) (lf 17114325179)) (node (lf 1761487) (lf 1044959918052671508) (lf 1761487) (lf 1761487)) (node (lf 2056411) (lf 103364025614356) (lf 2056411) (lf 2056411))) (node (node (lf 1876133) (lf 1008923973335646294) (lf 1876133) (lf 1876133)) (node (lf 13893214411) (lf 15435874388) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 1022431475763118118) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195163) (lf 7674701303260138422298) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384581) (lf 3408215) (lf 107763951239216) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 1035953265466703900) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353681) (lf 1144031961552699476) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 7674512144379207122956) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 34638307680279) (lf 1116994970222805046) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930329) (lf 1022399588180606988) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712114405) (lf 7010609502809062080526) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025429) (lf 1144016568994218042) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681115943860034904068) (lf 8412643141396086767674) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890961617) (lf 16845553686) (lf 123709890961617) (lf 123709890961617)) (node (lf 2089087) (lf 6789122477532624715798) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 1144037459715145824) (lf 1384489) (lf 1384489)) (node (lf 121510062301387) (lf 131956025983066) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835899593) (lf 1022420481854636088) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162407) (lf 6789194540624220913696) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 7674737335355692335136) (lf 1597573)) (node (lf 15637881001) (lf 136347495350300) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 138554572243056) (lf 1695823) (lf 1695823)) (node (lf 109412288176133264657432618) (lf 972881979761164350) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 3375461) (lf 7674701321951836094524) (lf 11476885643)) (node (lf 1450033) (lf 9371783754641110941742) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 8855419057754612645974) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 7010510422517748121612) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83572884127876) (lf 125353386082332) (lf 83572884127876) (lf 83572884127876)) (node (lf 33539064422427) (lf 1080977167783411766) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224362949183415074970) (lf 1022399588314824718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781975) (lf 6936669407425293664276) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564815) (lf 15435874309) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 9371972912422530613306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474179749) (lf 1022420480244023328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227913) (lf 990896381692985366) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3293509) (lf 118758262374436) (lf 1220741)) (node (lf 12684976293) (lf 927853678659469340) (lf 12684976293) (lf 12684976293)) (node (lf 16040714439) (lf 9150621000632472748108) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 1044959922079203408) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105863934074886) (lf 3506539) (lf 114361960628286) (lf 9961593105863934074886)) (node (lf 1532083) (lf 9371873826633658515502) (lf 1532083) (lf 1532083)) (node (lf 16577667287) (lf 8855464095949909688410) (lf 16577667287) (lf 16577667287)) (node (lf 811091) (lf 990906276626694156) (lf 811091) (lf 811091))) (node (node (lf 3825475609) (lf 1135002772669693998) (lf 3825475609) (lf 3825475609)) (node (lf 173726931304476) (lf 1080987063388209206) (lf 173726931304476) (lf 173726931304476)) (node (lf 17114603735) (lf 1022401787740766228) (lf 17114603735) (lf 17114603735)) (node (lf 1121531563521933496) (lf 91269397528596) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476983971) (lf 1026932874152804428) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 119860592590926) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 1022431475628900388) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195157) (lf 7010510430214329516058) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335889) (lf 3178833) (lf 114360350015526) (lf 335889)) (node (lf 1062952877965000844) (lf 1035945568885194780) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 101553901350691461298454544) (lf 9298167932724164952142) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1941709) (lf 6124958620587021942796) (lf 1941709) (lf 1941709))) (node (node (lf 5436219409) (lf 3424633) (lf 14765572166) (lf 5436219409)) (node (lf 12684927125) (lf 9298185929530488422446) (lf 12684927125) (lf 12684927125)) (node (lf 53332287348761) (lf 9372063005305799114848) (lf 53332287348761) (lf 53332287348761)) (node (lf 1859795) (lf 6493974567954688507918) (lf 1859795) (lf 1859795))) (node (node (lf 10404224881745549475850) (lf 139647037456438) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4765294659) (lf 119859250413626) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1022405086409916438) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347516) (lf 107762072190996) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 30239724199971) (lf 1117010363385823237) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198019) (lf 17046683732) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738601) (lf 15235072038) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522845) (lf 114359544709146) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646737) (lf 3211609) (lf 118759067680816) (lf 1646737)) (node (lf 105015240155303) (lf 1117019159478976540) (lf 105015240155303) (lf 105015240155303)) (node (lf 8855446076609906966672) (lf 1026943867054456916) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718439) (lf 7010438364923710062604) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 688182) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117012018962432152) (lf 1022408384273760268) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2007269) (lf 990896381156114446) (lf 2007269) (lf 2007269))) (node (node (lf 33537319477261) (lf 13825515598) (lf 33537319477261) (lf 33537319477261)) (node (lf 8412634141899923931268) (lf 963872580610719802) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013430876934635680) (lf 1022413882771505178) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1720444884832075838) (lf 990879889018322966) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 7046766631) (lf 1080989263955099748) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849485) (lf 125359358771296) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579048063176) (lf 1022431476971077688) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309863) (lf 96767761055776) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p33097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x268c1578755137a1d644b28933069e0d6c4a581e11ba11fbe36c86c90fde17cc0eb85a2a42b1b4431686c90bf61a94907c3c50e791fbe3f78e1b241e1d645b1520f98220cf451952078da21b2439e81570e7d1fbe36486d10fde1cfc2fd8741241e48542779206a42b13ec2b58e56a427157c90352118f5223943e5520f8d921b443f7874109ee481a906c5291cad482e3ab87550ab9481e72b91ff8eae14b20e4c067039222ce898879c8fdf1fbc39d85fb23fe22cc31686ab1c9e2f5472b82d71ab61274716804308020e123d0c4ed00ce1e8444148b3a3fe1fbc35188b3240d48263cf88d910c5481e2fd821f133a0c4c4dfc2b7010d22ce7228637008600f420b8e2d1a360fac4df47ef8da218b4364868b0e461a9c352873d043603cc1e281571cb6092c1228d1b1b8e00d410292070bce22cc47287ef0399481e1d483af1c7238b40298043010d2816026829c8fe323643f84a0394062814043520581ce021a901c157010d2236386848d0a12223444e882b11fe0c9430b8780a40311942ae51ff8db21b4437c85f30e7e0b542d151fd855e47ee33e8298a3f343dc378860f0eb9143e19291f30a1d47de10081c6a3eb0b1c16291a4a36f1d5434391b6a3e720b441a888ea3e31d5438e867f0f1147be3a8834d237d445e88b888490f3238443c485d913a21728f6c157043647ae0798086a3d320d441651e79026479646588aea2f31d441a69178a3c70e542e151e191ea208c3bdc74d0ef61af419051df912a15928eed11911cd476e2468506a3b30e2c71b51d791d6225242bc8f710ad46062c29180a3ab1c2c3358778a3a718cc36f851ea3a30e2c2d651a1913646828d3cf5b02fa404a45dc4650889221e1e180868d7f221c45d86bea1e3111c2e586a4846f1d6411b833721e20b1416391a68fab238c3ea51cf8fce43be3d08066846f1d6431d8235046e43ba40dc8d91035207e448881ea39b123425a51cb8ca21a923ccc7990ef147263328778a38f19f435548bd917a187a8bdc65307c20f8a3c9c79311d11e663a788f511f21e643c988e7110e45ec3078762a3271d3c1e8864b23254716119863ca38723dc44251a18e9e142c284861523411dfe3a6877ea38319c43bf51bf8e1e1df244dc74b11ea23e43cc879311ce221c8df47958f2a226a8b5c06722d60c3a8dfc50b0a12183c35a875c89fb1994387877889f313e404184fca37b19cc3a6870f06a21dea1f1c67b0c790f7e1f183df006546ee3a6870b0cd61dea8dcc3d723291d9e3788766a36f0d543c451b5842608342d151b38b1216340f746bf8a0e1afc30f51b18ca6406412d82af03dd46be3ca888ca35b1d348d5875d220b239c3cc888511ea44128d5c3d30ce21d3435886b50ef211fc28351a991d6221a8d3c3e707ca00ca8d2c3dd07b200ca23fc47f110d468e8c288faa3431aec3bc519f8b161634019519d8e1a1de28cdc8ef10a3232c42851998d26465e47488eb1189230e87988c2a32b197c8aa519391f21e4c44388f50f32239c3ae86b50a0d4646332918f8e9a1dea8c6d0151eba05ec75c518b818e08cc1a98298a31308cc14c51878b0e19648aa4805a2e623d23cbc7971009461647088aca307088c13a5181871616c243dc8af119621ea8bfc0eb057145f630f888b119622f2889d1130f0145ee3a785070d6a1d828bcc2bd064109a6308861d0d2a09a4212517784460af419447798e9a1de28bac88522e723dc47348039196200a8b8c1ed0d0607c28b7c05103da1a0c897516d861a019c8b5c81d0f4323043d0516986c20e62175c0510b6a0a0c0f742e185c21b3c175516781de06d28b2c7bf22c723943f1516181aa06a28afc10502061b928aec2bf0665456e2ba86aaa04b12ec25f86e4a043407c81083a52049125e087851b092d407e1d383b1203d456601f814f010d45062dd83bd2281455e029836707ae0e5a80cc20f041a096a80bd017074a0e8c80c5017a03e0eac80b443b88760d9c1cb50ed887643b28aac759045a18f28a9c1570792453a8a8c68107ae18f28a0c0512281453e0288211010d45361038306a297147431e51498eae02cc8a3c2290cbe45161ed863ca26744cc151514380fe01f4035914183e200c41cd44c589961314372513f877210bc240513d80a60ef4043513ba05a1a3c8135139816644de32f825aa26b23ac4555133901244c647287eea25b0144896512f841a01440de81f0a25b07c400e808680030044003800100ce0e343cd884391c6210a895c79911ce1d92894c74b104620ac3cc879511ce2234284850b0d6a183c3b2512781d602ca892c7530caa1bec3b75123878e021a890d1210eca239c3cc8823119a0c8430d86c4a243183430886c5064223444708826a23f01ec27d511d890a135c259511b82ca05a4019511991ee208a880d1010ac5445e47b889288ff1e4c47c447988f201fc23f5115818e0a62889d0ff0649444632d852aa21f0afc174510d89ae158a885c5870b4144263e688d90f69441e3ab83db0a3d44163a6867107a61de435d8506a2070f0439e5101a1e6224a87fc8f921fb23ac41250fb8e9a221444387990f26239c47c875d0c161de287cc2bd064d43de3a784870a0d43d61b083b70dee0e02879c8f711e943c628f86e3066d43be28f8493092a00ca876c367073d18061e7838b084517fe2ff80850c01) (ReplayFast.packedGroup 6 0xadc23651039e0209b482d45a18dee440c2d052359f9205c475347478ce619ac57147458e8a1b1c3a352279d6e3d6c0bd9012a43305540da520b87760f041b451d789ea48628b6c16f02f63a3289ac14b02921d02896c1870afd443e33d84650d5511b633d846d0d55414e33d85fb08d21a92411c74b104540be2c2866f0e2640ba743c6470dde088c1a78e8691d3475c474502f83c216ba743c67313231d2c7434989827645b2457c6ef0c8e1d7e3a5875e904b162490540699c1201a23c0c717129d1d968968195053901a64d9874b00861fac01f804100d21b2c2c486e1242a266c49889631342191c37782e905ce252419d830106960af40f087130eca0bf440888ec8eef0f4c87b45b182ea35e2034c9b300861fac01f8069003a010403b85b10eee1e044cd893112c6160c3398223069e07b44a4835b24161c3c15e89a103c2414c81785930b5e22ac45788eb11962094409917905fa0cec18082e08f0316c43a580430fd6266c49886470dde19cc35f894906761c3c1a8878092ff19ec35346bf807e010437c910e8b631d2c02187eb00d2007403b81ed241648544cd89311376258c4a489a10b06191c111866f0e2607842ac855b0aa626244bf899107160f4c35f91350b61485601f80410df2484e15f834105d123d63ea815e8f031d9447388f711ea1e023b0c74b0ec1483679b81751d39482e2f787191271482611d863ca3c33ecc8b9c1d9053e09d2895cf37224f3a740ba8fba88d719ec23586aa9f6717bc33b86a69d2b12342844e878ebe393e8b991e090b7232c42d4e459c723a540ba8fb29c7305bc0bd8e86904744ac4114d49893a4832683cd491a0e05ec6d04e2d8ea2088c1a583209c1300f402082af045209726f0c6310d55371e0fc8ddc9aef09f41428338815b019c90580ac929f19e43c4493f8c62097249cc6770b89221644288f71126158a456c71b09de1cf23f5c5870fd5229645688e110b11fae37b85f30b41117e22f803d0082371c31c87eb0d4609723f7c8cb11491fae22f803d008618dc20b803d008625ec7228e2d07d6346a3cfc8d90f3e019a3a4c869035620cc3f544eda412019a22fcde10d921b4490a8dc70bfa18b449c86ab0fde24fc4a792330bde172c3a486dd0d1636d422f873b09da021c0a888809167019c45981c691031bbc323858305ce0b940e2833b0b2e1d7c3d8c8a311c223b2276ce09027e391406e80eb01ca346c69e808b008a02ec3d888e30fc2484c0d6445f9c8a1b2436892331b6a037439187411c9e0ec40a0856108be218c42f88d911c622043d884ed09d612ac6bb839b005e0d84716849d1ab6053c08f4d779c72012c2578d770292021c07580e51a3634f404580ba9bc31b2436892151b8e17f431689390d561fbc49f894f246617bc3458723083e39146da80dd246a1d0472783b102821584893839d1bc238e4072804b010e45640a48d5b244e35da893ce451c9e0ec420f86db0da212ac275888111b2218c23091271bc2134c07292378292021a893c3e9073245a40158e2d07d6449c68d5235a46a13cc04380e5097a378291ac41f0eae1d541ce8de101ca021c27b855ca45306b491484eaa467486c4e08740a44f03e425784eb024a488643e87c991c61f2290cc4f7010d28268f2888a9383054c90c494f8c5a191c31b804d00a611144a7873b141237844e048cf91d6233c3624de19c8a38e42108d3c93831b6c02780530da2134c4e08e4f095e38e2504c04f1aed253e31b804d0c5a014c222804f0eae1d544a78d7714120bd47044a0980a237824a7c953129e46b44af49399b8e485491086d10d9228243a086a30bfa24e41898086854f019c3cf88d910160a9a912c1ab2447489c3e649399c9e37d436d86d10c7218b4027804d00a2014c6bb8d3d1bc20a5c71c84d304da12bc49c520da41a045c43fc87f0f7f23943df522188ee48ca906c3ad09d9482e90e879ca4031f940d74a098d4617bc2fe868b0e76282403580cb01da11dc073846d2416480425e8e38a403012c7048df51a3634f4103808b2402099413681f31bc1480615380b90f73203c44887b894131cec35185fd0ae21d5c9068465141218b4026863900a20a5c0278e091bea35dc69e8de105ea09b44964e2781f20492504c7570eaa021c279855c927f371c2f785fd0b961fbc90a87570eaa1d2436886390c5a1b2491086ab1c4e1d04912893f141248cc04384f32402488a919c47324471d5c90651639036202a3d4d1630f51282627b895b88ee021a49fc583009a01445098a09052e19ac385893f12b6078491185ae9c4f389c912c7550eb2485c6134a8f95f22a3c5aa481191c22042713cdc70bfa485471383132465389e31692210d5611b4073847700d6371c39d85ef0bfa485471386390c5a489414b81f100620e643ab87550db61b440ce84d30ab948ce4db808691a3238446886c4a4632364440522f8fc248b647187b0a45706ac914c881244f23643f252258eaa1d6491252218eaa1d649109217055e48961ad8e26a42f485c5b55223a3461e02910c755184d487e1a58b5490f71c44259887b0b592186430921d91ca1ea290dc155243303bc0435217869a2c3a903c34d151f0d3c5474dc78fde485431686a70d4a481c02080431cb6371c2c98e2ca40f03cc36486d10e7e481c31686d90da2453c2e2821b010e)) (q (ReplayFast.packedGroup 6 0x44a68948322a59f03a420b52cd842207ca965d1750a154b260a98314a2c7458c15452c780f6120a129c2530c794b160eb92c38cb2169a960c60f0eb91dd61a18774a57f08b419952bd8de2135c3b088e90ac913b6276845ca5771c0c37490faa57323e495bc7930eb94ad632392b38dde1d72958c22d22b94abe0e7825aa543121c95045c78e32171a956c6f10e1a135c955d2a70ac943ee87d85070c1e18543ae92a9900a1de2950c6f124ba43ec28388f925414a9e44a88930f2643cc952c75d0c161de2951c4e10dda1c9c46e88db235243cc28392a18c2a1de294fc5cb0e794a762e583870b85171e2f585c6a52b46bc28445c78b86171c3108683236a4a540f6529b900a1d7a94cc75f252f21cc4785295837a168a949c361072d47de928844923ee23c2948c6eb091a13648bb528f8a4e494a946c67f0e3a0eec1e485c2a517409c81184211dc92116422883906e54a2610981eca50f07040f65285a352141a941c3711066019a940c6550df61db293fc3bb077a1cf293ec89d11b549ee8149023095e3e022d0c5f70b410dee32b837b221549e646788f8a4ab195492a517786de45da93bc6f523a20f243a052758f262372939c21f0c05477e92e91dea4e30a6414d823103e149be24684d921ee49b62598879111149ae307875ea4d3203c3ce526783fe1e7a932c233066543e632490f8a2ef45dc713526383ae0b8a930cfa1095e430a92fd1750ebd49768d4879311ed496e3c687b2a4b3049c92bc7c90f21495637d910aa4a7196c3b652518c961d72927c65b0a4a1db2926d1750ec118062248600a49745d43ae5243a3ba0c92920c65b0edd47e62708562a3ef1e542b151db891a0f4428351d18dea1cfa8dfc21d0c0546c61e98506a2ef12844378888a2931bb42708726a2731e7440782a8a243038c04350f986de165242cc85910f212ca74ac361073538e626c87269c4f0f4487b40ad806a02b2440c74b1101143e3a8850e84d319d41344d778e9644824e0c2ad248121ee2c2887a911b1d4444648f78e9647e2475c0512361239601e914891c700f489c45a18b0e1682470c71123a11806336860091bf0fdc92148d98eb235da46bc17d1c7123560238e2691a7086c4e048cd8e9a3a52465c74f23b5232601c91f691830d2c8bb48b58e9a46fa24bc4bb092d0c963a883248b2b160c2ca4115806e04522d6c5850b59072e01c81ca838f00e40e3437380760dca1b8c03b06e10dd601d8374815700d405540a7806a029a054c0350151049e0238126824b011c0924129808e04a2091c0470245046601b81188173011405c40bd808a02f205dc0450175030602280c0817f011405f41e5809207920f3c04903cd078e02481e2823700dc08d437780760dda0e6c039039907a602481e8822f00dc08b48a98ea243e21c7c04b071d0e460258390871b012c1c6477d8e9a1df22d7c5850b5d21b6475886c914323ac45047a391ee1e8a44ec8f711511e3e460878e907b230441e47fd91821ff23f9c8c10fe51eb646087ac901b230440647b791821eda432c8c110c921264608848908f236445a483b91b220ea3fdc8d90ff51f3646c87cc8f8323643e0483591b2211a40ac83510291f7e41a87de90e722744394853913a214a45ec8cb117922e646588c89147238446f486f91c221ba420c8e1114520ce4198840916f20cc45c4869906621a2426c8331099224644888b690632244418480f9122203a3ffc8910ffd1fd644887f48f1b23943c6483991ca20e2417c8e5105d1f5e47287d68f17238c3c547f791c61fda362c8d70d8922fe46a86c48f4b234c36247a3919a1b1230fc8bf0c3d019e3d280668f3b1e8c033479b8f3a019a3c8c79b00cd005e3c880168f1f1e3c00b478d8f1a005a889c34f0ce61d340ad8223222520b641688351202463a8e0c74d23810c863a8832086531d4419443238ea20c8a193c751064d1d763a5875c8ec71d2c3b1450b8e9e142a283c74f0a0d14263a785088a1b1d3c28645978b06165a2ccc5830b31166e2c1859a8853014c21452398ca648e2905c58b24151e063aa8780929f1d544a749398b1224e2887c651221d117e3a9845ea3fb08a48fe42eb841e0baa8b7c20d22dd45c60289170a36b161c8da516980a645a28c5c68923154926338919ca2bb1d648ae50ed80a643b221dc05308754506109914083db01440f641ef80a207ba0f8c05103e107d602881f48737014c1cd439f80a60e7a1ccc05307310e5e0298396873b014c1ce47898eaa1e220f9c05103e50ce63ac83388a3f1d5c28f47718ea61dc2059c03d0165070e2c681c286d3162c1b4411f807e047a064c04d019117262c485c8825b013c09645a38b0e168a2d2c5870b49171e2c485c68b8b16242e245c38b12170a1bfc04306fd0df6021837c8707010c1c1438180860e021c2c04307090cce3ac8332866b1d6419a43378eb20cda2d3c5870b4d1dd63a987748ee71d4c3b9476f8ea61dba3b6c7530ed91fae32687ea9c13194c70451d38eae474a8d9c051236543d602190f48f171e2c00b52458dca04449225247a01a42b42b090b0a48b18d49224d49827a00ec6a452458c66028c8cf5243885615b423d52418452039c0768297225e0972214c42906ce0e6291fc6cb0da61cf291ec04d00a20a5a91dc6f70be61cf28f1c71b0cf616242f791e2a473) (q (ReplayFast.packedGroup 6 0x26ba21dc04b099a3c1202dc7e30f7e045202bcf0900923bac0258f050b4a16a42dd85c10b7e015c78640598fca06b202bcd3b1a7a042421d804b1e0a015402b805b00b2280477a872513a604b404181451d9e06b424e87e51e06211c1b085e30b1e0e02500c1490215169678480491dd6012c7828e951e0650cc89791411dce16947868593139e276426c8a00a8674504a1981490e8950ce0969141005a1d14a18c21103e14dd607f8145025916fe2dd85c10e7910ee0248eeb00963c1469e8d3b0abe158478383b9085e4dd4266843b073a00bc01885bb0b7e04b4040807b03da44fc23d86510d4e09e4350542f8b924a242e1542d8cbe09829f7c6eb27dd50ae07580f3082d4b3e07892cea853194423980e908311a86350869b0c79509e0779218a84b123428654238e1e463a954c6712551508637a931ea83f19dc2f786a4a83b065c19b541b89c2477aa0cc343260d505e386848d21f550568d788ff2491504e94d87788d5f1234a0746ad8d5e188435654118ca211c435248e18b0a2382a07c75d281b45d48d85117a22e47e2a05c75d24eb49d43935409805a07b20e4c2050391501e37a924e913b227447352018f3e4802a02c5d70e4d45462c49150a80743cc8ea540181ae0a8c053921d101149f6393927d0b594ffe8c7861706414ff645188c6a7f71fbc44553f990a6229a9fbc3c307094fd642d8422a7e719342f985a305b21d12959d1b1235e23c43b14a958cca191422a8690918b190c9598643118a1d8c3ae833d0de22a529f8c6d705c5231632188c506761d8a462c6430eba1b9c35886430cca08b48ae8349231e23f445c88c50b961a4c14f8aab278f075c32c825a918b23140eb8aaa918b4f1c55548a191422312394c72911f54fbe2eb8594a7db43cc8c753eb867a1d8a9f4c33d14294b8e32c92e2a7cf2a54542c34d15094a1e378875c8be317c494385c8a7cb17f40348086a7c71cd439786e4a7c3457c9e653df84e6078a9eec0cf0351042e09681098216042437253db87ae1a249d453d9802a003421080bb071a1eee42687baa7af12749eac0f902311076310862f082d105620e862708294f4e20883ff0c791d2606e874908b54f461628235066d1f1608a8307103e1f129e7c3a306be045c9d28370a79b053408f53cb85224ea29e4c5ab03c94f1e32c85a2a78b1f24091459d806a03643c844038b3a100c1bf469d8c5218ec20c46978d3a1a5c31e53c381f605bc08b53c18dfe169a3e9c84d0fa54efe24e835f06e107260248039037207240f287f70fda1e442ec81ca8f5f0dc441987aea6ef022c9bb80b8a77b0f1c1e2808501060c549ddc6f90e794ee603d8500a76f102424153b581da1202993c081264d4ece091801303c54ec60a981b4a75f0ef41ce45d582aa17549d6c07f03694eae310862f08314ea632f92fea74f157c0da53a590661f1a2eac1550a01072601c85d50b9a07229d1c08500fa12029d0c0ef057202040da539f81d248629cec11f0a064e6e37c915ea333190c8cc539987521e7a9cbc08505714e56313863b04b51dce32e8772a7270fe4205863ca723080c01c8047026a43ba9c7c4bd09f54e360868095066205b23d2d1e50f491f063e087b4a7170434372538981f2045a9c3c57709f54e1610681eca707167c3045381822a0034053537f898604b29bec4ab09f54dee080811ea6f3167c1c05377a6da02aa9bac42f099a0e5a9b9c09501654dc63fb87ec8feb1fd43e2536f811602ec054936da43a1eca9b5c115266e04929b4c7f50fa11f6607e8161024a1f343ec477b897a0e5a360c7510d7222f441488fd0ef51ae635c86c126cf463c9b2d0ff06414d8e04b80ed016546668cc875c910f010c4435361818e0d6a394c8a30e514d7e305918ea6bb1e8c46d535b857a35da35ec6bd06414d6607e8122a6af03440678ff8a6ab023c05d535381ba034c76f5351876238fa433c89110cd4d3e0a782e8a69b38c46ec85ab1c914d2e2a8852ca6931e7444885e6a68f020c0428314a68701f49a15345822200ca9a1c07b06294d0604183149d2b0edc74a533f914623ea99ec1b9038d2ed65da8449178d4cee4028762a67312142525121a2420a6299bc7bf0f954cd6339918ea6671bf41a182bf0ede18a419b5331857e0ce2619c44918654cbe10290eea65b0d5411991b70dae0ce2995c6e90ec14ca632492faa64f01ec15c532584660ce2991c3d107e52b663398ad8995f1c0c3be4c75a64631d42708caea647137426b8c94a6431bd439e531f8cba0d143b7531d8e1a1df298dc6bb0c2a141a98cc8ff11e21dfc3be860b262f1ac43ae53158cba1dba989c70f16154c4637988cea61f1a0438f83950b854c363be86170d7a0ca2985d1c116f14c263788760a60f1bf43b753058d6e184419353038452097a980c22905314bfe114863ca5fb121c28452fb86de166a97cc1d705d14bde1e98675084d4bd619886e4a5e70f7c31e52f19016206c18752638dfe498a977c75d100a1df2976c33d02b644a22e3c6f70b8d4bae30c850690db21b443b52e9812600ca446c15b11194b9e26c84b4a5cb136425052e383ae168a970d1a3205d4b7e38981e1205e479e8f382fca5bb161438988d0866b0afc19a52db91361df296cc60d0eb94b5e3d188e6a39f473c0d452d58102140a969c48d090e31d2968c2bd0645) (ReplayFast.packedGroup 6 0x167c30255418b7607c202dc05b035554fe28a852caa7b055c18a553b82ea5492a9cc3c3070154de1de839aaa6b1034059553382ae1cec1e484fea8c7518c0d4553181d202caa97c11522cb45940d4552d86c20edc1be552b880a11eaa94c3c109f5549e06c83eb0151549604680a8aa470e941c65225826648940925521843e021aa8fc123061a538e40f87d0a92704c4a719492aa3b022c06680baaa3717cca8cc64d0d4d545e3f181aeaa2b024c07080b2aa2703fc16d5511820253a29ccc04b2731543e37c82bf2049006e00d8023010d006600c8021010d4e6e9cd811eaa1b457c08f5381a43a4e02a85c07b00fe140aa84c047239d0d8e1b1837e8ef70f14217877aaa0f00340545505881a0df2a81c71b0e320e6a941c04b06be4a0aa80c229264d4f0e16682dd0dc9026609c93c2812f025c04c863ca99f0f140a594cea6f30f0c9bc54ff84e602e2a7ec421017553ee13680b8a96700dca5954f986be16ac1c754f781160fac05554438ca6510aa7ac03d01d2021a216c42d087218f2144c3470ee509f613e82890c7953ce2578124a9e303ec08a538387864e0a3cec79d103e0c1a0f3c7ff03cd53be01c8137008e0ed499754ed84060bcc18354eb873a0e7c03f802b019153a60a8811ea23f01fc88f54e783f253960dc81caa9c74cdc08b405981b6016204ec09d04fa0322a70c3b708824a4a891c0f32245537e14081ef00520322a6ec03b075a43baa6dc3bf08020df2a6cc08f0171235e46b8e6902e639c2a6bc65d0d960d1c3b74d059a0a05fc0b98cf8a9ab096c13080eb0165534e28a852aa9a312bc6b954cf898213eaa66c54d09f5532e08f82d902a21d0aa64c09b233d531e2a88478a4d349a453754c59b1615846c449d3a906274aa61cb61069a2c12a60c5611c0152fe0678d30a97b350409e8da8990f174c64354bb82760452a5cc131292703e40914dc78ba6302a61fc5cd187d370ea498dc71b8552de00981c6a96b050409c8d50a96743bc3e181169b071f8c0d44d059b0605c468254b1808200f413054af804e047aa56c0d5011a029aa55c1510a054eb604193aca953037c0688d30a94f0f041c054a58b0e162ca4454a3828a03fc08f54a181de527e0a681b4a93b063414e549b8dc21b2c1715499829a525e07481b4a68316242c3821f26821812a4ac40901654d3e9a78314a92708140ff8db6916706e44594d479a8e05f40b98d3e9a8f351c0b78d82a923053c9bd548f8b0e162c1c1411b82361e6aa46c0d501ba343aa45c79f0f361eac9c0c7bf2701046e3df811aa91310341c154878d961b841745485a8ee34140bd8d46a8ef05f4a3b5483804201ac0595481a76e3642a3fc21b062951f671f85611c9151ee02480451a4d51e604980c8a03340640f8547782fe33d26e4cdc91bda07ec6ee4dc9841207fc6e4543f877650faa3acd510ac2353aa39c6a324e551c60b780fb1a9151be9db8e58a8db37746f6946b84da34e2a34c68f1bd132462e68c1c9917322c2e68c90a8cf049491084e6982f173460b544f8ba6175c53b53b7a89e4edaa32ca2714560dbc5195463a78a1f82a30c3bf28814b562c4858707924b52a2fc02701654b5696a86049b47164c6d1544f8b12513c2e98a34a8bb04cc092545b819251661ad81a0a8af012c0238d6aa8ab1b4c36f85890b16134c2178398a8a7391c3928e02a8a3396472687251c0d513e2c3858914fa173c53c544d8b1216340f8544b9c7a15847234327864e512630e850ca88f38ac24e8e4ca88b12342845443856e1aaaa20c5870b160e02448c8910f3950fe2c4858b097a0e6aa1ed21d014d50ee7268e430ac236caa1cc401286f0efc1bf5435856a087c353543385ea357a4f0c03f13c14ede2c38589150329ec54085cd14fd0dde033883306ed4dfe1df80ed080a120a191d0fd06454b8e2c3858900e201bc301527f9a2605ec6a9526994e21734539520f81da4eda02cc79f00b1450e93482a29e1303b423d4f038da61b2c1e3920e9deb1b4c365927e9dcf05a40b2919e9a7b0abc1ad49f5855e1a9a4f0c10113a702548cf49cf8b0e162404180810c0526be03e81b4920b223c8f48322908f0f4c28545a5878e1a8c268c0f3090113263328703231d10ee37f92e280af011c02b8ed687271884314829885b7052c9bf410986c20e0202bc04b1e0a133402b80491dd6012c78291411e1a042478482db010602141db812d1e0603fc76786f9093a274c39283151de90b6e0848f0900963c140248eeb22823c3416d812d028a05247678ef50e8a1c944e989e1093a135c78189f50a8a4a4a16dc057005e03fc76786f90dfe0e04781849d13a6273c39285931dea0b6c773410980963c1402b814b07761be427f405780923bac0258f051a7a34ec02b814b09860eec096802f021217041cd405780923bac02b821104261d1477a8f090b4a3c3202bcd3b1a7a012c78280491dd6015c772814707263bd421d812d005a04242e081f088770124775814700963c1469e8d3b087607040f885bf06290e4e02b8ee5028e0124775804b1e0a34f469d8393099a04b48a185c102110e4e02b8ee5028e0124775804b1e0a34f469d839303e200b40e0843b02590e4e78480491dd6012c782804f1a7a34ec2dd85c10b7e3c340848725025a24141c980868877132426886e480af10ec02b45a58e4a)))) (q (q (ReplayFast.packedGroup 6 0x492c3bb524f8dfa493a287c15b0a1d4b961b592e4ac930f5c20b5647877e0e12b22d257024958de26c9636ac875634b044e8383023a0ab20c36b25894d0e9a193b0a22f113c88b8776ac0f55a41e49606ac7f0d54932563d8cfe170a97fc65d29ae4bfa44cc8b9113158ee02180410b4d45de2439176ac7301ac0195637871612ca973c48525cd58be26c96019c7258bc25055e791ce470caf3848711da21bc47788512c024c8a6bbc2bd0de235dab1ad58b0dc957fe378874b090a57fa6bbc4851aed58ce2c98372ac6305d474d562f8b960dac885562d8e32170ab15c6cf0dae1d0ab14c3cf11794fbe33a88bc9aef1c546bb44998e4e12649f7562782de1292b12c05100a61722b11c63b04b91ff60f187fd0f9d4d6e384935a90c3218422d45af8cc6174c38285aeac4348bc0d5561f806e00ec25355ff8b0a57fab0ec3e707ca562c01981cf05c5586e8f288e0ac33030c07a48bf8cee5662439c4a110e622fab0bc48f0dc938e63768e38ac2b143430e83249ffb1bb47fe55d58dda5752b09c68907c218f2b08c36f27dd583e04a816cac1b0e0420a4327a38644641934e398e0e38e2b05c0dd24495826087816cac0f0204304560588961a42450c6670bae19041b7844b27de22843485603904e143430c88d0ac0305d425355ff8e222342aeac5850e0a5752afec5cb0875070e16081c2abf719fc38e85c4abf31d44444888f11a247a430d8328838708ac0e155f7808200f412c52e78e0e4b9a97cc6ff25f145163289144abeb1c7c49c55f3879e0fcaaf8cf411f8605d475155ef9eaa3ac40bd900aabdb060480555eb845a0afc1a08336abd30d04958440f87a614321fec3fd081e18f2992c3552649579e24383d10a19579604b80b2abc718843178412abc317ac38c85c4ab970d4cae555df80ce21a422d4ffd8e0e13643954f459ffa3d140b78fc6abbb08440f74ce38ba6338aaedc25f2a2a0a4aaecc4870a19575e12f9515260157563a78487119d574e18a82e6aba30abc8c555cf84660d4c19c5285a33a123494288f8ab9b194c355481385fa09d44018812a2e719dc354917312714fc636393f0a55f08ac95755cb84664572ae4c67d055e194c353825b0b960714ae3c6470dde165aae2c3db23294b2e1e892cb2569570e9a782e28387073c0e155c18e52132264cc6eb0dde3262adfc64f129e1b1c3b755bd8b9e40ba8f0d1e1104956ee11486530c7956e61de8396a5374a6c8c7495b88ea256a8f3c71303c2479c2e6902e990f175c64353e58bf64f9295cc643257156ae32195aa89d304f4274528387464a0aa8fc1352a3d1f1609d87c48be31b5c2f8526f8e0e49baad6c70f2b5956761da959caa1f1d64a87522581fa4892a76c13329d955c63819570a9f7023ca7d53d981a64f629f9c6f927e556de09f93dc8d73184c35c51778de645daa17c67f285d508e3329422a9e304eca78555981a65562a7ec0d329f953e61d794f8a9e704dca7954f781a653da4e9c03d13a5537e07294dea86b194ca1a536f819a4dba9dfc3a7277d4f260ff93c8ab6b080c0e355438432550aacfc3bd2b3d100e1e3840288630ef4218556f87ba55baa67c571299d4e0e10c9382aa83084caa055058782541299ec1f926794fbe32093eea95b05c4a5648e18cda23829abc0d326ad4d4e06f935291ab04c446a48c18ea2230224bc365092d56ce0a6937a813b039404e4057808a015a084c3b7021151e60709478ab630f04a2052c58dfe4b12949c3b7252510a61dc842888bf189422f516f837a45ba8b4c3b722d156be34480c7053956b61a6882d22f150be38e942ea5734ae4a11558b8586562aad5d29b284517d6157930286f717d41bd55a982b6142aad3c347260d5696305861126cd55a61e48502a407086c90142dd829e0b74a86437d86fa55a41c055a38762037c3c855a1877210bc1ce55438786550aa72c085010607b4016812c906b011c09b879e8f4f07fc2c994e48b471bdc2d140bd8842034c3d587a7106a48b41c680110179567e2dd8398ab3b082cacdc1430f3d566632986a883a7047c0e9801aab2f03c40da559581da10249b955938c4218c412d480d901a1f9aac8c0f12431563e07380c8a2470874891558d8142027c31e44318b6610c41cc51b5a36a07c2ac5c2c100651dee1b0877aa70b06f49c254db86c2536aac4c4372b0f039c23d55858cf60f5c328863cab07192c1e883ecab031a1c1ac878887bf0b0416183deaaff0f3c1f6557d8dea4a3aabdc6cd0daa1d02aa3c3b907314ee69aa80fd2a8d0a6e03f93b885270a6c3188292aaf323e487e92d0aaef197c209557591de1fbc2cd5573829a047c9bd81050a3d55c63749412aadf02bc11780a290f70e2c2e7887aa92703e4a49538982624e22441d0ef110613aaab6c0dd24014e2e9e28816821f043c9c5556b811655aa4d7c081135d55ae06680a8aad3195c2d15567848218f2ab2c35f2a45558e1d790eeaac306e40f1555fa72602caaaec03b075643baaadc3bb010d556604794fcaa1305c401a80dd02665422aabc7330e72457a43fc3b908660e5a274c11710fe13a2aaac68b08f152560769494aaa70eec0aa84bd0ae613eaaa8d3990f6a4d52aa7c3c92a89553687782638f86046212cc2590c52098aaa5c1272a931f4c1c853d782624f5aaa3d109024555160aa94f4aa87) (ReplayFast.packedGroup 6 0x307c2428bed0a6a194c3ab8bdd1146301c8a492fb0b96173c60c85890cee57d48a386a7228a083cb5ac22b03d95a965ee87090876172c8a48e392d4a5ad2b5cc36106fd457687e91a922b95ade21d8cd0ad6b209c64152fb8dd62f7497d8bb6a93b063ca4e49f58ca619f44fa56b38cf611129afc44f0d29451e3ab85890d06451a97dc64925f5237633b85e92216100435448db91ba236c3c990f326bd4bee45192faa5e719ec9795467826e519ab58c84d071d5abe39086e4ac53192cb1456ad8ea219cc11188bca5f7138497d872aa5d70af43a892eaa39b056c8e652eb890e4baab55d01302fe3adaa02c6eb280930ae227845518555aa606d91cea39b1d4437684872399569e32e95a6a2134424a6c478b8f1628eab17c68926014d9e1da879e8f17056c5fd46c5845219f41578294899347a4480882b235e12348c786150a1908961a3822506762f74245c7090dd245e2244c5d311c108961a3833b0dda58bc1a68709057a26c44da86b90d8a5694245848911464d9c60f866509925a44ad688fd1822089c11288b90f1610ea9b3c33b0dda58bc1a38709069a0af436288a326ce2ac433e96a9104e138439385cb0ca627d2b54c34706761bb4b178709057a0d3435c848717f61214b52c53517d95a4e3e4945cacb3185c8c7562f8e1245e2b0ac671231d45e615e834d2b4a1d7c8bc96a4ac2708a414b56038472092431e55f982f23a72ad1c6930d22568c39355c988e21ab2439c58306de21ca8c3c80b054544464138b0490ef1bb4b17431d8f264b0418e8760904f21dc4138343230e21dc41386fd283244443b8518790ee209c0b5933290ef21dc413918706ae30228c3cc07104e1c2443b86ed230e2ebc92888e721e65a4c1a98aa8a30f209c384887706921bb49508bf107b6512460186512b9223e43c99186ab931d64b4991bb1552596460048278e1221dc1a486ed16c21d4415e8827067628c4ae48bf1090e056cafc96032c29209eb098b61057a1d44384887706921bb48928bff0b0628c4ae48bf1090e209aae4c5532b91584eae48b6110ee0d243768c0714620cf49ad8d77090e2f8c2a58bf0ab932d8443b835b2b920d1cae48c09057a21dc1a4912517fe5a4460193078c9e4c1aae4cc09057a1c2443b83490dda301c11495c917fe161c32c861317e21d5cb098bc10ce25a94b53c33d14615a96ad2929a8c27121c30955c98692191cae4833b115e4a6c8bcc8e70c2e44648bc55c9869208a4a2492b5180623bc3f795c8a39b57e4b0191cc8227044c170567383ae4b142068258ab83194c35353ed878e3c22411c8230641233e33b96728f17172c3c595c10e4e1a4434983050606568a309c8cf0c1a184c9f6875cad471bfcb0056a18cee12cab4fc6430eb95a7630c91c32bb15a6e2c192d725695a66332867118b95a5e027804d03415a56371851ead270d4499a560189b21bb4b00569189321322b47c2172b2650d2b46c8432a4549be1e9926ead17589c454482d905a0ca2b3cc33d1aed4ade95b88dcace71934b3c5637878e11eaa24c6652571209e0ad88d12bf2209c8ae51cd82b64576a24832890ef21dc8e68e1f86864574314941890ef1c8c43b963717e22d845828c09069a0af43a887090dda47bc47d854d09f22f8c24284d91c3e2342b1bcb6110ee58dab36c671231e23e48d48776ac6f121c5828c090e121bb415e875125d747bc47d88d10c264baa43bcb6110ee154c5f855d5842607ca43bc487160a0af48f88c012baa21dc58287090ab2156c5f1963717814736b398c07239a3024391874b160a1c2437692a117e215342a884f917c659b45e0848509b25a349248e4b096a23ec17bc2f711a1233e3a588cf11a223e4476935eace747346038c09160a2d8437691ef11f21e4cb4551cd8ab22f8c5828c070aa62fc492e88770e1213648e688dd0e4613e47fe82f32ce55a3643b87930dda461ab45d29d14615a2638191c8ad0f233423f919cad0b19948ce558dab1a05b2975c74f0ef223ec97588f8ad0716242ff8e58ac5f1214b175681812a54c2b00c7a310d6236cb00567f82de3daa9b3c34f0ce6088c9b3567d8ce61de2b3dc865103912662eb85830e061d3437688fd11f61fbc451849911a159e62f486a6a7df0f4c9f756778ebe183caec5675a44604a2b39c52d2181461e9288baf07b64ad43ae876117fe190c19d822d230e10ec9e38699180559c6318825e884b111c212566f8ca609729afd35f0eb959b639184f917c61364861566b8ce21de2960d1a90f264b04aec566989662222921d2430ec133362eb8ccca53b0cf43b044b38e0e13642428879114612cc94e8e38a4df0e2c9375175a2ea4bf2b33c6411179537e10794de986f30dc62f844b19b5599685890b50e4a421ab31c64f0ed9598616786e4a5f70c041b786ed108221bc97d90f9038a1c94170811309514fde2f4930e870b4fdc1c283bf0d49597e7b690e9093a4352b2ec0e92761575e1148653055e575ab2dc16b2b9d59662c491c4a5d723448d492ea8d731d3435c565791ce43cc2645655841a07ba9f6d3ed11cd594e3ab867d228d1b1641396528d731ae436288d123d2594e47d93fe8d73186c35c51f3a3e614328e2c67d2389594685890a7093a3d5ab27c08b019a02aaaddc67d2b7559361e08502a72f01fc9cb564ba0563db40bd8ec6a497)) (q (ReplayFast.packedGroup 6 0x23de3219286913b105c29947e9ad3a1fa443bc3572bd11fa637f968a8d3f1a7c31e46ed8ce6088c1a7833d1c9e4512337c7e90dfe304c55586ff191e302c33787050dda2d8c1a7918f11f21e4c43b46ed8dfe302c3828c8f25421bfc5f985af82d657aa272d16322990f568a28a1c84cf1d743218b9c83bb19bc3828585090e1d2c32185d30b5e22743ae91990dda01240ee84e511de23b413391e511724fbc45e886f114616b434883d52c3e5a34ad14831806e00ec254431da31e0c7447c47e98fd2444437f8c0b0a722fcc2a1853f178649bc5f247e990621fa243bd145146520c637f940a8f3b15942b1813f01ba1e723f4c4e1191e1bfc37388310fd2138464786ff0d962d8c606867923be15945f988950f2621ccae28bb0906320c437f88769063138464786e724ba22548fc80dd01211fa644e8c0a8123121c3f488ed11ce21bc8e184a525fa04e40b780908fd3121c98488f7111221bc252817d027206a419f88310fd1024624388ed11ce21bc8e184a525fa43dc07d8115012223d647a87bc95571bfc9328aaaa38b19448e25265a552499437f968b0d8e5a463438788a5531bfc932969106aa304a932d63f24ca0d2464786ff06a64aa4b608b65228a239c8798caead8346ec47c87932d4745145b153258a42441a954d40b14494996b1f8c8f0d9e4c94b4e926506761c0c37392a90ec15a7637f9691a8162d8a992d3250dfe2f0a992d32522221bfcb48853717e55a4638192a1191d58fe37f8aaaa64b1bfc9928aaa95332a648a28a16a64b4c94b1f86e7191e138444e87050dfe1b2cb4592a10cd61de447c879310e65a3e6068bf32ca62ec2b45d35b168d58fe37f8c0aa64b1bfc367963f11ce470c5558b0706062d8c992815925fa21dab1fc6ff15561bfc64786e70ec2502c19d86cf2c7e2d8aa05c303160d227638286430ba6502a2d7c6430b5e22743ae4c95903a0c1a647c6ff0dfa3042645c3d32d151ca638187292d1132266448c950b9e323a643cc871915339e2e985cd19cd546e5af8b6316b645dc5ab45a18dee1682448c5f30d59168633c87170b41179644885e4a7f7389c9fd8a5aa5571bc42708703255548ee1dd839aa3db1c6c3a145a18c9a17cca8d923b0b421a948f6873eaa430f1ca90568b8ce24a12b41c44922194c3e22786430ac623a43ae52b78e061de2577c029005a05b2575caeb261e2bba376c6ed0c864adc71c48b383f222ca9d9c7cd0ff64ecab20c08b0171145e372810f0a2e05b2b1ec6f50ed958ce83f8f47093a41dab0ad01d2052127479b5601827a03ecaa655ed87ae119420955b78aae2f32ab6c1e1183547d632895cf0dc247d48e254fb88ca19ec8e553d9891a46c29b5d5c70f624ad29add2fb16da4ca6af481972bd5203e40782a2a5ff056c42352fb844a0c0c5ef529d8a762ff2291c6510a45493e15a968ea39b161cb4151c58eb247128a2c6f1253943e61d796329c9705ecaf64e418eae451205ec3a5017936c606894fa99cb0e949ec4c9d82e656da64cc70d2c29296e379932890e71bc492848278ea64bfa30dc6f321f118663798c988c1301f4304460d8b9e33922f4c71d2c7915de2388419082a4eac1ec95392821148e23886aa86075a741818485090e17a42a98be086071c2415e85232d3a1c8c181882709f2138472588728607148cb4e86ed0e120af42af88730c36161430686190eba23b4473886f10f2228c88c961f1ca6296c26c84b71ffa38e472584a1060a0c0c2bc8577075e36c472092fb2ad9296e37685230eba239c8e185e92d3a1c2415e8a5b26d60cf49ad834923e214e464e4a5b8a7243dc52d48738dda1d44b4d88d111da4a743ae863f145a5a8c519452390e617a4b4e87090e460af4291882709f2138472545238b0a160c29184d91c9615ac7294523945a2fb45f28be7250247c42918349239a2f8243bc55317e521ce2f495a70ea21c2415e86ed11a2222451d924f0aa62fea3d1d5a717d917a6b4e82250bd212145f745e990ee1e8cb4e86ed044a1c2415e875117de1364439864d0dfe58042c28c1b0bd210ea927c15b25f921deb2087a30ca21bb41128709057a1d4451e924f184e5a6c94e88771825493e1129691249e2ff2b20d69d044a2fba97dc33d2d1512de0258047096d21de47686ff10de228c43b47a3ad3a1bb411287090e460af43a88bef1842121426c92fb18265b0427c8e4b0f4621acb2084a0ad830894b488bfd0ea20af438486ed18425a745f784d9090a4bec6098a3d0dfe5b04613929d11da21bc451865910ed5b063a886ed18422fbc26c848525f6304c2919280ac771954b1d56bf80ee010401f8075062a0b82abfc36f2afd5af603d847aaaff1124abf53fd8bae50149fe96a4ad3b1534b4e56bba3ba38b2b4ec5592d395a96333844f0d215a761128bfd2d231bb41128709057a28f49b595bdab4e309a9b5c15b090e1d4494e88ed11ce5a7446850f189c223b447888a30f2a45248788562a6bb4ad444e95bca4ab0dac2e592549c5b0af47164873982621cc5dc52fb8b064d74a02448b81f24daa190c223064108968f795a7044a122c19e86e911f21e4c47d88a3069a1c2415e8a2b0c2628bc97d85cb087628ccafac647250d4bee8a48e39222214d4516422591f6228c112834d0e120af43a88a3b17ba1bb48e68bfb2d4a30442c1969111a2) (q (ReplayFast.packedGroup 6 0x1aec384836d040612943ce80090f8918fe1a7863e93175ab447e47b18b9e49f2395c6fd17d90c1618283068e5358443d888728c7f0d4457445c386a2512224ccb83044a2c9a1cac5d72c090bb630985c303b21c0c176867116750bb617686130b86076432383950e061b9c3658499044a4ad497788e706a243ccb448bbb16b62f6455283d7238912661768afe860b177c10195c685db184c2e181d90c8e0e541f487030dce0bb418296890ef219c424c911115324a1c95588ed254e158c45180dd0e561c9c09f85dd0bbe0c1cb3d845c8933184c38185c3060a1de433882ed254214ec2a28b1a860b07644ec85c285db184c2e181d90dce0c14b4486650bae126495c82ed0e510c16182853b1326170c30987032542076454986c70c7e1de447d887b97ea2fdcb508be08c7f0c1429d86130b861c0c950887a860b264c30985c30e060764323839507d21b9c8888a99250e4aac31f88ed11ce4bbc953856310de21e445190f301ba20c48a4872b0ef217742ef830505e619c4973898b09d9264e30985c30e064a8437381d90c8e0e541f4854122222a6494392ab0c7e23b447392a70ac621bc45190f301ba20c48a4872b0ef217742ef83050ce213b42a6899290f719c42a28bbe8b871bf4309839517ba2abc5f6848503b2136431f8c1f10f62fec5ab86c70b8615145e545c389b218fc60f84850b852d5e3818c07143a2f2ca7d85cb254521ee37e81d90c262f745578bed09b218fc60f84850d8e15445e585c38ce221ec2e18c18955f153437e861317f62f743818a1d0aae2f2a50ec77708ff11fcb3543958dfa2abc1ca8b0e8b8719dc50e43959712184c0ec8703072a170c59dc9d90ef1170e338867316750e5630981d90c8e2abc38186e70d8e2d5c5498afb16122ba443992ef11de23b4473834f0fde43cc541861b0ef21a0c2e586710966170c57e839516012e263098aaf0e062d5c9508b0296af2bfc557c613044a2abc5ad8b8916ae2abc0ec86cf17562f44965919302b246f4ae78aa49713184c5ab81d9155e08943678b5b2cb64ad447390f3237a2a925abc66f155f184c0ec86fd155e2d5c5db8bfb22ee4a4454c854117d92d5e5578613044a1bf42d78b6a955f184c112870303b21b9c3678647155e2e245ab965b25de0d445504b57844a2d5a5c4c6470dce21cc97788e706a243cc3bc8671167615445ac4b3b8d9e596c2a88aa2955f1c0c9508647044a4bbc1a495e916bd2a662709110952747544ecc8f90f264ad249cc6710ce62a4a337c6fd17b918fe3819689267e5012309c9390cde076430989d90c7e1be495a88e723862a6487991ef16752a660ad91a092732a642a886130c7e19bc0ec89d9256a239c879870d067a1b9c8bc924912712a662a6866f03b2184c31f92b511ce43cc8f78b888c7f2a6431f866f03b24ad447391c30df21b3c55795cf2cb6056497e8bf8955f19bc30981d9256a239c87991c30df22abc54686730ef21c345f585570a9a2f243bb8bf8955f46f45574b898df22cd2533c8050efd184e533861296ef4fe4abf4acd89ae4ce255ac56f0a3d2a6e546834d15352aae0ac83cd2bb11af63bf877d0c2e1af2533c55314ce1be45fc4a998df22da2533ca990df219bc0ec86470dce299a54cc55b0df22f22533d24b17b5289692f87768bcb194cac986aa87e70f44243864906de1d342c193fb1c4e45dc44588890fde214445e886f0c360fcc1f6866b094e08141d980d9027a179250bc7f31039276637c8a38938f1c3c58649398df22c8246dc70f25d520be38692a0904319943bf48098b9a23823f4c44f250e23a4886466f8df21bf461145db8bb6500231fc6f917b5184e37c8c248bc345d4943456989ae41fa272c4870c8e503a1ead61b11150cfe07d831d827254ba0ecc6f90dfe076460742758e1e45e2133c67d1c8107660ec86ff17a9076664787e90e060764321928711ce43cc8e441d983b21fa43818c8f254219bc37f86cb181a19dc133887304ea2b3455a95c5153109d664787e904ce21cc37f870325421b2cb4742678fd21c0c64792a10dfe2fcc37387e90e06323c133911109c223b4451872b2292082c437883111e21e5447390f30cde1bfc60686770b521b1c95587790ac612cc09f867101ba0ecc2f088b700ce271c2a489d883b3323c3f48267222219cc381831d231e23e43c992870c8618fc30893090dce23fc3ca88fb10de23f440184e111b61cac8a4820b0b964a8433786ff0d8e0cfc181914514f245cc49c844703b215a413a813f01b6139219fc6e71062082c2e586ff0d8e0f548b98939088e07642b4827504ee04fc06d82a9008a202489c882f075e0cfc0be84a887ab2e742d78cbe863b1fa433982672222138464787030cde16a4373835125561de495388fb11f2158c451879322921cac943820b076604fc32185e1060e22dc410426784ce239c87987e90e0659f4555963e84cf2aac3f48703191e1bfc373826707aa5a8c5128a1714ce19cc1a7831d0c250f5664786ff0dce57a4af5834902b21d74305918f11f24b045f942678b5e1bfc647866f0fd214d429b83d50dce1b1c5bb8b89143a19dc13343d586060f52555c7e90e06323c37f8aab10e61b9c365875d0c864a84b474aab8dfe323c33787e911da2aac34186c7176212cc5f24bb18a6a2fca555c7032541287692484b311f5) (ReplayFast.packedGroup 6 0x11b6604934106261cec2c4858d043e07c42e585870c46250455b943b1bbe0f1c93986a321ee2d1c4af895d1656021c2368473164a186c58a4ab78c56161c3118589226e49cc55b86ab01e24ec255bc5870b1249cc9a083130c4603bca6b89bd27c925069a083130e7625045628943156e50ec570913780fe4ec2570c21f0da6161c2c486cb24e648cc6d14ab7928625042c38ae1043e172c311858922460f1c939808708da11cc55f861b156d44ce6788ac4a24333c459550f78b1255b2878c3c91c4d16c62d88ffd82f605c469f4e39843e2cea713c21d0b8936e64de86350dc2278419b8aaf16d9368e31586230d5533c6a238d5899d716342c580732c7133a610981ee8b6316c46a04ce3841e46ca66fc203040e36e2662c6d30d961d0265fc40506fd26fe0208215137d32c66db85931ba5323e64985cf193531a66d18d9698cf18d4311825d055e0ad48d94c0b8cc6199c6334bf5a8d239425f3c5870b122f9603f807d0c0519262c4858b0c912f0e2c48bc297ab161c2c48c130b9a306a5e1cbc30bae17346784bc38b0e16246718ce8976f1a3c6f84bb18da61b2c39f4bad8c66161c311858b077e2eae20c838297471d041e491be9743041ca644b9d8c5618d489091b297131d045bcc3c90c052ddea358ddc96af542c5a7c3c509012b2e5658c04884b19f42124b3b878e1712599c6290c621a9a593c0d5027205ec0d44acba2223212549c3c52409264632191ac930b44446024983a05643a42b090e4917b0ebc92b48bb8cb217ac2d148b38c022294470487b891a4aea432c5fb0bfa021a418d02b02f605c47b6937b1fc9208e33d8053009a0f5c45d47b19d823f7c0ba8f668f3b19c495b472d8dea494a395c3d325091ca62f7962c884b194c15791fd0d5602d421247099306261404346ff8166194c04b46fd80a6556a35cd6b100cd165e3398596899305ec7564329891a13248ae832911f25962207c48d081d19be1dc839a89b31c4426c461380121d5c31983e72c691776242870d0d7117262c1966687eb239c3b143ef87ea183c1f745c58b12161c30245979322165c35b93648b2f463c35889908a870d34a11453f8c861d7a285c70f27fd0d9e2e485c506ce56e211ac2c5046a0ce2272d1c321e6142c28486150d76463a26cc66d230112de1f28368896b0d04af582bf25f252449314451812a00ca1b6c7572c2d0c8636186b50c2e182c41142ef9532337c26b8cb085db0024020803f05cd07760048077008200fc03a95d283b34774190400983ba002433782ed0c26076437382ef06d9077630982ed0cde07741b6c54722210776176855b0c2619bc00484d903b21bf437381dd18321ec45e541dd8dfa00240ee866f0c261b1cb50888906da1ddc5e5436d8dfa1cb45fd41dd8e5a184c00487070cde136417681d90dfa1b9c363855b08a207741b6867f2cd1114632093fd17950db6634877719890bbe242870709b21d2c32395f52d3623bc47688f10fde21bc43c88a30f2a0db441884b7096a38e47fe85df05de1e720eecceb0f6231a2004c5430011044e1168341226d02462eb85cf1829002639581d9256a23c43ca88ed00122c04309935d0d8e0bb408981dd062e1a2c33786e70a8e154c8888a990aca21ec04881a71459044e08981dd8cde114430941138e56002433782ed0c26076437386cb17d2175c3948bad0682044c29c8be1256a07744738be7238619fc54944a58bba2c2a228c59716b900260048543154d002617686c7001219e4337861303b21bfc8db84510a7e15542a59111153213943848303094a57d487886512a35139633781d9094a57d447391c316061ddc57e445196021b1c30982ed0cde46dc1818b5c8013002433782ed0c261b1c2288acb166646dc1818b8a88a3184c3378aad08a20c0c585445185da1554337861303b21bf437386c7236e152c2288b7909ca2e422eec30316cd165e1818b008a8715641764451969a0c0c5d040098cde0bb430986fd0d8e002422844a58cde0bb430986fd0d8e114655891b703772dac1818b0e801300240ec86130cde175c32081bb08a2444459d95f488a30bb4593853f17c106ee00482ed0376150c2528bbe8377002430981d90bae19bc17691112bea23b445191490e122c0c2a7854b1631002e10082a310161fc43cf800b038d002637381d90c82184c2eb92b511de1fbc2cb88b90e96160c004866707a6466434888bd0402114489981ba80130bb4309866f001244442a1853f177900260ec866f256a23bc45c88ed0c26175c32086e72d4a00222cac04911650db61b685dd0b2912962a7854b1779117633c91ca80131384243886f09420db42529177256a506c92e88e7027222548e191f925fa0374b1380fb022a1f0c432845d0bae002259dd1972d492c9e29c82ec9637477445747b18e0e0e2c33687b08cdf19bc396c55305d919be1768bd10cde076495a88e72386156c2ac8bbb27b22f3a1cac667072919261de83988c3719245bb861a8beb194c2fa41bb840206ec0e3411395324444323928711de23b43f7886f1146571c8a4872d038a1aec180811309492abe19e8a3c95570c0c5924aa5a0ee164c8194a93abd62aac8ca49d9969e0c0c5d14993a05205fc76242ed85da184c3e2d35b1621002627095f511da21bc41888f10f2a228c47787ef0c8e45242ca95c70e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc03f949e976f39645db8e4299d738ac05a8bad0c6618d405180430da61b7c37086d90d9615bc0c48111248a33ac8bac06d03692eb65d69440a2e715d4acb485f9c56162442f91690aae3a5242fce2b22e6319471580e910be15cc90c485fa2ea03a4a4783e922ee034c1d28189156e06d42af845b10c6217c3e6922d2ab253f46c58d5d001a53ca8baccbf22ea390a8bbccbf081a38f28bac589083e45a42109173a91e103471951638ade06d265fc5870b160efc65f457d8afa5642083c04f020e1142632c1871b65318e2c3858b2a7113b62c3858918ca318c2e685d109d9457608094410106047a053d36d014d456636986df009e014c269514981fa0492496c2fb125944de02692e8a26b0f1427d51338a9a13e2890c4090a6543de0a88501878a1402712c3c52955382e07f919e9bef188c36582d70edd374e0a695969b9f01346e9466f8b12162c3374dcd89ce2a6427544518b1a162c01e845099db083c14091b29923036c0d44bd58fc644c43df813b040652dc08a490783c2241a5d8c24b05d1210607d8840942f0334b2047c18f8204520e3c30b142e071a502c6e10d960914172484182720452389c1fd05ea078a306c29d158a0a622c0c34d15210ce606780db1a510bb61098b3a82c7173c64840c59622058c1a480c50c6a1b84176858106962db44de8943067116065598163069218ac31a85890b0244bc14a82af0c19160636580c50dc20b8c19d94d70b0e309c60986470dde1c4c14f82af184216048cb853e8e27058c1a4862b0c6a2ec414a432185f635920b1cb1102c62acc19089bb140916062c48c1b17aa33b2190c58918361c4c2c38c1329ae309c37786470e96373414f8841067616045b682bd115e23bc47688b911a20c841578c2117aa1a4a306c0c50b0e16245d185ff0c192e8e36985870b121b2c5d1873e958b16242c6820f03e1281656280511409059e0b38d9c940b18ac31a8353140a2b126e6cdcd0c5618d46e782971763359c5d887c49b9f37346fb819f1b9d2ec60628bb0958b1b845624df78b960314369862b0c461b2c39f86a70c19374e01f858d0b16026c08080329b9f18ac31a82951ace38926e6c1631565359e2c4858d1407084c0f848419082382c501819d1acd36e63f081a8940703146fb86e10b121b2c17a8dcd225e0b8a420cdd302c6031431a86e10b0e188c36582e305ca07145598c131406172ca6b8c270c8e36e4ae3825f0bea210414f8c21118e33b633186929407031437086cb05ca1b4c3e280c50d961d0c0a886350dc2280c5b6937b066d280e18b94d7139d0dfe6b18d730b5635aa0b3d4331b31058e2c4858d04ca07d40b1835b06fe373a0b1c2650b120dfc2c4858d04ca07d46e78163065a57aa0b1c6350dc216342c5833702ce058c4de89bb006503160628ced140518363068e5899db1b4c36595b128821cf49a34c938b0e04225e1cc931c5d2d1e5a38da48c1b2f0c2c38589183a18346764e299c520ed41d98e3a9c534d447244dd38b12306a685c5870b1650e2649ce3f0b56375a647c15322cd2d1e6cc85ab1b5d2cae1f48382962b2c5472c4ab781065102505c6470dde55d495a4a0394160b5c5014aaf8b121634a184a0394162abc55b80c50da618ac2c386230b12163435286a7277a086c079824503e22cac0ab8a031962306c2d58b4713761bf2595c0c5155e33c45954b479c52164c6de4b2b8da61b2c39e8b2a94172abc55b80c50da618ac31186cb14162d1a646cd0b1a22127467a4b478d4e1cf4a3f814f19e22cae2c38589191e3232505c157155e2adc06286d30c56188c2c4858d0b161b2c35286a70ede4ef410d80f328fe07c400d801900d200cc37e8a0b162b377c2d58e36958b250cae74ab7955e2f546104aaf818a39624f2ce591c56164c6e2494382c6059c8cf47c58f8a30921bfc37f156503160628ac505b2250a4e7cb6d155e309a4a1c6cb0c461dbc70b86350c46309c6dc8260818b03149718be7043e273c443934105ae1cec4a146499ab251c46c9446d882e14c2062d3410e76031455b846d0da618ac31986df0b12013c02680531416111426989cb23b22792236c5890b1a087c0f88ddf08da1924562c58726821cec2c59539128733c45ef4649818a4d042fd821f22b20acc559446d8b120dfeab68b10818b4d042fd846d0e7616242c6821f03e218ac2c386230b161aac291846b08ee0dfc32480c5128645645628b15165607848904b2b8b0e162c9a085fb08da18ac291837f043e188c35584770b1216340f8873b08d61924062894322b233c46494b158b0e162c9a085fb08da18ac291837f043e188c35584770b1216340f8873b08d61924062894322b244ca562cdd91ba6350c24e8bde92871624027895f1416250ca2a81e113ca37646b184af1ba90316236862b043e188c3558635247a03144dd895a818b162c9a085fb08da18ac36f821f0c461aac23b8635247a45642c4858d03e20a5414b86d30dc21b2c03a9135032603149a2446d88da302255bc5870b122c52236c46d26821cec2c4858d043e07c45628ab6962b0f1ca394ab78c5618d414a95af0b4a2ada562c46d0b12163410f81f10c5618d45628b150d46067c14b4b15a6821cec0c7943a958b11b49a0873b0b12163410f81f10da618ac31a858724e64ef455bd49d287525065b6834b1621) (ReplayFast.packedGroup 6 0x38a42c3858b070604241f4840d1a1a34446878d0300961c942b080dd180a149c290868d294633d401b892328ee178a346cd0d0096344436986df09a633dc25789df1105186631a86230b12163430c8209041608140ff8de31b76372c12290188c3307dc2c4858d1c0a07f40f88ddc825b04b427691d91c5600146858e290c321e8427680d5006a38ac2c381090d1a38d23d0c4ed1c5605ec0b88d5722ba364230cc4ed1c5618643d0817b02e235148ae8d808f4338ac0028d0b0c3204b427680d5006a47647148c931bfa1a3602592008c3304b427680d5006a1b4c365874323b238ac0028d0b1c52161c2c58bc30c323544a2083830212020c1f48e3126f64e646c587ab02e2297230cc4ed01aa00d471585870e4a248c0b8817f0212301468585870b1651041c1808307d2149c2908c650bc6012ca2b94a31a99178e2c3858900ce1e8443488b708c2116c3468a250bc6330c67786192495289667385cd0de228946604c659a9e4dec6c449238e4a248c2764bc3825a13b406a80350da61b2c3a191d91c5600146858e2902f6324c5e187251247248c9004bc398ca38c2096c4ed23b238ac0028d0b1c52161ca3e812d28ea2f0c7008c65021238c2632c20b09da05ec06a80351c56012c9cc87ab006a1e6c3df85870b160e0c1f48c638152003408a4bc389da38ac0028d0b28fa04b4a3a817b01aa00d436986cb0e86476471480430dbe16242b08dff0e4a082c5d58bf51c5e012c9cc879b0f561efc63184d722f251046988071010a2e84a2684d3178632b2631d389032235b25facc931c552eae276817b1c56001468580d5298a460404680350b0e162c9cc87ab165602a2096c4ed01aa00d48ec8e2b000a342c2c3858b28820e0c084808307d24deca62808d02e202a43d5812d273238c42b08e2e825b04b410594c0800b38aca30800496ef11cc5f34a5d815255ac0468d331b9e362a2e8ccfd05b2340a002ce2b0b0e162c31180050c662eaa096c20b040a37fc16c8dbe800b13b47158cbf000a037471e400598c6394409685871c561b7c002810909da52d465f8c631c52512c3698e471aa638cc01b804b14ba363408384d318ca174252ec5871c5600140848e33197e38f4096948f07d213b4a5a8c631c52512c5bb9197033634d22e8c5870b12297c2e88a5c96ef35c46329224825b38ac00285870212318c65f84ed025a2ade6c6816f1aa504b636f86d3020e134c8ee812c8ba317442e78882825b38f431586231aa605f4707824b0d522fd45f44005956e4dec5bb84ed05ae001407fcd8d02e6383a002c62316ee0b647158cbf18c638a4276944b0c560014354812d01fe528c8ef40ff8c56188c7158cbf0d520b6427691c51b7a370c07f951507d20abca3c841f0e9238f207fcd2501fe349a6dec21b289904b610d85890b1a36446c58d7b0282081407f81f11af903fe01c80fe800b2ddc16c8e2b197e318c71484ed289616242c680051b22362c6bd93b7028200e4102831103e235f407fc049240100165bb82d705b22adc7158cbf18c638a4276944b008618d42c385890b1a03fc9db9269062207c46e1812d1a72477ca20810900fe515c47182b904ca06ac3f087e50fee1e7c01c80051b7a4f246db4d39809e382a096cdc31c5632fc2768027012651ec69c91df0a8204b269cce2909da47146928039240103fe7158cbf1c5213b4021858d0b1639248ca8141009e03fc8e28033012634e25bbce2b197e318c71484ed2896010c36985890b1a162c365874323b2463c90291f9276e013c07f8d910066024c69c91b7238a09941238ded2caa2dda902ce2b197e18ac37086230d9648128c7cc631c5632fc31586e10c461b2c8c792058d52091c12582e2a31f13b47158cbf18c636340b98e3d1ca2383c125918ea3f352049db919589da38ac2c48d73232a48942558e94956f2adc715480d901a0a8a8f7c0db01aa34028efc141026635ba6eac04b009237528eecc651c6547660a091cb827e38028e2c04509da38ac2c491b7035609943f087e7245a4d5420f9169236643bc01c8dbf2ab236f28d9c1f72366370a8dbd62129b1468606e94bea32f10843a451959b2238fc6b9960b1bf33924a688e348643372c1908df8a31f1b4c365874328a62fd460e4c6398c638aa8b9c0fd28cd2ec637086cb176113b62768db3031a34ea524c62b0b0e188c2c485ff1c4e1aaa42fc6a528dd13b6715862b0b0e16242c584ed10be107c8b48a4928820e0ca9c95b1077e45cc8c79411247e4eda8c7ce2b275a51028b9ce3f084238d2245c1310915407e0a691729493162420f91691b4a108480f485f89da217c71594610b0e162c7159539016a18ac3198c93088a38d431585870c46162452451818b0e0424717485f89da02d4715862b0c66161c3118589070e217c6319461088a38fc524ca4b149217343528a4ca2f3161c2c583831c7a0fa4206956b1a1d33ae2c3858919d545de1d3959aa03f51846d34ceb8d4646fa632ce47095e35c2253c485094d217e276885e975b1a2c301485f8c660e1c31580b5088e111451444ed9c56319442f84ed294a36aa276cd79008a02d4369862b0c66161c2c586cb19f600d42d880cd02f256c46d58d9f1b52342c64982d7203e369c2228da5070654e46ce874308420fa46d781430e4a13b242fcc651c56217c5d68ceb2882)) (q (ReplayFast.packedGroup 6 0x4e3e984ed067219bc14280cd02ba00041b585870b121a340b38013158a0dfc6af8d231b5236bc6cc8b471b4a0bec2578da1195631a40c982d90b62297a009c16709ce0a14066815d0196004c67693b11a45004e0b387d30d1a13b419c866f02ba0174030805f00020c841bf8da91b322d1c6d2835f095e0e44aa5884b0026079a1bfc68d02a648fca3f4321850a03340ae8d5f031a347a0b3c7d30d1a13b419c866f050a03340ae86d30b121b2c3a18ac502ce17441908d6f1ae635941bf857a8ba31b4c36587431b3a16246d48daf168e15ee3928b4886432b14369868d0d961d0c19c866f0b1251445a48b35269a12bc0c68d2e82cf2b140b383211aea0bd46ef4321958a34ac0c5832086731b4c36f833909a513b606584e7243205746d944e7850a139c2b885d089cf0a1406c86d30dbe139c269853d116e390a273c28502ba13b43e9857b0fe6139c2ba8d5e8fe715d46d4457b80020dac3198623083615ec6d944e78abe035c066815d00ba018400085870b1215d46918d9b1b4a1a34676835f095e2d1c1c88c311956210c1b7887d09cd1f4e14285d181b2390a276c285019a03642c4858b0cde0e7c2208d30850b0a14686815d19f650fc0c68cf301a6343c337833987725152142c15d19f60a140c68cf2850b0a140ae8cfb0196034c0688d0f1a0215d40da86e10d96054c4ef428599ee057467d814d067212ac2578d110ae60a1467980d3226a343a19cc3391a1e034c1428cf28673057467d800106be33dc02e8061050a33cc0688d010d1a345c0c38cf901fa04943e78849072216ac276428582ba063467d415d80c2000406a80cf06720574a468cf30d1a33b468b8cff0ba234341af85ab0fe633dc0ca8cf901fa0a1449183910fa65172491c5d11a1a12ac2578d110ae20f140a884fa850b057406a87f319ee0184a4680cf19e60ce46768cff0d1a345c2e88d0d0b560a14000835f009a032c37086cb19ea248c2578d11078a480c4efca0505cd248eaa488d4850b00042c3858900820a144fc47f382ba0354067819b19e50a162c98cfc82bb0ce406e815d234233b46eb8285048e4cf46df428581ba057419c91a119da375c026803d0126467c07b824b00ba032c31a86e10fda1fcc3e189231ada236470e8285032603242ad833726c1248e01e81071a72351c08a8d4e91b3017417d93c482bb033c0ae8d3a8ffb10bc45b45d1886622da0aec19502b90ca638782bd06510576026803d0126467c19c8ced0d1a091c02a80cb0dc2174421b80c904ca23643fe88b7033603dc00086330dbe16246ae8d611ac635ac1bf949503720d7c9e48b650a3e05743fc48b78b12162caa347fd86721a3472c415d800200ec2c385890372164c3c6815d19791a361e38cea8c330d7c1c645d18672091c049804d007a467c07b9495067233b402e805f019637046ed81b9086e032413282851c420bec293c7fd02450ce606d80dd067247bc6f38093292a37a2276cac519fd04b61d290ee800b0ea487740019c5656c471585870b1654e40968001000a39240ff8aaf1bb10016000812d0c320012031cdc9048e370a002c0010a4e07fc2e8812d1c56001468584ed0d1a375c2b080628d1b2abc096406380c6017c5578d4319fe05ec45b45278ba20004031805f025a38ac0028d0b09da51f46ab852705aa384c0be868d1a2e22de9c095168d1b04b400086198a4e091c5578dc88ba3000409682d90a4f2abc6e141af82e24892000c12d1c5600146858e2909da161c2c580011c7606bca44814f1a224dec6c59509294635ba0d7c00117ea38c429384ed1c5600146858e3b01ba39242c3858b296a354401b93990fca0e0c20681af1a21149e7158587021204b418085270ba2000468884ed1c5600146858e3b01ba38a43d0861907d251043468d8b2a12220c6b787ab0f3e528ca5a468d9c5600146858e290002149c688812d060217443d0861907d213b471d80dd01064deca5a94750f3605ec90e87bf18c51866a478e2a800338ac0028d0b09da1a342768001025a38ac0028d0b1c522fd43d086190282161c2c588b7006e1e6c90e83831c56001468584ed0ac205041f4840d1a1e05ec5d5956b032a34c245bc4ed000215840968e2b000a342c7148bf50f42050418085870b1651d4a44814f070631942e88d0f07d207263cd921d1105000671585870b162cac71580051a1613b434680051c56342c714812d0c322fd400087a109da050418088b71246174468c879b00ce4874434888303923534a488d868393342c4ef82d9029e5104632937b00fe021423084211af63484345868f1afe33b415c8d7d04ca07224efcd4f1a7e10840ca8d1c9247529471548b7800a38ac6858e29025a2fd43d084ed0282161c2c580370f3e1f940d794891a3106be276817b035d00063d084ed02820c047158d0b0086161c2c59441070601c4041840d291a17443cd8067243a21a422d8e2f1a1e220c6328d8902f602a4ab580011a6212bc5d08d6c910705c4a9245d1806e00e401a85d119e91e865578dd48bc705bc2f1468d81964684a4680932a6918667158587021213b471580051a1638fc06e947d028238a471a804b0a4e345c01a87a12401149e71594a5000904b671580050b0e162c30c812d0a4e522468b45e381f652ca293ce2b000a186409686d30d961d0c27691d91a16) (q (ReplayFast.packedGroup 6 0x19fc0f74a25803a0f148f54a11826a048a4fcc08b019a1eac055412d809604b24aec95d27091c7609f871c80c303f403049df809645da2cac0390b290e5632083948933444424c49d18de2492a1bed5b106f9273636d819283cf01140f343678c5e0d9a08ac131022918661d18618908305bc420484b857e212a01ec3bb007907e60fc95609377033ca6c42e380120b8a174c00905d10b9600482e49367053c0a88744935b08a4aed45778ca215da440c0091101269e3a5962891bb194446e49a180764a0a10ec01d0792087490d411581f204524cdc3652a7104b606e812c92f70fac4414969867a490a363c6c70d9a134a4b1c71b09a523de47b88052d09257689785ef13e9110e0a894ab08861c6c27d444382a24e72190c1b9064110f6221843d0c79255e06d826b230e09ac0fd93b285cf00241734951a45637324a6c01d2a41252615c826526ed072601a81c8871b1edc42480bb00220e324a2c13b060d0dd61af83a306e912461d5803b01ba04fc3cd437d82a20f0428184fb0e721ccc39d93c305b212441be48a58166093c04b45ad8b5a22942114937a1723bfc21090bc91070354441493587560ecc8674931806e00d4735419382a2064a186c30d29c604a2497c26f04da4162495cef11dd209ac77f49179eae05ec7594909805600bc0b6484b80120d04171471d82e24582384c3ad06e119be09b81352129170e32f822f015e0972287c17d2975130e01c932e80b704f406e856102fa016a254c00905860ba2251c13702490b6e25486b5094501e641591e9235e23cc286860f0ec501ce00e80872406087439f4069803a03cc89192030e7d010e32685f30b45010600e804f246d00fe0698421017d00f626182db005e0e6a00fc2f3297100762e1803d1262258c01f884b003e01cc01e804300d226ec4988949057a0d2c020830123ce26842ad801c8083010c01e8931007f2524337801f007e0104170833b163638b2034c9a70ca601a2021c5c312c5007e02192c51335007601e801d003e01e4287942e8b87002401f8041242501a62e180688dcf3c34864827320c91afe31d84168cdf26cc2e1c3470b861bd498a45c3868e5afa287c559072d07760f084d880eb088c287407380ea01cc0ee435582ea3f2203ac35500ea4c1c4d945978c9e146637a876e86ab01d41a389b283bb01d44d940778a3205b2039c03d00e601dc1a382b92bed01d603a81dd0dce1bc4377895d139907761aa89490b86077203ac3550cde01d40ee86bf0b2e25344ab965710e5165e03a85972892077235fc0750b2e077433292b912a1165e37486f113a101d62cb807500e601dc03c86bf06761c7437887088e3b077433295ab1291165e0ee803d0b2e24d449b892f10e6239c879871c8b2f07742cb8969128a1d6e37885c28b2f0774321834f0b2e0cf448b81dd0cca1bc495c89088e531bc4a244597869e165a38ec543125519be1a889488ba319dc39445978446165a0eec66f1292269c01e81dd12610d5601e893083bb46f447c879310e607744bd875b06a907760ee8225135915ee8e488052d3d0d563288068807b15ec38e92151c1208a433783551292269c4b189b30a86201401e457b868e15ea01ec5d1007a010429f8873067650b44bd45d18de61bc44cd85d11365257602080430cae169a491c6470de20dbcaf349058cca1a4a46cc64f2c7922de38c85ef0e7921863779250909701d403b83148e3b1c744d641dd83ba258a38ec66f03ba1c72406c171204d0f461e892848ff3011c92c41dd857e07723fac48d25651fb6321876286ab0d543f689ba8fe7241428447ed8e2e56023f4c6430fd11f4e79a96311f711e3632f825c8ecb39c479681711e3d0d564d683550cde1c764b18303129119be03a807300ee01e438444b38e3a12ca1aac66f265a08cc33783550d0e01d4039807700f247c43b2466f92ba4d6c50840a78116033405396408ba31becb1d457b84521974a5844ed900a4c22273d56b084221821dbc35f00ce21349be838c86ff039c1bf41ad901a06b21c8c3b72d710dfe1dc843308f90c86ada87f529e10a168b8930103d9079e069955c83270024a8640618266518a02ad2230351005e4c28a52802735d400b80550aea005c009806100aa059e37086cb1ba60b92009c167002e004c1258de901a2063469a4167a9ae004c890805480c3005c02a857501964ec202ac01300aa00041b586330c46104ca8a8e3d01a634d202ec5790369015600b8013019618cc36f805526e6535c2998ab50a61015600b856f002e032c0da801300aa01b4370803d0dbe535c057852d233e05940884055802e004c37086cb00aa0184171824b00b901860098017048e01760c6805c80ab005c02a93cc80bb52a469480d31bcd015600b8013019600041b586330c46009c05984130ade4ec200bc01302ba064c6bc80fd002e369c06980df1a46366c1238060802f05740c98d7901fa004c0b3815d1af2004c02e8d2301a2023c6cd82470d1a365c56287fd000205746d2835f1b5e015402f803b1b322d1c0dc80170f1a21343fc94f9016e07920c9c15d03ce369c0c9801283cf004c0ae80d301be348c6cd8dcf048e2ec20c9d5951b55059e01394951b5501860ae8d9719da366499e87ed11b2067c6d0405d807a16342c5913680270a1400980d7019a34a40ae818d1b35) (ReplayFast.packedGroup 6 0xe16333844f0709160631f858115051786313862f07fe025ca9845b9aa4e0fac3d7459b81fa05822ccc5870dee1b922b1d2950465142635886bb0a111556119877d0efe46bc98d452783f64ecc3da80b9001a003c293454f82a254a2283c2f3025113961a79334846723fc119877c88671c642f586f70e7d08ce47f8821263208cc98943f3877210ccac3423391fe1dfc28384e5046623fc338877d116a1c341f94507846623fc8dd88b51695139611988ff195e141a119c8ff116a08cc46c8caf161908ce272854f0ac61dac2aa82330e3219dc2cc4233846623fc8dd8bd68b331bd42f78fb3283e58948e8873d078a055c034455591fe08cc2aa45638a9e139447f88210b2e158a2aac821116a2ca22a7c8ff195e22d458644e591fe32bc272850791e21df43bf88b50d62182c3ae8b5089cb23fc41088f109ca141c2a791c10efa1dfc358860b0eba0fcc5a6454f91fe4c72283c8ff1169139647f88b511fe1dfc47f88f10c16139498b877c89cb23fc8dd8b4a8467157c28282330a590fce59b91e3164508ce24388ff0efa1ac43bf86150a0e2224437961f0e1a22d48e085990a9e13944108caf0b2e08cc6578554846708cc1f9815b143d166647f88210ac722d4585454f8a9e107c478833b261213940ac88ff195e46ec41586bd0efa1dfc45a870d0ac6166c2cc8b648b37157c282852b104632b42cd83450e8d166e29586610b1246e22b1c8210b722bd22a7c33b11fe2084415854f0b721af4985454f867623fc65791bb10561af48e0877d116a1c342dc8b650ac62dea272c4e50a9e166c2dcc55f0a0a0d0c296459b91fe32bc8dd8b65104247043be88b50e1a2bd42cccaf70ac717bc57544e58a9e23fc657856309ca21ac2438caf104247043be877f116a1ac4386860b2c3e17841198af907e72bd42cb8af6846719cc30b855f0a0a1d64296859904662c2c2cb864f16422cd44ac915127ee2c4c1f98b448b332a2c2cb8a8c8ac723fc8dd855f0a0a158c3bf8665182a165c296456391fe15568dd88b51691153e47f882b261a23fc3bf452582b625a224ac3c709050fbe2dc912e870b158c44c869086f70f641b4432785ea018216dc035007200ec01b8f3b1cda103479c41d58c864cecb4241838306267c4d581d513620b6c4c7837b134a0c9c2cb437b85b6263c0ea89b1132e0dec193c33b121a26041938cf686f71bd4892876f1332196c1bd897883ab07544c3854d131e0e141f789a4870b263c0ea8987070a26e438592a113010e1648185a11332330c1c2889e87df29744c04385a38615544be877713010b6e0ea854d130d07564cb81d5133200e416d897906f6269467789b10b2e0e1452d8980870b26644bc837b134a193c01d8035113e229c42b88530c020fbc4be84470cf61aac1c2824b1d750dee2cc93f90a9d0b6e16d8cef0e5a26c216dc03900760b6c50589b085b700e401d80370a4a263c4c0848d09ae1bcc16d887110d61fbc8e1859b0c1e141a0eac903132e07544d8837b137244942d0833b134a12544bc9407131e260448683272842258224ac54f109e470c42b91db0c0212544c7437b86f626022a7c03500761f6a1bdc4d71a0200ec01b82da83ab265c01b81d5131e153c4dc91d511f621bc1bd454f8e22153c4be838b13021bc4242911d10da587a24ac54f12f90dee4c086f1159907564cb80371a1a26043788acd10d621bc8e188ed24d6232a0c1c6b51356125401a8037121a33bc4cc8d0d03aa25e43ee88550fbe060c0ac815b2bd625820eaccef133234340ea89810de24a6467541d58dee240c01a80370c86269402185f306f60754ae48cf3048e091404389b31ce11f7632587dc9a1b243419e84b512c1330e01c803b0c8e330a685c66b2339339e38b874094bb1bc467592972d3d21d62f9843a894f0efc23e44958d6a1254486833d131e16bc4b0449593561ad44c0898f0de212544bc8ce70a6e25f224ac981121a1bc44cf8035007600dc2908535130e129c43a886f0fbe23b40c188af0ebe05644cc86430a6e4c9437b89a512fa1b5424a8a5d008617cc1c594cb1ec1339e3258ce723361d7a680d40310d51ad6ad389b0864f00d401b815b064e1ad40c14cf786862582679c477056e1ab22ccc6410b3106c60d881b3010d21e647091a3249112e614f919885f321e424295ff05f212e2677c0390076282a3eec03500764c8a2ccc039007617342cc47db88aa0fba35ac7dd090e21bcb0f43278d6e1ad401a803702b6060c19387da99d7121cb0f4ce7806a00ecaf94cc38dde166a660c13505e62844a71914c997f03f40af4b9d83e607d4042803107312166388838b0cda0f4c24688590845007600e8b9c997b007469c4a93803a2a4a4a1c01d12852b8600e8ae090cb00744324613803a184a37ec01d0df9168600e85a0995b00748fa4cab803a4bca649c01d223531a600e961c92b700744ad43df803a0f7a632c01d2b15318e00e9202986300748914bf5803a3b9a5e1c01d24892ec600e91d69757007490d48d3803a234a11bc01d046d2e8600e91a4968f00748cf4b2b803a453a58dc01d22a52a6e00e913c806700740194087803a021a154c13525e20aa2533ca9b06a20d3c57b42c5803a1b7416382c5045a4bca52fc1f3259a084c3a24509a49a1422308c6110c2e299c3ae4a5d8926123c1cf41ef8d0e)))) (q (q (ReplayFast.packedGroup 6 0x1d5408785532b19232e34588cb11d2113c51f4a81a89e2a02129c3bb073908fe11f82529c5305d474c4e1d8cbe1062705cc6505cd302e3328c0a9c13113c57e4e0584aa559a700c6272c4537fe3218641182137f65b285cd16c537b609c91ce9bcf0ebc1d490ca9bb709bc55445e38272178a6ecc037007600d473a4d819b0237626e3d0d9074643426a8c04b1aa136466c88f0f026a3caa60bc04b008e3e92607cc171b8e303a6c0c0db1b0137666c080df01ae3a626ebc037007200d47364ba9889e11545d44dcf9b9642247cd82f520a9372e6e58f8f05e23e126e5c2f305f641226e4c2f305f6412a030c2f300c137062ad94789b7f023c6a44b4782222d1a60bc5d7182d36660238d98926b03740d587e50fce1e7c09689349b43011c6d04d7381b635ca6dec68724e1358e6b18d729afb04e46be4db9826659d40d44da58402081c7f54d6381be358a2c9c08b22c250f43f143778072164c1d783769b43012c0248f829b3301240228ed09b2f011476a411b806e046a666cccd1809364609d813902623dda4bdcfc91d4e25ec83b4d8b80a2021a68bc0fd1a2d362617a830a9b0f361c87383a921b5361e1d983a521c136066c080d501ba3a926c0ce9301b23fe26b7cd6f1dbe03347494d7f9afe360406c80d31cb9360674c80cd1dc135fe06a80dd019e39924c0cb89130135f609f81331e2135ee02680e1010d35ce9ab93531dd933362e98ccc842b085410d82e69adf03540678e609adb189431b84189a9b04e46a64d6b88962f026b2c20725e20a8a69fcf4b1a7e3c4a6b1c0d11dc135862298457175d357609c81a89aa301147694d4f81a2035c72e4d4381b6350a6a6c13d02623df26a4c0bb245a36e26a2c13302823c526a1c0d11dc9001602580049a7f3c8c6608f5881130224a1e4d3984d609bc7654d3381da120a660c0fd198134c62c08ab29a571944af64d298dee442a693c13902de459404c4d25808e00dc3c88d238f9213ec25588d49a43235499b938893b712bc4ed4d1f82aa54a268ec15501c606d268bc2f32a3d34463ab87530a592a1e1a6834f150d343e3118633082d1eee21095590f761862686c0d90f221e7c91687ab2a3a112405442d380120b4c3724d019a02419c10090349a03080c103903099ef41340fd9068817306a491780b886eb4e941ba4cf382025632677c203061d206610781ec902f080c17994ed102e20643e49131296e048a675c13105e6007c183d4e3060d158e243856291af1d940bf88d6995b05dc0bc8e6a8ecb39143b2452784da149a5f2c17102de39f22dcd11f243100566a4849d001a00542dc43c38a8e0f0a59bd0e51d8e0fac86a43c38e2e1bd41e1876d0c422d121e1ccad02a61c5c37a83c3168a188431786790cfe1dbc59b81b517ca01fc9678b4b0e792d160c78788878732b438b86f5168a1cf41e18153036a03a4077818f129e47c43c492730c4218c4661c59f04b932be779842120f12d161e08b44995b1c5c37a874124ee2d125c4cecf08423d8a053d07d1d823c1c85f87b1014d2d46101820720652d3646588e9144d2d2e52e8b498a9a14aa4c0cf4f1d9e3ca478c8f3f026a26021aac3551d4d2d162ac8a5c966f0b542d3488589ba22149ec4b358c9e1dba589c2bf1626288a591c8c72d492c4e58986d72b022c8a598ca29146e28c45168a2b0fd228ea591ca1b06962852590c30314552c4e50d834d147917e636b86cf0e7e17dc2fc8086896f05b425b803295f3123493693d887db191445c885107da49543484af796d623045874af582a603c44a646598452161c32c863c8a17446487982bd069a142a579c0092cc12a4e97091bc86cb013454942cb87821ccc39c82cb06ca1b92575c0fd076245cc54c84ea95bb18cc3158444952f1084aac87bb071d026e04d809f05312a3601b948a951710349b94a8981da0efca95436381e61a8c1e3847c85d706f417580510786167cb018ba106c52a1625780f909d129760aa84fa8eeb00243ba4a5b89ae4404b424a478a2a06824acc68912b129067908fb502f63a22510d0131eb605bc7ec4a0b838207c24dcc34b144126c60ad87f2934b188c3b6499f8e1e1c2c3868b3093330684063855c932f15847ef498f82ea05c47974987826a0bcc9dc498185ea4ee24becf4f1e6e3ca473e8f3f1e3205c41934979869e2a124b4c2232b5925860288213010d256606392709207429cb2390ac904323f44104823a2022082264c4c91d2e401c0c08f2e899313240be882291d311542248a4c919729cc520844b148d232638c8602916b3f247ef868f1fcd229e4538b9b16860d2c56e48a7914e2a5c1a88af2914f0d3c1a68a88814f09bc053489f82b65a1a00dc15b0ac5006600c801b02d92266042808109f521c62c983af269113262648f5090db1bc4b3b432584460d3c192477186861dc242bc6892229184e1f2861290ab159c474876290a74fd4445484f8dea49022a1d5790a85208e797817f1ce5201e0f6821104261cfa3f8c85307d91f7e38b894f23e22e2439f47dd81064b1a3edc219043e0b9a3d7c42f0ab90d961b28380801f034440588070fe248b4464800f01711dfe11496b48e8f03540b880608d7b03b412086b5812e557a358c03501ae43ba32dc137074e12bc6e644eb826e13ac91084a28c030364a9d42c7866e4f4437082c71955) (ReplayFast.packedGroup 6 0x5ec68a48e3805206fc4714c3fa0563b1c0b88fe4987b30fc61e4f0d820205b2774d45f27993a6e7958ffe9d0b09441734e7981a6037c779459f8b3e40ea73bc579273d371e6e3902a9cdf035c06c907c922f245c8064497892e3c725f2d12b17ca412479447f3890e1fca6b7ce8102f63c626a7cd4f1add38a688f8b4e9bcf05fc0be8e7c9b8f3e947d74cc3827204cc78c48d7827204fc7a74827889628a23efce8502e205bc73746b99fca3db40ba8ec683a307447918ee91f6d07460e88ee902e239da0e8ce291e61025e0e89511012d167e7d5905f05ea424a294cc6505d107460e88fdc892f3f9c0bd8fc483a3151c0e842b982ae13ea0e8c68b03a2447c46b41d1857214a439a873b0e2e025c3aa868b0ab6065c2a9958123e21e24129862b021e3b2c44c917f0fbe18ac3178095092e564c2cf81d100660da437192bf02d9125e39a938d04a24f8c24b92c28c07113c22b86b885731c5c2948097032e1e24318862123e256041e4868b104e107444c911f0c060ae46614dbd82f63a9a293cfff1dca36f47c085271fe9209e41385530a55209e38b8097032e061c2ad87892756379a294c097032e1c5cac085530a52025438b87890c561d5441386f5263e5822413c68b113245fc2e345298a52025c0cb87170f1256042a9868b083a0f0427d8157264e47442e34529812e14a438b81970f121884ac085530d1622648bf8e788a531c5c04b81970f1218bc310855b0aa6371c3458899223e39e441385291bcd39e6295963d0b8d379e8158ec721ca3a6c7b64dc7830e025a49ac9352402379c6e34dbda00a3e0417a8ff49a3f47c46de4bd58d1e434a04bc5470d16447c46b8096969b569c296492f97aa410242cc68f1e19213e0b7817d1fa91afe32f82430c7917a6098813b1f2916ae2d59082812f2d3444c868b09f21c5cac0911f0572154c04b95330b8e0d1c42745c78a5a3e0a1b3cf1d116a24bc0b78e78812f13e438b88990d16560488f82b9169a0d9c2dc8dc10aa6156c2e3878711323ce427c87550cbe025c427963d04864f4a04bc4f90e2e226479c87551d961a2c29680971ff22cc22e3c4f90e2e1e240d0814b09f60f0493b852d2bc50d9e5a6855b0aa6432c44c868b09f21c5cac0911f05723ce468f8ecb0eaa13542968193219e06740cf83672a6617a445a8fe71e3a05c442c4367909e1dac38b958109aa171c35f84171e220f64632836705cd171e38b92772b024a4c86885c7285e00c41c050d18e2e560426a81f321a1433e27c871711321a2cac0911f05723ce43aa81931a3e360426a91f10f1210741e084fb0296055c0f990ce86cf4e141b390d19b02433e4be8858a1971a2c27c87172b02447c44c82b91c3b105434e865f1c3a09741ec93791f05347e27c87171a3e10745a250b98d961b8436f8bc2a12b16c431e84070fa5353e06d8d4e92fb25f483291269e4f05d40bb8eb29d1f3c9c0c08e8ea0cb25f40b7904982f63a42822cfb11f1a1a3c7d545aba08e16ac83c4d738cbe08ac12e4d639ae6358a1c2ca3b146228a4321838490b33b8442c503ba0fa417c8498fab1e0e034409a8526a0630bec17a908ea0333e847c482f11f293ff601d8039207535ae6b58bae9e9714a47c14b4d8a8e154c27c87172b02156c345911f1e9622647fe875505723ce40c98b4c9ffb15cc2dc4ff9a05639d685981731fc939c673a8e71201501ce07580729fd74dd40d04fe79d4e3b243478ec09f8b3f147a34fdd8a8e13e27e2cf6f0d1e3d9a7d2c1330b273b1c2c98f0a9f1f002416b873e9f0b081c8e74f83a1ca420434790ea9ef739540c94f61954a420a7a5c3c50905209e15c8687104d3d0e37282c90e7d3ce634585890b0e2de45db4b4d8a561a2c23c90e51dbe2d32796c0e500e539e67a3868f1edd1f4e73c87d29ac3409c7b3816f1fbd26266b089889dbf3db4815816f1fc924be45a8f1d02de3d9a495c92f12563b7c8394f2b9e8e05bc7e44f1f9eca3afc0ba8fdc9e3b44ec7ff4f15826a3a9235fc6290d7d3a367468643161d3c4e14c83930d7d3c461ee80a29ddb198c3338a4a9ceb39d475881711fa539d60b98e749d2744bc7494ee982de05ec7454ee78c4618cc209441b8c4618cc20d4859946a28bc514885914593b86518844f1451183631a860c9dbf09cc8224ed58a2a14ba0ddc1bb17b92d1e37086df168d3b4e0bb8fb89da331941724ecb80e201b427d4e0585ca0b843708e049d4b0bd42934e9b82f6232a74cc24505cd35460238d509bcf24d46f392009c8b0b041734e0b8096011c7bd45e9a51a39142f440978486095c31e809704a20f640c98e0a9d27282c17341ef837a07ba746caff15fa2c0c4e88b0e9d0709349044e79a2da3c940b88e78995b154c29648d78ab62d3a3b2c8d70eca32b47418f1a9d0b3a140bd8f1c9d131884318862b15e609722d8c5b119f63ff467a816f19f139d60bf8e8c9ce33a6c0bc8fb89cdb34146d5492f925e24aa735d43f15b939967a181771f89398616f825c9cbb082c728c13f22d50986311863504c1392e74c81791f6d3916afd8397006207b261ac23d049e18f2615cc2b18b230ac2258c349c5f188c31a825e9c5755dc0594d919ea605bc7e84d7d8c4259c261dcd7d18763cd26bed5ef02fe05f473c4c3b9c963a6a2ebc5d70ba630ea540c68b150128fe6be8d9091d3)) (q (ReplayFast.packedGroup 6 0x1ca8585c70ea6064c90c84ab208a3f1446a87c90fc23f9c5938f1c800f001c2be81cd0e361eb42608007017a4e7c7f340bd800e12f46c390451a3a1c6c7c78fc5095639bc05e907d195e41e477982a191aa0e343e740bd9cde001c25e8d870e363e3c7e290450262011c68e83e9006e12ac24b885921ce43844fc879f054202f4b2748599cde1c6c7c78fc5026200dc255868f0412436c00287cf11a9125e42c8f068157153429640078982001a054d21d0fc62c9a006cf6302f63af2003c1cd0e363e3c278868b0956001c78e8f81241e2f542008931008e3a7479b902d1ffe407409888d50412035c45e4007892e07343458bd509e2483c38d8f8f0956001c0068f471d4e05ec7ee400d89e21c6c7c784f30956036c09983e90d16483c0068ec91ede05ec70e400d81b604cc023868b241e10046ec83e9041202a46618e7d1ebe0ebc3cd8791243a1f24092800d0155330e099804711aa05ec3e795631d752f5638d87ad8a5614cc3ab8ee88153036c099868b241e0fa420080a91c3a39f2054c20901b604cc46a8d250f920ebc3f091611d75001e7c78cc31d023e3406a8f8f0d163ec46b78209000e1f9c8b04007806a1edc0028fa9000e11e41f9841f2a3a3b5a003c7ad006a0fa420080a91f46001cab144978e363e3c7e28037208a04cc02384ab11aa1f3c3e48497098741f484180dd07661e44261820b20660b548344497a08a12ac0e6871b1f1e3f1446a87c90fc21f3c01b813301b6125c82280470e362f5472d90e71d1a14ac2998ee9891e1bd47a14e8d881a435caae82070402426c16a904297ab0824347800521de436c1d78bd5081a54b224bc1331fce125c8b04e1d835235163f087e30f924874a8381249a6704cc0d44d1182661ea607e8055024906be0d788d508aa1ea2677c8d5242254ea634c0fd28b9318621b8f94987330148888bd295973db446a8fae858b1b8416240d9874a03624e6c5791a2104ee09d8cee835f03540d74077814201da4d2c7230305141e0998506928b080c4a2498982624f52497c0e91dd11836315860c91af04e46a245e18c6e178239cc6d5139907be10681ee80d30f140344305860a0c22005c039001519b601b96008b5b05449cd44e78cda16b20e4c0d50391036606c84e6838f080c0e3471d801231a2225cc61089630e2226c1711a2510560438c650fb5073620a81cd02ae1134ab48f82889b10540e6873b1f0510e6196835a882b07340ab83c50a06395c72a87390e761ccc25d8f42839b07340a884152ad2140c1e28f82882b3a340e6c3470a9a1c7420a8989082a1c740e684ab1dbe40ac7b68fe51f06387446b80fb2ad206a40a587e12d263eba20ac44d082a1a2c1e28d3307f210e49da444d8e3a0d1c20a854d0d1626944c4868b039a10544d2844c8e3b10549cf85590e3911366b18edf089a40aa38ec415039a1c7456584f109e635ec76f902b1f063db484c8e1d11ae086449781a8889b3ce43f0922d00ae43947b690992102235c7a58037040e11348e74acb89aa073476f8557159510e621c8e571caa1afa38ec68b09e21c7420a4f4b9fca4d547854e1d81b6037483d4acb9596208e1a48822934b0f1438ec5572769105620a8e1d0e3a05442a689a51e9655a4746c71b1cae3dea4d2c9a50e3a12fc5a949a58d9626925a9c7530325105670e871d02a210541e094410a061c6c5a94e1d8d16371c38e83c502a2140c38d8b532b62106a6e3c55708f1232e5d48f1e8e3b155c38e81cd11961c7470e48cba1ca1ae4465471d839a155c38e47a9a422220a38ec68b1b8e3e5423c83e91a9e3f948158f6d21323b1ca9d87a90e39371e1e28b4f81e21202195c32b06b52b2e26081a0839b06540e6459384de02fa1c2cf67212642fc6758faa839b1534a88868b070a164c12881cd2502581c2c78f82839b542c84c90812082081c90c8f6d0d1612ac81581cd0b8e163e2ab8b56839b55a4b03814b0b1e3ebc0e680f926d251722c9c557070a164c3458b572502581c7c14499980a126456545938aae0e143458b570b2626260aa95690b8d164e0c895112c96353c51f8593205502fe06880bf0f720a8a1c2c55703220e1427987232a2212ac5a78185036a4e7c06589891f5e3db47858ec707d23cd25a7c3850e3612ec0cb8b4f271a371c3a991d12c7a188c9f14dc7a18e3ebc84c82f31d192d3ea88964b1ac6371a1c2c68b08f23e945a780f109e24ed4a8883848e5b09941ad43858e5a592c2e584d507093fa683a8f8d05e641a27eecf8d0917122c7a34b9d8b762e727d2c71b00121cfa7cac0e7169d3e1e1dd83989e9b1d6497a4f399aba06a409f8f4c86631d6419889432049000e001945c9e6b23543e5921d2c9d3c967ff8ee501a2149a5ead0d717aa41da411cee11045166e047859a9de30bcc1788f869d2b09b474f4da5a6e6592a61ec753021e02541a2816c904728c44118a3c89ff0f2439784fe96a70b7c0c986250c7209724c4c057218e3db4872909921023ebc1798037040e2622572c0cf01b63bc2533cda51fd2080c7fb490594ce24145d2834b16a524165338ae48baf175c61e48c3a322230c48245ed872217b474a42958c4218a414a4ed39e723b4c79a81731e493b4e79c817d1da53ce67aa900b02de3f4a788c13f02663e4a007c00f054535ae70881731b1d2ea65d48d6a9a2b) (q (ReplayFast.packedGroup 6 0xe161c281cc891f0ad415b808688a70d3458540e58ab203921c2c4d50709112e3a6870b24f247521fbc3f70d5510ce20e86aa82770c4404340e5868e153429680e50e36117c0c98f6d00121c6c39184ab097613048128af315960b2482087d12132207c09d438596da26f438d833b184e21d460988af11ce44641c28757091e184c58895bb1c5a2aca1c2c8e7238623b44378bdf184e1bc451e852d17fa121c49192ff09422ee45e6836b1a550cc68d591050ec107362a68007039a3082072c54d066203941a18007039b2f645b38bf7146e300c585834d070903962a6800717b20cec003833101ca073460f40e5983e155c0724331800e30820e6d30911ce470c87981cd23160aac59c91bd159d0aae3788487262643ea0e6cbf70de2121c87d87770e1e2c7a072cbd905560cc40728487039a2f1a198c2ab0de20cc45c88c55261219c43088e4e85570aac66343318556300c92e88f90aa90aae2438c6b039b503498440e597220d3459c4007839a0394000836b000e0914155824b1a1d0aae2c385890d16390c19882ab23990cc6721800106d61b4c2c385890d961a2c27884f3066246fc73589e518550c866818cf919ea33f41908cfe87f72c544fd40e5868e03921e1c6832c850d56a618c0885170a2c20c4331809a3cb2072c55701c90aae66684550bad0a1e1ee80c881cb073400380e5049614cca138286835f06bc225844f185d03960e680070556039490c824b0a9a14b4143d0e51d8e0a1c77042ab800e073405583e90d160cc412582ab055a48647638f0b1afe2522198c007039a02ac1f4868b264e4e5c9d0824b0a0635b438d819321ca3b1c785964b26de108425e90de85170f64b064287ac960544418427b84f60a1c31e41cd8d16001c1e2855709a106b62c385890d162a048e64007800e535c0d641af88aa112a006d10304d609bc7754007801a061c00340a7a0d23e347a38ceb20e9001e003800d039a0f245a581af000e00340e681552ad202ac0da80e3019601f49cf857d07861d4c38d87350b1e1cec25583e906aa155c0c484bd204a354499980a714160a4c4c080370bd20cc4167832f0516229c22b879f0f221eac3e48600866328a41fd844f114d06be003800d039a0f245a581cd001a001c0aa9569035a06d407180cb273e15f43a9873b086616a438d87350b1e12ac1f484c106aa12f481281af294e0d7422987b1065e0cc476e8f291eea3cd4748433186623c647a78ecf1712261a229cb1307f73d747808fa11e6a3ae21aac18f00190cc60ba8ebd1cce0e9454b432f9eba3ae40ba8fda859f0d547a341d19fae3ad40ba8f58835f107478985f0835b02ac0e6400d801a06b400381cd0d1606bca85960726e62a2c12886570b4e1da4a9f41af839a0034a6981ad0d16001c1e495690102181c38f806d2c0e073400686572a7e1d4c3b4854d09760cc47449642817b189431b8416801b001c0e681ad0d160034b038b490a9a1034208852d0ea61da42d382cf204902a610f953c801b130400383c9035a52acab4800d02ae04bc34584ab1f763ffc79b90051d3a3e0490688d5040e011c05e87cf07d21ac43ee84530b8d00360e6854d0a5612ac00383c9039a06b4a5584c10ab21a2c2ab8b57035e36042a684bd2ad202043038157025e581c1f48657017a02a43ef81d1001a011c296820720ca0e943a987690b6a40940e0876b07f64e0c31e8dd7065e04b402c87cf089e141c2a4476b825e01b46ec8417025a2e843e780f7024906be7c68fc91d4e3d1c0d7907c835b13040d645f98b022504698454997762d645df8bc1179a0e160ad856285470e948e7428b840e33da0d6c0070e6a1c6c0e681ad051612ec2a68f4d012a14b49c687530a2d0a2e0e68b490516001c0e681ad0e6a1c6c20384bb0a9a54fc7a687532c861c6c744428b839a2d240e681ad000e1cd439d84f30e3612ec2a6953f032a3d3448487530ed603d408790252c8605b420e80210bf254e2109cdbd1e8d06b60e68b490d16001c1e481cd0a92483c1c2871b0e6a163c39d84f3095615342968753097a155c81282cf05b6103451f8d61035a3ffc7c08e0b202e299c06f925710b106b651f8f2b01b606b40d085ad04260a2c0e0917127a506b606d8d7b28f207dc10982651b420a8c0d6880b08ae1e7a2a4c385039a1c6c2c7868b0f5a371c29581d10a922ea23d6c1cd0e36001c39a858f070a1cec345854d0a5a1d4c3d683f70aae318481293a31a9e06844be828b038245c484a47ad8e6a1cec279871b079236044be89612c3240940e08806870b07345a481cd0e36001c2c7873b09e61eb420485590aae0e12411d01d0f76408a1c2c73b079213541c2882303410e166bd819f03ee3b841c247ad87d202f651f84ab0f5a3ffc74e80d701791eb63d68f8d1d4e3f2406a8d108f5b036c05487ad035102a606d8f191eea3a04054953a90b3235409280fd1e351eb63f087c911aa04946a280fd1cd1180646a8f750c023a022e3cd811f56409c6888fde85170a2cb5a45ad930205bc7ba8fcd1dba3a947e0458f8b5a2d4c8ff40bd9e6e3a747dd8cef1f01001e00380bd0d16163a261c54d0a5d02f626081cd095612fc05e854d208a011c2e387ad0ed230f47e2813111aa1f3c3e4939f1f8a3c741b387e1006e324426147ad83260d1c8ff449782ea22d205ec54d097e) (ReplayFast.packedGroup 6 0x250ea518151023e219401389f528b512ee742824b097604ea46cc67d055e57323b3cf57201a05bc7ea46ed8e1a1c2c651462f86b618ba2d6d3290b5a300c3328bf117c6227c5b045ada65216b42a89407165e1bb447c8793180e5a7c3788bd28ddb25243b3870d228e31cc6538b870dda2b223b3c94923aa1c3465145ad8b72070488f95a70ecd149e2d685268ee348d47ff47678a6630fc76f80b302a252ba1e8c6d702150c961928bf117c60f445d7462f914e263a192c66515b107060e08a3085130cf43218766838307042ae9511223e3b2c0ca81970b720c9414489430eb218bc37a87708c5f592c5c490c71e16218c12593db1bb64202144c325038215740cb85b92a22447c1448e571caa2e2486393db114d0c960e0953f284254fc37a8b57262907067658191032a065c0ac85b90eae14542a8816b0a3a2fd40e088d92b7630245b08325067a301a192cbe315521c3419241c1851238a444c911f1d9654445c4964b10c655dc1258251078204ec6b182e7038218ba520cc07067a2d82192c32509c9263e520898f1d2e05bc7394ba784f60d6a5c8c2c1039e0b9a192d0ff06492e262998da496af0cec5f18c0917e22d841aa888c90c7218c8594b538a5e42025a5c2bd25d9035e75c907501ae2a5a565c0d11e2918be1498aca8c4f189c31786a4967300241728b318dae1cfa597ccdd14e6329466d8c5d172e3204924880522892c7e36686d50e7d2c4e7e78f5102ea3ab2567c09718052b2e4538a97a0ea3e84780908f1e2a416a548c393238d2a2e5d48c028a3f296428f4a819d6e05e47ec41c183820a1224bcfc5092e3f9a533ce6b0ab9296e8638faf213242046608fe494b31d5c313862f07b65792270cc4109c2313a3a3cfad20523f8c861909705e61d1a528c8d71a9a3cca524c1fd040e411a508cba91769282e000836b1a1d02466078c0d012230724fdce2f05a609624eccc4509ba31024cfc9d9089e267a4fcc08300f612024eccbd909ae2fa24cbc9971f75267e5dd84d71779262e046808f1ccd1196232867b2a3250da4c3c1fb2285125607986a309291cde39b87310dc91aa631486310d5102763ab85130aa2027431e47479f5a1d1c762498185e628424bec0951e192526b4c8778865332ec6538b991682056c194494189ae298a495c92b14b1248e09b892292631384495c4dd14a1248e0a18f76900f201c7fd8ee320023df478a8ff0917b04fc0998f90913712bc1504871a05605fc7634863a05605f47b646078c0e307242cc0ed26e5182603f86089017267c3bc4807900e036c0678eee900f3fec0688ee28f5b033c6a44297826a3df20f5c1eb052d1dce86090bd0ac2404a008ce5500211846386870f165d00463b9801087cf1994b434237846e2f3c2708bea85df0bbc63b84dd09ae326a11bc4dd09ae2f6a008c011046e18443d683e70022201c2a890b321d22cc419e8b5d09ae2d6a403c3e70022309c5f68c1f0aa22f2c2278a5b17b90f9e008823707cd1f7e32394128f5f08c413343e787ce184630890b28f5b08dc008466f9e2219bc7bf413b862604ea3d5c313062211ba3b5d0af2016158485547698d9a1b5439e474990ca1cf2237c47308de021a325c0832d790f9e00883e7046f05ac11b43e787ce42ca312d5990bde44ba1f3c0110c4a0f841f383db0c5e18ec1e689830ca61d5c28e89cf29aa1af42fa8e710cb628ec5168a291446289c924864b1ca6262a358c20510e1189600887572b76260c22389cf0cb61ac48158fe502e61892358c011032a065c35890e9218e0d3c5ae84dd16d11ac63ab95bb1306111c35886a10d4608f43a2949118761892358c6531f66297c495465b95224fa45584625945628ec51686f1221a1c34953422b845600ca22dc20921dd0b163ab917a80231894162902b0022116c5f18bf11812301c6018baf23265a1222dc22d21d205043ac83e90cbe157421e841f23723c2c21a843f019e439486f83b10e92116c73a8863032248c432d8fae802340ac87490b30ac243942ae8435002239d40bf8ec701da46e49b94011945e28f40088a3a858f033c6df42c58c4a15743ac822d0ca60b141638197257d195e8d594168c4b18945b5862521662fec5f689cf0f1618de90b8329161d1896312863716ba2d7c5b6882f16b518de859833d147a0cf4517833d00210e3e3878b00802340ac874855d0282158420f90e50f5e10dc86f8f0b074e033c6a481a90022023c3f087e71136210c1c68d0b071d18965f18bf11812301c4178bd28c232d84b538c06870b0e145cc460793b2325a1f1c65307c51806313862f0d5517c6573921f174d12962528c1c883b2cf497d8b92817b02f420e964281eb11cc07a45e997364bec5a142258f8a2d7c581822517f1175e9c986aa8b8f3d6c7ec81751d6d0e161c28ce08b6b02c423981cc8b4f33745cb8225167d09b613685a704d609bc72f45a79d2a398a136c58f02ea09b4135826f1db109b676d826d1f7d163e69c8f3d04da3b322aac62b0c46292435244a5894a2f622a4c6792b9913c61d283ab219913460a8964c89770f241e286ac891f00041d783a31c6910ce2e7936a870b08945a041cd8ca210ca072c0e529ae15342968e5501cb543c2ac95a7039a039427984f106760e14157848e89430ac41598086891f09142478043136e25944998e871339)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23341a4834d1116216c57e867107a6109217cc5f313e909c629d8bbf17c208941388c9911f21e4c19e88af10ea2fca138c34d160502de05b8b6b016e070429d827115ce32cc6378ccb04ea056c44791e911822d52138c27117da1c345e58275235e23fc2728ab084e33284568870d0a7e139205bc1c10a7602dc13882f917262e3c5be8ba5139e0c8a17ccb5f05f22e3438192a116fd0be649c887b0e562dea138c27105f22fbc19e848d179a4f6444491af10de23c44578c250dd2304c96292e517bd0be6138853b083909c619e827106620be46278ab90dd2088c1a7852485f30cf4386887b22262af2138c53b177e0cf42448bf8816f070403c853b0d161c8c17c8353153e2e4c5c78b7d0cea0f4c9ec888b235e216c8f288f1139e22bc5cf87eb252617445b285850716238426c92f7084607fc13880b7134e12ea1a9c2f916ba0be449c853b09310be629d82f917de0cf41c7835304ea46bc47888af10ea304a1a9c33d06a62cf21c7cc57157e056c1c788c116490e3e0ad833d105647a48d788f310da312217cc33d0a760be45de86710b4e0e3c19e9113154d169e563896916590be62d38a8705f1169e19e85811119143615e834d225112263ce88052655114e6368aab18910e1637b873c80f307042a3807885f32c0cb3c8bd080f301e45f7807917da01e40e0853b05f22e2c5b9899117090be629d833d177a0cc45f0407985f201e46134323a7b246bc478932a80f3070417c8c2116da14ec19e86430bba0cf462b848d02b61fb403c88e72386143430e88a916490be617c8c1f03820c8c17c8b6b181614ec38685a685f30c8c2298b65091219ac386919d11fa23ec47c91e523520e141c593d909b22bc417c8b80891314ec0e044538646070419e853b09122fdc229888c89130cf43868c0b0c86227c24494130de21bbc63d8c792bfa21e2244c89f177d0c8e0e084890a762fbc5f68323193e2e2c626833d06610c8e3218323170a46b45b94323867a0c8c1988c71165a0d343944323867a2c64625834d0e1e056c1914489838212242f48c26883b107466445e9939e30845e686430a7617763fa8bfc891307042448b6b0a761e2c31b8bfa8b4f1de429fc8f923522f2c13a8bfa89130704244853b16ce199424cd19d11f246a45ac93d916bd12260e084890a76126460e887b17ed126619e86430cca227cab88bf88647190c3329191253623e435b83228913070419e870d0912126429d8bf70c86199494d86f10dde12d463c4489867a0d3457e924911f21e4c24486f115fd12d60eb88ba89331c340ad92da8913451429f8bd8881f23e43c988c4870b2dc44178b7486a731f41c28ad2838328c403acc3900ea50840e0855b0382103c2a98c390f020d641a98be2881f103c2ad81c0881f2f8c5b081c10932103c5f884b5180a300c0ad848d18022f041e98488896b1c5cac0835289131434504848889332f8c0e0855b0382154c24c835906a512668f881c086a72d845f88bc1160a2aa40ad848d07a647cc4604075980e070443b81c10ab607041a9840f148201d43748bf1249a126203acc050f02156c1a4835900e912665f193d917810d4e1a9887703810d4e603840f038229042ad83531805103e2a981c0870b0d2c6bb43538c862f8c5f887f517810ca636b8740838328c40e08c08864b0f4c8be93d883830c940e0835303821844af484b506920ca43be43538686165c61c432583820d4c1a18009248207041a983432b9616bc1924353838257a41a98c0317a6301c554875b16090ca647c879317fe4ad460341c1ab4e0702144c38b09cd09d60ad840e83832d840e08275194e3384641898516820d3415e8a410bba1bcc43a8cd084eb302419e81c1093209d443a886684eb09d458241c1851207042f48c048513070460285a7038230148888b83038230141c2866503823014321833d2ae107061948ca9173633740e08cd916860af414441c186522e6c6708ca903822524669858316860af438a894319090ca61948b97170e5a1447c879314821fb45cc432995921bb41948cdb182a0cf4335879919721544597432995922adc6538cd716820d34194855118be21e42e585cd2d6d2ade3768ab6959307045648b97170e2e64b4288f90f26252495a8b94959307045648cdb167e0cf413a86ef1292333a564c6110e9a0704332877911f225245648ca71682334415e8583190612149884ac98c222ade332877911f21e4c52cc33d0fd9252600487190bd61cf2144cce1190a57fc47682888f4b12143d249438e961bc424292d72289219e37886ef18fd179e33b87208b7319f4a3c41c189f2070404b87170b72560460187810b2e0d241ab833b1462154c2ad807597822fc45f18b6115520f4c24680748b7307042a985b90f020d241ab8a3117e2301c5b08b4b160916e656781c1838228c22d6c715057a23420e0c1c1181112ee1d985e710ce11820e0d329038216b42cb84bb16ad07062d684bb0aba14b433d81c10b72194c88f845f20a613ec0a887d31da6092c88786ff0a532adc6d5444d9b5611346c644bbab4e16e40e085ad223e14a48e98ecb0aa2250c3e98ed314b25a5425d462f9a8e367a294c5330a22447c76585510b5a07042dc89430c5e1034294462f8b62594c31745298ca21024057941f04a60dec63284bb1da214a439d82470d59) (ReplayFast.packedGroup 6 0x181e11b87468b872d0c32f8d730b860974114852d17ca30e4a51854d0aa243dc9d1958f06b60a143034b43a98e14ba567cc3f0312063c35c82d714b52b1e1a083471686145476a8ac705be04045674ac7830e0d040ca8197158d2d0e0c38b3dac960b7c59e4275868209d41578b4316c252841a3827516862d54296827506820abc5a18b55130a2d8416880090a9a144428986e50bce3a0a5b0cbe5031e2d5e2fc832e96ab30fc5a5d167029a1ae25a1c3472a7e2d0a086c6dd021a56325a1c18704ea09145a0d64b167b0b5c40bc197032242648208faf2056431c0998816927f1d5c8a54275868e2cf45a0818d031e47f449f832f0d7214cc13a81cd839a19dcae6427583460d1c1a0833b088e09d249fc65305be24fc37b4b41967a194c1a38341187e2f9416f825d0452271c1178533221e563c1ad8b3fa946068259ec3472a7e06540cb91fd06822cbe2fc90c69493292467b4aa7a1623dac0bb8fe28baf19e42eb49a78eb221641169392900f260c61c46078ee22a9c30388071e4910ae33d863d08561aaa303c9a70c0e2b2c7e081711d4102462c385890bfe024472c4b2da90a33ec6cf81811a8121c643890b2964b49fc6d54b239eca060475f4997932e3f8a014c0290042009c1178caa960b194c33c95e501da510a564d05b20623e82528c4091609213e93d8ac8901b3b044068fde8ecf1d9c4278a511e6d2c4e3b2851518752c160768aeb086a5792581d0151eba05bc7ed4af1877e11ea575c40908f1238e60e8c7511c524f62048f088b1f037c49e9139006e163a573c3a3075a38c2572c435169d22f61f0864a8c0b1aac35686770c09181e76e81711ccd0a5e30388bd052e40022dbc6a90b6e5aca56cceaf02e23f42554c007012d08c6554823095a748e488780b28fd71fac142493d927a0a9a568cde51a5a37ec6e88acb1ad1255e17d8956959f170c0b64ac9a0423cdc7728f8125160a8481143c395de0a4c1e19430958f463449c85f8957b043cb07480f9eda3c2c81590c71f5e420482088d515ca09bc100880f0fa12ae60d381a52c891c7e7e58f4902ee42121e1c71f07851c0e38187c4956f1c6c37a851901ca1d02555c2fb20992aa655495f91f752aa60b9817f1d2108963e28703044a223cb3588f923521ddc97f8b5a954f40147e681711d552a7e2dc81a106b619f44fa85d727da5732212c159044a1f14447870308492a7606e955c866750741994a8f852617e22dcd515221e16e42eb4a8bab2a245a543c70f2cd9213e42781771f75245e48b8de71d3a060479b4a5182e63ca21bbd03906ee08148644a419eda3f940bb90b28ff304d43fc47bb8f7641f249cc393127128762b0967f1fc5208e7dd88231dc928466ad8d9502de36d24c2c9851b6928267ce8efd2116415c565907086ef432481c8377216d00360069075208e09cc77941cd938e07323ddd0791de641dc3dd8fc8938f18a46f041cd8d5a194c0e6954304b926c67d79063213242045658f0a934f3dd40b88e80930b36540b88d1a8a4f358c51f8e9b0a4e358246bc0eb11ad25a6747817702f239ea4a4c2af28f1235e39595e4918b16ec67448bfa34e428a449cdc91de23e4a433d289117e07d235ac0ed0d6917c62fc85f084eb229c13a85668be34214433906a84eb224c2f8890521e61ba413a48078c0e069440340bd94163d3405e489591ae23122f8c89511261e4c879876104eb2a3c13a85f1237a2a72423c75b108d0c3609a830c9287090c12b863c8e533ac43948fd28b8f17e42e34939845222ec12e47038e06271a491d0731dfe42347cf8acb20b123ce2ab8480861b0bcc18648e3a22232023fcc2f30ff1000e02387e10fca1f24001879e919b102429548c59a9a294409b8f0e91171df444548c187620eac80d48bba60245bc14946078282248a229c607089e114c5be4287ac920a1c20b48af9fae05e475a488f96b22f2497d8afc878716241e1488da00e3f3c0b78f509117364480448859a0a367a43dc141245121b67578fd102e24022433cef71f2e2b2c82748479fa23d4c0ba8eae905705cc0bf8e8a900b1c3c50e47eb837a238a3eec56115d51e2e2fc8b128efb1df40b9817d1e451df67db81771e611d6e5088a8a8c9b0af4326472b847a4f4a394c1751ea91bde6e9814d22ce1aaa379c64b2b2d1bb633e95d68d8301ac8ba46b782ea3da2326c48d136118de3ee95968c2346143078b228bd317a46148455189917a62278c328bbb43a47b58ec50a2a05d47f145a789ae27622bdc44f110914fe82f95a120b914966118b6b25f62c3a286d1d524922f1226ccbcd0716306a25dc7030dd215ea24cc1a7228511fe27a8c6288971ba4b4f442588fe211a20cc4710ca2106220ed32900f10e3e341962c86a71a0c14c4079ab4e01e2198c58508950c8e111834f0d8108c68068eb302e23f520f5c23103d509c6004827085f34c9c6184275a40e17c203cc1c10a8a01e2138c13b0e8102de3ed8b7880f307042a38079038214ec05b8271184e2dac5fd8bed1796505413a42718cfa14ec13882f917262e3c5be93d9111646bc42888f1139e22bc1918b9f174a19342f987eb28221a941b58b6f088e560a17ccb5f16ba322c5ac427184e20cc45f787c5067a2f349ec91af11e222bc17c8c1286634a74138c33d04e2056c198850d16010cc619e815b111a)) (q (ReplayFast.packedGroup 6 0x51e4a2c45b98cde035c34f84090ca208942dc469f8cde089406b95150a56068428995bb06b516e635589c70cfa16e4a2c466f801608947fc466b804601b408f464f81d61cac37f451f9ad636b2112c00b044a0ffe15f822d0665089606b800b0012065432795950a2a25f4b0789090952091ca9f852b0ea60ffc55e82250aba147cac2464f8016218c9bd897d2a2201b42a680108c7f10bc23d42258aae089206bc0d7001608c206bc00b032e007406b95bf2a7d179e28a8b4c8b7b0024270d3152a7d035e0cb95e901ad1096040937a81af007428a85bd084a035c080867b26961d4c32784e08b7b002c48b40a3980a27bc2e789f0803b21c4005c0a30312028c31f814d292e002c051818f0c7e0b5c0a685e700020dac3198623030e1b049d689af1ba6459c0c6801d082e16f42958551168518fe00580a30dc218fc325d65d1d0918fe36986df0dc21b6400481870bc1179e051800b0bce03a4a4f965d0c0f1b8474245e78016028c0c3862b0c461bdc36986df0dc21b6400485e18d8206345e145bd9ae2344c6c68e2102ea354c16b814d1c0633048b38de88147002c048800b29ae1784125800b0bc209142de86330c6a179c65e81910336028a2f3c607009e1b842d885e7042a0b9c76a814908dd17862de800b0bc218fc315862322421aaa2f0c00b0bc2002c2de953f0c7f181c08394a30a51181ea518b248b7b002c2de80908bcf00041b586330c46105c76a85b08b6f18ac31185b70d4d1716038806f0b89178631a862304ba0b7c2d845c380020dac3198623113916f600594d70b7a32b42e145dd8c6a188c12e45c39caa002a2dec00b0b8616f416b817b9b6635640bd824b1a3116f600585c3158a0cec2de45c3801618ac311833b0d4e1aac1768e390b7b535c38180c50b0e16246ba8e071bbe0bd45868b09161e2c1c374866b0fbd16de71c86aa8b4f19f49384593846e003a293d3851c8a07b228fd6b30b6e54dc35444e1927e5632268c7c9094513163e784a2896f4f5c9d293be891342fc2b090c288a7012c0238c171c1615847d343f78d321a7a1e8d01905e62aaa14dc2f31f5d0a3e32883f70c7907d600483d081af18c431c86290a2a33ca05fc5a709c1003e76186b71fc1002e1a380d70496002c00780e92cba26bc0c4818d031e154c0da91f1029a3a4c29689b0801f002c22980d70496095c121800b04a20d0405f82d70aa615644be807503ea4204820902b1a02431c0078a5b03363c2a007c0cf04de003a0fac7550f0e1e1435a85dc817f1d540048edf0aa61564b078075021e1e0c35a880e8017035c121825704960d0400580bf01d259744d785e1031206340c781b5029a3a145c886dd050a18f414981f50b3e39e42fc8a9683eb102421a864a817f002c1a380d70486095c1a080bf03ea0b44296827500121d5c289854d0aa218f4372829b1fd60a3ca3c429b8a261d5c31e854d053507d600583470a5a02fc00580d70486095c00487570a22144c2a685510c7a01d40fa82c90dca179c5288d610eb6103427c8a1d20525854471844f13b10a6e1ad828f8d061c820fac54d00ea154400585130eae02fc1a380d70486095c1258341067607d458185f90f8a223cadd921714a212246b0844f183907d62a680750a261d5c31e8551033a067c1ad8a3f153e1a0c1478a510b3e3c942938253143902fe2e1800b81ae092c00581872cba062402cc18f14b5002e06b825104960d0400481f505ae0b4425b8e57017e12ac2629025210240ac84c90411a023f9486f90e900720e9c02c80db027e002c863863f0f89016686f90e9074e40ac0ce819f1aa219bc7d780fd1572016205fc3470682035c125825104ae090c0fa82d7096e395c03a829b0aba107c21e84d116a63c2c6808593017e431a268c3d70d7e10d44c184d12aed02fe5a98f0b1a021cb405f429b80ea395c00485510536260c28f94a30b79147e4fc8479220e1b54a86429b8e720a6c28f45bd9cae2a7a25bc1f505ae035c128881683eb035c128824b1dbe065c0ca81910e8e395c1a080d71dbe07d4b0780750aba181c12182570012043c8a8872083eb07d476f80d70486095c1a080090eae146c2a6893f00ea181c25b82c103861b942de8720896f02c42a8854d02ca146c25b880f89f2260a25bc095080a4ed489f8071096d07d676f8191032a065c06b809504a2092c56981f50aba1d1e255880e83eb035c1258edf032a090c0cb91fb0322095c3ab851b0a9a24fc33b874705820b240fa89b08e8f0024b574607a6e6216414d898284eb144429640d784ea035c229c347195909d606b8453048a09d48b38c8f031e053417386d7129e56049d045dd8326260a229c0d704ea061c4d78189031a063c68f91f10d720b5c0f989b084eb2cf461f40d7868e035c13a845322ce05342ee445384ea035c12683470682114c16b87470a5a2614289854d00ea13e4a518ba70c0d1d1e13a85c3868e54fa229c275068e54fc5f2427581ae09d40c38b4a84eb035c1228b41187d035e13a834706822b1c56785c3135e06240c6818f0e8e0b5c16f8dd30a5a15342a880750a66197c12e93cd0452502406b859f0b02114a5a1c75b0b3d1d1e1a38acf0bbb14b42a685d500ea08dc2ee45c3868e09d45638acf06822f9416b82df1c02170c296854d00ea14cc32f841704ba1344a51822906b6) (q (ReplayFast.packedGroup 6 0x3fc2e582d9029e02dc2c385891bee29d4537891d14e21bbc3a48a730cc60b5c25c86350c46096a306c0b70b61181e038806b08f511ae2358e548c070574000803b06d61e84294879b015a1efc6468cf5013233e2235d4d708d516c6000858728c911ae05e853308d602dc369862b0c6a161c2c4858d0d961cf4781868d24e650c43d58ddf124248f4483890a89cf05746d380df1b3511aea1d80bd016e00041b58cf114a502f666280bd0626111c05b86d30b0e188c2c486cb0e7a3c0c2e5868d043e49cc235847112b624848ac891b122a244c388838b079e139a298c0ed029e19ac4a6452d923e24641b789128a532b9c00040bd8d961b4c05e87408a4715049ba451980020dac3198623082e11b629d8530817b02f436986cb0e7a359c16c81652946004c089844d9b8a16546ef40ff8c56188c075866e817b157c00a923f0c56161c3118589089a041c07f82470d5602f493940ff81fe521a226c7230abe36cc00086491c990f0e2268cdf040236ea089d1df02250d0e29191cb1b510ce602580451a5d059600083ab075a38ea08dd4b5297900560008e4d075a02dc39180011c9a390c6ac80151a3103fe07f857f0a76535c000836b0c66188c125846c81ff1b2c36987410e7a02dc31585870c461624355927307423bd43d082d705aa359c062c00106d639346788e431be2356409e80df0e5a046a05ecef5074202dc391800106d639346788e371ab22a146ba40b7867203142be80c5067202f4a138623018a0ce405e862b0b1216342c586ab016e1ceca188bb7275a48640718c151cd60e6458a40b7816e0ce436986e10b0e162436586df0e7d02de06280bd016e374c3118339017a0314a1386d30c561b2c35580ff0e7e2f9c90c40b7816e03142be8338816f031419c80bd284e1b4c31586e10b0e188c2c486cb0d5603fc05b873e81ff18ac0628623067202f4a1386ab01ca16242c5923b0b1a1ceca188bb70c9d031619c80c506860f0c1a180c502ca0ce405e869f2a2203fa1a1c339018a05440b283c5017a0ae607284fa818b05940628b2d0c5e56547078dab02fa354a062c339017a05941e280e5018a0ae43038b24818b14642d886d30c5606540cb8d070a521e2406283430c1a1602294c5190b62145405e852c8a3302f434f8165867202f40b2851901ca544407f80bd0a32059429486d30d961cfc6fb80aa8a3316242c583392476059429480bd0da618ac311858d0d961a9439f82d90f4201d49ba94311b862c5400980010076162460a8d751c6e390c6d9813306be180a1e1d5110e55059605e83390c6a1b8436c86230d960594072854d0ab22cb4317833305ca0ba40628197032a091c1e185190b0254fc7104165867202f4369862b02ca2c942d881970a2a06543c48a6682cb02f419c86d30c561d1c0ca81971cd605943c4855c82cb00041b5851502ca3b9c4e94747867250fc31785290da618ac31185890b1a1b2c352873f049650c41b3864f962a3052294c52906721cec05e800106d618cc3118747082e1d4c55b80e50a66193c7364753867214a40a883c9017a13ea3a3c33902a20f2439d80bd0da618ac37085870c461624365866b09f601cc07286ab0dbf0b8c2dcc21916f114a619c873b0c561b842c386230b121f6c1738b79140a1aaa19cc6cb0da61d042dc83390c6a188c16c852901d203bc12e45b98da61b2c2dc87408bc3086417145b98672524466283390b720b5c39545b9867216e416b80ff81fe36aa2dcc3391bee1b4c365873d029e02f42dc943b015601d22dcc40901da520c4a64529817a4ec219cc339030e0ce405e85290da61b7c37086d90d9606242f04529867202f4370965d05ce09441724339800216242dc8b251c8e14a4083874710b20ce41f495a11aa635c425b8e328e8f16e4592852900020dac04a86331c561b4c31586cb0e7a510c5f345b9817a1b4c31585870b121b2c2dc869f0b62065c28a852b0e7a1d0478187890d1a2ddc10f92730082443c19c855c8d3f535c89045b9a9ae50ec05e80ab017a01d2291c14302823672226ccdf1bc5044e6d481371abd02f62dc8113017a15ac34f844c817b02f432786cb0da61d0429180bd8da61b2c08987030b7200041b586df0c462cb459285b10a2a15b405e94190a61148e38186350dc20b5c19b4113822615ac72a4113822657ac3814113a9ae16e429185150e0618d4370853106661c0c1258251022518be3178d471af205dc6a0472d840207ec6db45238da618ac2c385890d961cf42bf8741078e1a3442c852324e51cae682888519f605e46bc47038abe150403c469f964a193e36986cb2a2252443a045b980020dac36986330dbe1b2c2b785730aea48fc3a08ee7043e054c2dc864f01d224bcb40951515362ad456e8d8d1c7a391c6a98e331a6a12742108c4302b62dc2327c5730d961b4c3a0856f0aea1a7c896864f0d6f0b6413045b98ade00041b585751dce15cc31a86e10b720ccc34fc2d7225a193a337c6ab17cd193e6c68d1302ea354a2dcd6812bd512a606b94a30016035c112c1910ecd035e06b82250012002c59a84a90aa614b47fc44a9801619e412a89a7057e19e400495cd048e0ad49a7884a84ab19e43aa855312fa583c25482472b9a095435e4225844a57ac112800b0b7236d470d81731b2916e611285b901ae19bc327867b0cfa) (ReplayFast.packedGroup 6 0x4048805b0112526c056c2470b85022603180010122005437086cb05b2044a034c0f30111018ea6b80910002004c031948680271b840628b2c8003024402d800122ce061c0a6824b01790006048805b002a002c00b801305ae01a47128245002a00041b5858728a2279453d4089878a318a009d4d700b654fc00b8091048a016c00a800b02f60abc8d980690496319c15a87fd091e03fc000803b015a2894097814b02ae004c5a3832101121e6a056c11b0a660fa46d9815d0c0602b4190406980b6005400580f7002f024402d80151c4e020c8b385890b0e024400a86230d9603643b7868d21e217fc02d943b002e0714a1d816500d21cac5184069848e0abc6718068802f0054a9f862f002d036604880151c4e020c34690f100b6002c8b3943b14610246a6b80d90122016c6e982e901b2024402d8015054e188c31586a7002a2edc60e945105b259742ee42e981b2024402d80150c56161c31185890dee17fa0e2c05b13c2282c76a4091838a0242153c0ab09f1024600a862b0c46024400a862b0dc2161c31185890bfe1aac2db85e11675071602d80d905d21a2c00a800b0c56188c0e286ab0b6e0b7c71282ed0ffa0f0c6ea852906860054000803b0b0e162451d8a39146a28cc95a8df11b66393470388ef02ba53743f782a7103a4d7418242e9802a002c2c385890bfe071206cc0d904b70054315862301231a9c04841c5802a18ac31186a728dd036602d801525aa18ac31181c50d4e03620e2c05b002a18ac2c386230b1217fc355869f0c56188c00a85890b0e17fc35586351676086412e405b8ada016a0bdc01502f651ba02dc56b00b5036600a800106d633c48e680150b0e162464380d880b7535c2b7805a8227086c9a74063838a018a083cdb302fe346202dc05b0a31018e00a85870b1228d451d8a33086628e202dc05b0a46018a034cdb31c9a37146ef815d02821652031c06300b6278400a862b0c4601a4352946f016f36cc70b81731b2501a6031805b00d2161c2c682470226004c31a8165002a16242ff88eb089901a631a862300d20b6412d405b80c6016c37081070c5e031405b41d3802a03de315862310bd02de00a80010c56161c31185890d5617fc9db8bb71c92355c24e8a5680b7018c05b845101ee1b84062801500020dac31585870c46162435585ff176e016c67880d9802a161c2c48c8880b700542c485870c56188c35585ff1c2639246d78e3f00b6355a05bc0630c5e2d1c37080b7018b091c17440b7815e02da031c0630a3102de00a862b0b0e188c2c486ab0bfe12e2031c06305ae092c034c0150c56161c31185890d5617fc5db94511839018e236824b07d2046c0b2855f002a00041b5862b0b0e188c2c486ab0bfe2edc60e945105aa2abc0318069009227f46588ddc80d300542c485870c56188c35585ff176e139c000803b00ce21a42308e42802b005403480b700020dac062856f0aea3b9c29640c5802a1b04034401580d2031406c8069002a03c49d88cc481b300542ba8068818b15f400ac4ef018a005403486d30d9615e40e980d9043a1cfa06cc015018a01a42bc86350c4603620e9c069191e188c034863501b34e7c12f40c58d961b4c3a08e55018a1b4c365873d00d24eb457040c58ade01a200ac069018a15f400a40c58da61b2c06280d90e7d02f636986d90179036600a82d500d203649cf94270bb9031600a80690c56161c3118589043a1aac5bc80c51ca903662b98068818b01a42bc89ae802b48fc03480150da61b2c57a8740802b1b2c36980150e8102f60c681892171005603480bd01de4ec42af824b05ae005205ed23f0d961b4c3a0816500d202dc2c4858d15c23bd43d082d705aa50c406240699caa036423581d300d21b8417182470da61b2c39f868d14160fec311876f017a130c76540d988d6074c03486e105c6091c36986cb0e7e1a341fd8053009a02f405b855f0ad600041b58e431c6e346459b80d91a750fee0e986d30d9601a439f80bd07922e8c23586e105ca0b8c0a889be867300041b585870b1227941fd4069817a01a416c873b016e00041b585870a6101a672a81d30b1a11ac37082e9048e1624a1886230d9602f410d873b02ae02dc000836b0da618cc19c942b082e01a437e841a867311ac36586230ede0ce4299441b8b122c5449041d388d602f4000836b0dc218342c58ee708360f1407685b105ca0b8c0a881d28b631834000836b0b163b9c20d80ed017a0f1431586350b0e188c2c481570e762abc3538311027626a44ce89a306ca48f42e6946d1265162e23586350c4618342c5840904bd162e23580bd0dc2162c17186d30c56161c31185890d961aac2dc873e8b17183450580bd016e16242c681570e76368c1888bb7286202c453e86fd162912e65db84b88a5b00042c3852c8a632794519446b88d63952277c0b700020dac77385b0897300042c38a5714f20dbc521446b817a11ac072c4ef01c911ae23580bd05ae054436986cb0ad613ec1e4873e88d71b4c365846b0e7e172c05b86e10b0e28cca6b8881147511ae19c85890b1602f4072923b0e760b5405b800106d6161c5578b1513ca29da19cc56b017903fe19c8ced1ba902f636586d30e8211ac05e82d901fe0b5c13040ff8a6248fa05ec0bd01fe1adc23540ff85ae11aa05ec46b017a50ec36986cb0e7a)))) (q (q (ReplayFast.packedGroup 6 0x30e2050c0a101fe05e47e18f711db62b2c7df42cb8dda0cd46479167029a0b841238b5685671bb419a82b3191e459c0a682e1048e1e2a159c9af0dda194c19a92af25920ac60f685f084db3d040bb8fc284bf026c0e986c084ab1f3c13787b729b103fe7518e7f1cc62b2c74f40a19d5205e47e5409f8136074c9d689af0d82194c04f80a1062604eca7a80f101fd028604d81d3135e027c32986c1275a02841728dd3029a53d407fc9c704bd028604d818f0f02061c19a818903a6063437685f9135e027c32992af050a2b4436093ad0dae1b8c050814d29ea27ea050c1d3013626bc04f818f030e06340c48653255e0a143c083350dda17c42fc86c1275a165c05094f52be209b432d40a182aa044a04fd427191e459c0a685ce8137074c25485970a66194c04d951503a612a404f851f0142118433e82af2c264e5427786248143026c04f851f0b2a026c994951506b62cfc769409f83a612a443a865301364ca4a8a94830b2e065c0c8885926e60954376807f056e4abc07f8825014217c415885f9013d0ac63ab85510a9a324c28d851d073a00441b482cb0bc902860cb93292906273c2c0809f0a9a0044a8888be813f25f445f409ba652026c0e984a90b2e0284297809f1ce205fc0cb8eb70f02273c2fa85808143026c0e984a90b2e154c4e785f50a6639c40cb85812d55027e994809b03a612a42cb852f1ce230ec6d6819702021e04809816d139e028423085808137074c25485970a66402c0e984a90ada39c461d8197032a1e04958809b0aa215342f0807909aa1dac303801081371e040808aef02da38448518355013e02843c085f90cfa026c14e83f707aa0acc15881f113661dac37e85d08adb15b425485970a5e3b542a685e110da158403a45e18a7612a42cb8533162639c4a8890ae8adb15b425485970a65145e994846106b508be0ce91f0845708bc115438d81a610841c642ed947a28bc1768a2a85f328f417c8a2e81630e2c57c40a38ca2117c35689c711221cbc43280b10146097c12e899b0a2d177600495c28baf09ec35543298ca60ca22e7c11305c917160e782e28b874dd41724029ab4e00a22dcca8b0ecd0a26388828886db1c6c004874105920db2014c56d05d1000600080288b6f000434b4255800209521fbc00107ed16d600086b4821b0004086428f80020a3a2d8c0010bad16560008b0481af000406b41f5800207d2254c001095110ae000842a8b1b000446b458b8002250a2c4c0011401161e0008736813b000404e42d380020b4a2bcc0010f5d099e00082668aab000461a42c580020b121f1c00107c514c6000960284f7000413d452d80021afa294c0012bc9148e0008e8282170004085423f800208fa290c0012c85146600088e88a2f000457942cb80020b2a175c00105d513be00086bc87fb00041fe44e78002229221ec0010879130e00087388887000422141938002064a25cc0010dfd0db6000836c891f000428b446d8002594a235c00127b511960008e4088c30004add42dd80020b72228c0012b0910b6000842c84fb000413e410f8002043a226c0012a1910ce00093c288370004aab43fb80024e6a1eac0010d410f0e00093e0876f00049e5436b80024ea21a1c00127c50cfe0009392867300048af433380024092194c00122a90c8e00088e48643000431e430580021b92181c71b04e10bbe19e8b6885d311b40e982e90a4228ba174c54703a628ec0e9846d05d228ac24392bb05de20bc2a08a6285df4a8438582ef0ca2507c51a42ef905e15142a082ee85f328dc4c88a2885df29844c88a4485db20bc51642e983a628f215ac33d16bd0a9e328941e852b18a431886a484c30f549ec425b9472288c97d8a1a83d7194c11482af1cc217d20e9c55f0a8210720e2c001059a1cda0d6c55f083905ee49c858082cf1bc45154165867a2d9a0aec0010e620b7208dca391456286c1818a2282271b3c194410795f62a845498bb281ff206443340f78ce60c8a06cc4650d5903162af82ee817b05bc19f40b983f6255a05bc57515c902b635182f881470adc2da4013826a004a048c68303d5022601d83b680c70114686405d82822542028c0cf0171005e01c86b0802b0a544d6401383fa3622000ce55000201b4009806b00ba00540004013a9ae004a00ad159002a17140298051009e16247268d75162a276c71b401380c600040108013292a005a031c001002a161c2c48927124a247c49080630dd24ad438285cf09aa49d200bc017000201b4035806f00e2005431a86e100161cac199805a80c7456400a85c500a6013c2c385891236249448f89210b9e37e202dc5150031004e00b80150002171403881d30016016ca55801304b5016e00a85c500a6013c2c3858922b250ec4eb80a31bf1005e00a80010b8a014c02880710ad615b42aa8017176e016c19c8e591c2e091c08393b680b715b400a80010b8a15ac0388555002e2edc0298051048a0ce200bd159002a1714029804f0b0e16244ee89ff140e058c6fc400180c6024400b805b191e00040b34063a9ae0244370800100b6005c64780ad05c5005e05b8091017a018c02d8001002e022400a8e252936091c00a8589035a514453f8c1d0bea338c50c8ddf03c2287a05bc09100b6000437080b705c6091c2de872a816f018c16c800104c2278405b40bda9ae) (ReplayFast.packedGroup 6 0x21409f80dd09221e4441c87f721f2420c4b090470372022420f8caf28f2099406c408980960eac01d81f70f22210c4d08081010a0fd4ab295df011215a206cc03d03ee1c4c0f18f8d05e2066483a403d810201f404290691656085c10f90472066420c0dc84131ffe00f406c823320fa0ea483c835307d2420420690771ec20d7c1b9883f106e1ffc42193c929f2099420f9479195d0d4e83e821f01b2085c819807d010a0204595904703ee01f49b98fc906a604cc09c8f8d29463d1a1a9c0dd007201243c8922d2ab20d4a1d4d06908263ffc119907d01ba087c01e80d9042e40cc01c807d010a02045959047009207dc1d4879b22620ebca96908320661e9c83b43afa0d2085c10f803d2102420c1d7840d15490ebe834821f007a036410b9033007201f404280811656411c02484131ffe08cc83e80dd03ee0ea43cd913129cd0ea6099814102723e3483f95131e8d08ce01e808507ea08cc49e9080846741a410b821f007a07947b0907701b2420c03e808501022cac82383f5083e08cc24183e9075241e41af884529f10ea6834807d07ea44fc119c67b286907961fa8a8926fe19ec11940d9a1060fd41d983af075241f483b907915124dfc1b080d8807b41a42098fff042e40cc01c807d010a020459590470092087c8418ea7007a07940ce8197033e3e347e48ef308fe0ecc1da83af075241f483f90770ef641e223fc0d503ee01f404283f50f2254240e4922d20fa0fa4a8e841f08f511c67538fff042605fc22ec2d720d907967ff8133033a3e3201ec4131ffe3a9c10b9033007201f404280811656411c0dc821f03ee41d401e8ef303ca066c7c641e583ee01f404280811656087c10b9033208e06e401c84131ffe3a9c83a803d1de60354841813303ca41fca7787cf04da0c260ca8fc883cb04cc75380d5043e420c03e808501022cac823821703ee0fd40f28f4704260c240d441e5a06600e402483f51bea0df483b83af0f3644c43d3403d81aa411c0249083011609cca7f87b50ff64f7c0f282fb0b5216ac7c6803d20fe10660a0936688270fd44d742cf87ea37d416781b121011016105800487eb00a484043df85b240ca1ebc18d1cf10f56a96907686ab043cb074353aa2a3bca1a7c00908990c2669187e085973fa450d42b783223e32153c3b1074a0eac83f907920ee110425e929284c7066c77942339bea03b420284b883635254907893d0003194c00040a381f24e44131401b82b6006c11986bb0d8646bcad4861d0c2a20b2039c477288500962a08547059600942fd85fd0b9611c4153957d08be06b40d884f70e5e1cd4174830900e6028a0d8c47105d20c240d882b68613248448a892910f2246a174c3d70cf6155488742cb859600942f9857708e255f42b782b6859700942f9856b0aed0ade174857e804b57242388627056e10641238471054e572432886a50cfa189c15b841901d6009400482cb115a53ec209916928f2117422f824b27e21ccc0d6912d2bd6145c2fc893714510b2e39e847f0e7d0096ae484710c4e0adc20c8651082601c401282470b460e0215bc4712afa0ba2159c34f13710ac607291ec853b1f8c3df8114850744bc0de91712c5909b607e82fb0245018e045804501aa00d4031920084bf09bc0284237885e551a0c2c24f0b19058e2ac81c0825f00a42bf4107830a57aa07fc00b01350286ad2850b07e9027e2c287110f4a238200ac13527160c22007c18f030e0cd4381809f0382155c007809b0c6e06240c680150eb602846479167029a0b841238355115d028636089af275a0cd405080e929ea4ec40a682e11cca22ec2fc82b11a7d02866be88af2602229a04fc00f0136063c0c383350e0618dc36089af275a06240c6801501fe1d6c0b1962f0142054ca7a85f9013d0286b178335020e53d412c93850bf20282083d62f066a04bc0a6815505c20b9436e83df270a17e46cc8a0904da1c7c05083b1040e38142c786810d1e11540838bb882c71b0412f40ff8c6e1b049d6800901fe509c647916727420534a8082e105ca075c12386dd0dae0b0c0b182830a621c742958b2282c722bc14e8dcb0d062c1c8df8b090e86058c4b440ff8d8226bc9d6833501fe08dc07494f5029a39943f58d3f151e0ac60bb8fd6846f0cd412c88af039e0a1454740ff8d8226bc9d6833502a653d46be88af260217e200ac00f0136063c0c383350e0618dc36089af275a06240c68237056200540a994f504b20b64423401581fe08a400a839306a64abc0f842b18c6e323c8b3814d05c2091c4234237801e063c0c383350e061b040c4818d013608dc12fcc8f22ce4e840a6868905c20b9436e83df0a6108de36089af275a0cd4b1780ff02a653d412c82d90f1503fe15882c10b89027e38188af0eb615442958a80801f026c0c78187066a1c0c0c4818d0aa615642ad80750d8226bc9d6800f29ea05342958a40801f027c12c8d7d260218dc4d793ad0a562974007814d05b2047ca0489b0813f18dca138c8f22ce053417082470a56003e007899f1e3d026e0e9809b031e061c0c68189013e097c07f87550aa656fc33c85590ab614bc03a85d50de6152415b9167097205342c940ff8566194c16592af135e4eb43768335259217e40f68ad1014203a49cf84b9016653d4504867b0cee00ac0a6839905ca1b5c37184d3046e)) (q (ReplayFast.packedGroup 6 0x1f9c91687c92262206c05d8c6900be19d438a848d057a06dc38a867520d2204c16c8091007240ca0dbc03d1ffe04cc13280031be637bc1939047230607b49c28801036e40cc5a888d103961bac18741e58fae360a0efc19d03b700f404c8159016a0684044907504e6411c132800326ea15640f682350bf102660ac803d1ffe033c7a38e9b013205863df87e31ab902667a3803d1ffe04e40ac8e9b01320b1a053c2b90a05026601e8fff1e8e056474d80cf1aba107c7a3803d1ffe02640ac8e9b014e3e3407d808f016a1f843f187d5243a058428281db195e41f4a67963303ca52b475341db87ea13342ae9293045e094cb1940a79e8e00f40ac8e9b053a3d1c01e8fff02b23a6c0678d5c812312ac20f81db03be43bc3c783a107120d741cb90788113056401e8fff019e26ec91687e1012200f47ff89bb0f6a1f340538f8d18d212ac07e8133011248b43f080cf008a0fd46fa81f920d2327483682df20662d4401c879f0742085c03a800b088600240f44217807a3ffc4dd922d0fc2029c7c6813327b907e601e8fff1376029c7c68133245a1f840678199035107a601e8fff20fe53cc83c856120fa16fcad04199807a3ffc0b9845c814f528c01e8fff137648b43f08159019e0242044c03d1ffe26ec91687e102b2033c04880b501120a4c823803d1ffe26ec91687e1019e029c0ce80c19a663e32053c03d1ffe26ec3da87fb02e6018c836903305ae03040fc4089a08e00f47ff89bb019e02240538a1502e641b416b80c1a0d20bd4a518f8c814f48b43f08159007a3ffc048cf471d363572044d047007a3ffc4dd87b50ff607e48198a1500c7056401e8fff1e5605cc16f906c80bf04cc9ac403d83123e340c3818d031e3f24779907501fa018c823827305f600f43da87cd0ff62604a5c81f9014e41a201ec1891f1a06340c38fc9031e41d401e8063208e017c83f81551de609cc14984ab011e000c1fa94d9142e03040658e791d4e107c37e907d20f20f14240850107165514412893a80bf0bec7798273095604dc257826d20f21f443e787ff0f6e536402f8e7903d241f42d495a080c700f425581891f1a061c7e480fd031e0634779804700060fd40318199006206dc04881bd12b240cc1cf803920f212bc83f808914b90666001818f031a0a12053c3df1e8d018e00181ed030e063c11a80628113023c1e283c120fa41dcaac835f24b5018e0c79075000607cc8f885f8807b061c7e4818d1de6023c0c48f8d01fa063c83a806320fe128c3e787b7007a41f473c955929fe536405d9079208e099420f8b9d030e3f240c48f8d01fa018c83f84a30f9e1edc0c68ef3007a41f473c818f20ea023ca7f904729b2099484194ef270a40ca01ec187007a3f22031c1891f1a061c0c79075031a3bcc0018155014e022407880628113055400183f501121bf425e911e8113063483e8e7903123e340c38fc901fa063c83a8ef307ea37d483c87bb03320e9404482a10f9e3d1c4c080d986fa41a2053c3c507820eec3dd40898f6e2124a8e95590c323a9c83e81e520ed018e6c58087208e0a4c139892c807b06247c6815907ea4eb46e982cf0915000e031808900063f2401e830103ee06440534089800610947e440638006065c7e4400381b2018c00180890393102484040898112072483e83f50ac241fc25e889883930fd40e0854d169a42020c5c409081a41f454e907680c7000c1f48159007a3a9c2098fff0ee204fc441921d0fc64582001c089007a01f404283f50316015c77984130c7e3ffc067813f02b207dc040807d010a41f40e480630166000c013841f26aa1ed43cf8037023e3d1a031cfff1d4e1dc403140039ffe02cc01583970956000c2668f8c8007033c09f80fd28ba000c3e78c9d272241b4128903283930ecc1d583b1210641dc83f84bd0bd9062e040807d07ea062c0da8ffe831702241fa83f320fa545475381f703363e3415395088113022406cc4131ffd02260c59079009600f40fb813f01b23a9c91a803501aa0224151907c81130214037807d010207dc01e90790112062c7e480d91d4e48d40e48ef307ea56220e4c0d5006a04fc1fa821720fa11ec0e4841f2aa2420a10bc3a500c5072602583f508f6120c20f886526aa1ed43cf89df074641fcb26907681b342040e4808507ea37d40d8854d20fa07042b080d8839302241fa852a8317064483c818b030e3ffa0c5cf8d07ea065c0c5803d1f1a04d418081f720ea3fa4183850681130224840418b895612bc06cc89920fd022683c804b007a07dc0448ea7006a03647ff81891f1a04d40e4907d1cde0e948778791030e1f3c9168fc92ab203f47798981031641d20e4c03d01b23ffc0c48f8d026a0224753803520f2100483b81871f9203f40e480cd031a3bca0e4c3a3009607dc1fa90ef0f9e53cc092907f0956226206cc0891d4e00d41f49079009600f40fb8081027e035406c907d080241dc1d181c91f924dec7a382131bd9036683c804b074a07242ce8fc9245a0364a8e81e3832a3bca06cc195195d02261f49079009600f418081f70812103483e9077075600ec0f18fff027e037406c80890f2240cc20f8caf0fee08641069479208e16ac132819f03363fa40f441e3a0f200f40c48f8d026a06641eb80888333063465740d9a0f20d7c01d83ab009600f40fb808100fa) (q (ReplayFast.packedGroup 6 0x5c40ad81291ac105c64bb896d128e20144b5407980f225dc4b7896d0ac625aa03cc023004224440b6866b0032035c03c89ed12a604a43be854280f301e45e989f7150e255203cc023004224440b6866b003205c4227801b057a1df43f989d48033035c03c801900d601c447940798032072c06b806b00a6013c03885710a7a1b1c947847c8033072c0c580d7122201b4035807100f212040e481b500da01ac026804f00de01c40d08551003101e62af8e1f00f1072e0db80d7122201b4035806f00e212040e4855b03b2283c4b98a0d067a154400c89e90396056c284860b0f310766035807101ae12040e4855b03b2284c33289751222155c2a889e3113e27aa0ecc1c912ca244419e81c901ae01ac03884810c86008c01081cb0aa205b20e5c06b00e2035c240818b088e2444b4b85570346215403a41c9831657a20ccc5b910c5062e0cb818b0aea1b040c5c18b122219ac76f418b92220084a4a818a82bf10d42da412daa22218a06bc1b70d8201ac036806f025a01c406b93290031035e48881d300a6244402780d70ba204b40cc815902d615342a8815f11f207220afc15f12221e4c95a81cb10ea25c20e5c79321fa0cf49f593050ec1072640591d50ce227220ccc199137906de0e98910825b5a5c0cc812d2bd60d6a0ccc1990a8e2444036806b009e06d406b41998f020d240af891106ae154c2ac8965131a252c4ca833d0c99057e4db80092cc6057c488804f03a6035c1a38596831719ac5f241719222251c4af801b12a5057e036806b22c5055e09981411f5904b611482af0cfa48f2094c9e7089e27a2031c67d00c5048e333935e81b31c5c99040c194720bbc61140bba56a0cf45b140b595d20cf450d4099801231941824091867a5aec9f5408995322502033c253275e1cf2031c65311b227d423082af1f6627041e388de80c3122480a405f81ca0db202ac1d90ebd01261dd856b271d011607c831c807f0dd408b40178abe0d7c01d804b040a019c426883321f2115422480172a461c8c25584f8807b0124933401f8b6610fc9d74003807e3bcc184803f1de6017c83e803d1ffe011475380d5003e4874001907f01123e3409983f501fa05c444183e907e641e402a94f280bf011400f921d000641fc0448f8d007e3bcc01e8fff07ea017c7e4897b0fba12ac25794e120f10116001907f007a3ffc030907d0ac20112030c03f1de60184001907f01123e34257907907ea07241f9404587ea0114030c03f1de65454001907f007a3ffc0448f8d07ea017c7e487dd039241f202fc03f03c5007e0448f8d007e3bcc01e8fff0f96007c6348308803f1f2c048907501123e3402f82fb208e007c3f1800320fe00f47ff8133007e3bcc1fa8df5095612bc83c844128f20a34148806120fa03742b080750355018619f83f280bf00f47ff80891f1a00fc779805f0611007e3f1803d1ffe00fc7798ea701aa007c0ca8770803f00f47ff80890181000e01e8fff01123e34099803f1de6065403087e300063a9c3b89160800700fc779803d1ffe007c83e819f01123e340ca8fc901fa04cc03087cb02463fa40ab907504da411c15380dd008e000c0708d7b0dfa2c6c1e0908320ee00ec3cd820520660a0ca9e4061807e3bcc0ca8fc9033e022400183f51bea20e404c815100c203846bd86fd07820f24a8a94e9032641e483b908307d212fc1af90f909f240cc20d80630595018604c921d007e3bcc01e8fff003e41f40cf9075032a3f2406e80891f1a0fd46fa877112f6018406c40998f7e00fc779803d1ffe06547e488411e8d007e01e8fff01123e3401f8ef300060d940a881571e8e41a407c809120ea3fa400f87d10f961f2440f87bf0fc225142878b27206641b41288ea6812300fc0cf8ef28113098c01fc0891f920244a888f4703223e3407c803f007a3ffc067831c812302247e4819701321564255803d1ffe4204048907d2b2a3a9c045907503223e3483f8141007e033c0288db906a228f204cc0891f9200f47ff9081012241f4aca8ea7011641fc0a0803f0f5a02247e49081032e41d428a803f016a000c1fa841f0aba347c50a91f104e607cc8234091807a3ffc83f803f019e0fd42b083b100ba011625581c0807f02247e482b7007a3ffc84080891f920fd46fa803f20d211c404a804520fe54447a3817d20da0b24004819700161ccc2478e1f2a7d01160448fc9007a3ffc840803f20d211c4aca907d02660fd42b083b100ea12ac6e6887d0f922354a488f46807f00f47ff8133210202247e480cf008a0fd4048803f2a2241fc04c907d2b2a3a9c0bf906d05be40cc5a88c95272253741d3907729b641e204cc1330ac20ec403a84ab025248846e6403f81123f240488301007a3ffc09990811e8e084c01b94b92b2a1f3c83e87b7013200fc5244099808a04b40c581e707aa41e201fc0891f9200f47ff90810426565483e8009016a000c6fa85271d260994341803f20f2065c28a85c1072646242904091860204840cb8fe8811300f47ff800307ea0224132809903be3e3407e8009012205cc031819920da40cc834800b04061c8ca8f82f5208e07b40f9802d0e3253a43a0409183be3e3401e8fff0266033c0f2803d03be3e347ff8133019e06a404481df1f1a03f4047815f0446166c01e8fff0266076c1a48099019e01143f087e30fca) (ReplayFast.packedGroup 6 0x23444187d907d21414295413f827e051601490b28093074c024813f801213848594049804e3f5411890b30052012409cd5a72241012680690b3005200f47cc90b1215a491c14287dc804f403401e8f99008e386c0a88139023e54440c990b3005e009c11884bf09fe15ac0249505292a13e485a8d87214e1c8c20d8069007639748434139827215ac8594139946242cc806806902a200f47cc8133008e54440248fd5215203cc27d854f042e0e841e490a7215a42d401d8017206e0b64843820b1f0a542483682471d6503ce70d84bf032503561e284428097037402590ac80d303541758eb28097036c06a80cf009641b47598ef908c6093a025ce1b01b60354067906d1d663be4a8a947907f2102c13e404183623c9a01ec189201a0894178804b028a157c03490b1248e42cc11b8139032206747ea90a5033605240a080571df2023c12f906d0436089c079806b0082429c85a83b9007604fca6c87b5007a10648288205206e0a0c18a413f84ca09cca7290508273403403490b102820514923855f05e2089484381911faa06740cd90a500ae3be404781a90f5a097c3f2841f20da169485a96650e8a26acace4069833606447ea900d044a3be404782a7215205c47ab813901f604fc0ce90a504be41b403490ad0f82556209fc2a7215206447ea8ef90296089409f819d21490a9e0a581450abe012c1dd84fa82e3012c9ba413f811e4034843813f058e014412f842104e641b4856817120a1051611280d880bb421c101805c81b30364859405d854e40da025c04b028a3d5c01b900d05e204ac177404b8096130485884cd21520e9c80684cf09560bc411285570a8201748599247277a24f2025c149028a3d5c26090b1099a42a41d3804b201a050425582f1044a06440ce819b0a823f548528ef91316017407d825f248e41b4113806b214e594485a803f0bc6177c2744145899e131c80682f11c360b4c219814485a7386c01c82d3206d0bc6067819b1df105160a282efa10e130485884cd21520e9c025900d028212ac112854100ba3e14923906d00d6473c10590b4844b528c11242cba24a14ca11bc3ad076a0e9c16590a7216a42a42008391085e08dc24a88cf08f1093e0708e1b048e08f41279037085a51e41b18265055e0a0485a84a706fe414485390a903721e9c9b893c885d7386c06e80db019e42b48368ef92a2a197c1fc823d085a09f4a3c42a7a10e386c0fe82070416414483682a721690b3e0c68ef8815b02b424a846b0b490b2e1d383ad21520d8485342b9878e119c01042b78d164e8a153d379005e0baa151c57314b90a8601494d2850b12ac03a427181da0082134c3610862100caa085bb037e10a4190422784360efc0798040842f0f149c3420f841e013a0b8c20f02e1084e10b817302fa3c8207bc1970ee5029607b8a3d01ee029434581e9042628a4924854d1459084e51580a5145223e48d4879310e6089c2a68212844f1ddc536421391fe1e5447c879314560294514887314ca5a0c29d8a3081ef02941f480f7005214ca07bca29014a03dc51586451476274451740f7904e0fa4345853908f24392052ca2901ee029498a86fb1466228451540f781ee02960528a3881ef029441383e90d1603dc23c8213000e438c54c8a2a81ef00a407b4213946224c427c90e281ef0294514821301ee151c5178a391462445c5154213945202942a980f7947228f43ce88fd11720e5451986550eea096a052c6f50cba1db405280d9805228c2052c65d14520f3c3338827014a28cc06c8a3d07da09c206cc55f0dea0fa43b78aa901b2172c2f58a35116628b42a5852a814b157c32e86f5145202943b78aa901b2172c30d8a2a814b197451483cf0cce209c51e80a51446084c111822701ee09a418c882084271d34322821281ef28f41e78645144603dc113827104d30f3c322885111720fc454a85db024502963a683cf0cce09c42e48345079e199c42d88b9014a09a450a427191fa09b627e8a1a8427084c5154111805e0e7a011c1110045098e15782292cdd08d6a1481b483b3078c04181d884671ba426e91f6845f002c7fc422b881e5a1210fc2430d390876121833e811330e4044892a842f3ed40bb8f2e8427160c1b787f10c3d029645c88510c8a0fc434a80a5053e4c0a0fcc9c703be2cca0f4c2f91475015615e8054806700cc1b54099a0824e148314019803202620f3c019045501a600c806883cb006418141e3803209c20efc01915e902b600c80ac83b700643d541d980321d2209dc0190275004600c80108397006423741c9803212820dbc0190829062e00c8ed082e30064512415b80320872094c01910c9035e00c8612810f00642d040798032256a038c01918c901be00c94f480db0064aa7406b803230c202dc019110d014e00c8bb0809f00645d5404d8032234a019c0191741008e00c803280430064043401b9f5a3e042b08faa8033008401181971222006c0db8075003201b4029804d009e01c433584fb17ca1d9c6b08a1d049639e44274023a652244400d81b700ea0064036806b00de01c4b4b805b1d96260a010c1b70d81006e2a093290ab21b0406b891100460084026804f0aae15340b681a1069204a403c89f3141e27a400d8972825324444e289cb12ce006c4e140798692008c010891102da19ac00c80d700f2))))) (q (q (q (ReplayFast.packedGroup 6 0xcc1488ff305f62ba2019d5150cbe0cd401f80450452031c0c68ed30a3e1c0c004809301c216d4191803302060ce402480410666201a024c18d083a157438b880e808b4abc14081c28083002438d819305ba1d0201fcdc10bf100f616b8f92806f41644498f9f05ea423201ac18d187d009e38d80e50e8100561798014802f1b54226401387922582002c005002601a48064013800a032c70d818d1df2034c06680d1215a3acc8368575002e004c9d680b68027004c27340178d3612e4009c3f90aa9001601b9087002e0014858803509ae004c92380451df2157c01e8f99004e3d5c07c8c8f0006061c0c784a31faa09548524037804e001401a9651002e42c426b8013215a0ec4923803d1f323d5c07c8037060201743fc8088806b00f47cc80271eae03e40988119000a42c401e8f99006a12bc85484ab002642b41d880271eae04c401b80471c361f0c877803f210e028c0fe8207041640dc828906d216a06f42dd88c5003e09248768279064100fe01e8f99008e009c7ab8037026200148588013215a0ec43e190ef006a12bc85484ab002e491c2af8c8f000608240fd8144806b0014858803d1f32009c7ab80f9006a13443de4035807a3e6401389891ead004e00b855f007a3e640138f5701f204c40328013201a066401a4013802e157c0258065002642a41dc8005216200f47cc80271eae03e409880f108f60fa401f84ab09b64a4c1cb90a706ba0dc441987c7023100fe00b855f00ca00f47cc80271eae348400b855f002642a41dc81870081004e02580170abe0014858803d1f32009c7ab80f90262011c1d384af00ca004c06c80f10092429c01f80f307d212da079c09b08f100fe00290b1007a3e6425783a7004e3d5c07c813109d24f3c01f83e90bbe58dc85a40d9804e3d5c01e8f9903323482032c447000a42c40138f572ca2127485984010596240a025c0451df20014858803d1f32009c7ab841f009610bc44d90a88097001485883a7085e42a2024c3bf00c9011600b8005008a42a4025804880cb07dc02e81530041012e00290b1007a3e6425780e7086e06342af8005004e3d5c01e8f99033242cc690965108022bc2022c0170abe00140138f57007a3e6422080450096063492380e7077211ec85984012ca23482025c0450882157c00290b1007a3e640138f5701f204c425584d729c2429c08b87c3107a012407383b910fe11ec1ae83e90e1101160028045009306349234045804e06640ca85750772010200bc01701b212ac022802710c600a403a4045800a005c25580d9004e01d40148575225a290200bc0d9000a42c401e8f99004e3d5c07c801728ce036400b8005216200f47cc80271eae03e485984eb00522a6200bc005216200f47cc80271eae03e4098806507620eb41da83a7215a429c85a90a90332077c8438017024e1f443e5881f0f7e2624271830a802f00f47cc8e1b05ea09a48284005807a3e640138f57026200142af8017201a012c022829d035501160028017004e00a443140178ae6001600b8005009242b40138f571faa011480680dd1a4d01167ea8005009242b40138f57008a290473b8f26808b3f5401e8f99004e3d5c07c8131022e524c3de922d0faa06340c78ef9214a023c022834b197d011606994d8802f061c0224013806e5532002c049215a135401e8f99004e3d5c009808507420f041dd83c9214e42a424d849f2166001446a94b9095612c427c80f3002e068c01e8f991c3238540e0818f0aca429417b8896802f0124013900d024a42d485490a7215a00f47cc80271eae04c401b8047022a41441419037040a005c49a4115806e011c0ff8dec800b42d4856803d1f32009c7ab8131006e1f2c3e787bf01e600142028209210e41b46478115024b16f43b340f381ba034c167900c80270124856803d1f32009c7ab80f9026200dc023804502aa297428184ab0e4604943e887cf103e03cc843801320a2083c00180df040e43bc1d29553215103ce01e8f99004e3d5c0988037008e013439d8003216a037c1d9845a811b0e941c64045811a3f540138045017b16f44314045809242b480680dd00890236024900d004e3d5c85680dd017902260c790a480833f540138f571c3601045204049804e02242be8048811356440cc4049a01a01a4022c03d1f32009c0228f56806b058408b4027804e00d480f90ac806b0224013808d1faa03cc06580ef01c603a40018ef91d6600d409f90b10762052420f842121524a4c85380490f964874a7b4049811202347ea80f30196009c077800301c63be40748eb3006a04fc85883b10292107c03f842121520e5c018803d1f3201f407e84a3009253646d8826503da4142024c02701e603a47598089011a3f5406580ef0006038c77c8035027e42c41d88149083e10848549293214e0fac03f839706ba262c3da87b31076487438480492a4e135c03a4149807a3e6407e93550f6a1f3441a94f3041207ec8548145a16a4504828413f804e03cc03f8089054503ce013814d274e42cc044802903810236ad980268113009c02480892152132c013814d1c360d3a044c03d01e60e1c36390b31692490405540498ade42ca013c145027e3f5402480272162403401e8f991c3642cc518924702723acc04684ab095e022485495a10e320b740048740811b31a43e5921d0266) (ReplayFast.packedGroup 6 0x1ba438384dd01a21d7c47688a30e4e174c52587e914a9037e027811a81b757f45194099810601ec27981e4810f0b543c6404f809e021c11b8a330c8e1bbc2ad8a290ab2154c51686af145d013e3298a23009e285411187230d160acc50d8a3d0e1e46f433988fd1202200c0d291e103c228d2027c45f0cfa0abc04c895d2c26067c3624025804a1cec18884f50afa013c35640d1816a2c8451140998cfa194c11488d90b6a098a046c1072bd100ee072803b21d1022e045807f0545022e2b9949e80d7564c12c85e5249e57041e382708077157c38d8051026e00ec0d189832776395c0d18051095602b400180db00d601ec07380ed1e163b1c418808b04be431c0cb87a91fc901ae1e381e4807700ec815855f00a21c6c0358557031a169404c83bd21be3c2c04690e4813303bc0f1406b80a204dc255800300d6077c87280df031a061c0c78f0b1fca431c1379109229101ae3918051095642640c780d3218d00ee02881210e3612ac3a2873d0d8e43d4815818d030e01ac09b804721d643547858fe500060ed401d80d101fa0824b22406b8abe323a028c19d00a21c6c7d7812b00121cf4874902b02820814067806b01da039c0018ec71e16022c1178c3f04be0262117c1911f5d081681590e90e4612ac4c190e501ba0ec443d419d83123eba067c00903c64ef43a0405180a23eba04cc19d218d01460288541187101460c490e90abe04ac4c1902b032206742ab819b099a05047f290c700ae3c2c86f808f074e08bc12f80030b4a43aca3f909900a21c944d54051819e01448e7826504e6081404c40118aa6153400842a58a36051214ecef71f2e428484e808d213d0776109825504d207743d141e9ab4e07a2060d5a701810a6ead385248113569c04440abab4e02aa148d5a7186d0a2ead38dfe8377569c0dd4285ab4e2bda141d5a7139d0a06ad3921684f3569c6684277ab4e304213ad5a7136909a6ad38b0e84bb569c5714255ab4e2ac2127d5a718a10926ad38cda846f569c51d4227ab4e3062112d5a719ad086ead38b6a8433569c62f4215ab4e2b6a109d5a717950846ad38c6e841f569c60f420bab4e14ca103d5a7185907fead38ade83fb569c62341fbab4e14ba046c4af011901a6ad3806883ef08f44e3408d811a339426241f5ab4e2f720f7d5a717f507b6ad38b5d067a2fb208bc4570bb21a4207dc0fb11ea045a0ecc46b0ab902c6383857b25a646c40588a57111229f433f84b2827704ec76941cf89ae15920decc4909ae314a0dbc2c9022506c626c8bee804300840db821512fd06b636b873305c906ae9b185b48217052c08541a996b22a8c1a58afc834b0d2c15e82230f2e205413b918305fa0bfc06882070551049e3858126830319f42eb417d8e2202c2091c6430eba23c43ca88ef1172113c09196a5261e159c10483b509be5aa20b8c3c701e200820b0c2c10386073c17182110bb905765e78bbd13a22f820adc3d30716214ca1241538c6207bca6f825c829300a4575414580120b24182413f92f24f9c1a88aec827b03c42db83e12c6d04ee3b284091115017602e85c2826b03a4294413382521ab2098c0d1054a1ee4a6c412f8de24ab43869249025e23e4566879302fa4c22097c86b10de43cc47692a481a7081c18640b380121d0c38c8e92814b197c145406d843201b203cc0a5144d01ce328841680a700a425440258a8a00a409781b3025e054c22f80250a8204a402984b9016619dc015839f0aea1ab402682470796010c1c14053825e062409781530252151c2a081ad0266014c0c6818f00e644bc1318a5e80e704d40978153043601e402683a1026201ccaf485f91eb63bfc85e90c520b2430475b813d01a607fc5464133825e054c09481330d5904d60238d96826304c4097c12f08ee04ce23a813a8263053c22f80250a82057437c811f06224fcc45b802f00f20e0c356804d079615141cf4053904a084438c8053019501ce33e89f500e604a2093c5cd1185046622f82e881430d3415e870f014104568088f79095e403a081c717070903ce0408083119226ca06cc49306d103363678b30819700240ec40c78ea216b205cc7550b2902de4158ad88147084c44640178d9a005a044c02904e901a6014953e80cb151c0b1405d8dba07d2025c74f064901262968528808b162c7024041a18e0a6c84c403f87a22b2201ec1130d9e1b5c0ad873e806f224c01b40399fb605dc7ae40359d7206047ae40338336067caf4818d0e0600d4019800b1dbe002416b8026806b067caf48703031a00d43aa87571c4626642fc4035833e00d4019841d2bd21c0c0058723031a092c12195150cbe10f4a3c8265007e00e47b98f7f1f1605bc0d381a51e2e359401e4039806a00cc12195150cbe10f4a3c8265033e038420e95e90e06002c0c6824b04a200e416b813b1e8a0b6c02082011f7a3fb40b78f3a80830e84023902b0266126201cc0350066090ca8a865f087a51e40cf841d2bd21c0c0058723031a092c1288d0100723f1c68b9066807300d4019824b04a234041328243007204d46608d65034e3ee201cc04704ca545480190350266069c01c80b92286412c1d08291076e0cfc1fe915709e2424201fc0350066092c0cf90131f3e28848398133034e0b5c6b2908c806739d401a819f066a06340cd8fb92026402c7bf831b007e)) (q (ReplayFast.packedGroup 6 0x152039c07300a9014e0298054826704cc02a42a38b4e015208cc11900a903ce34580f2852b0a5402a40cb8196015211ac23500a907a634581e8853f0ca402a406380c601520f5c1eb00a906060c080548137026c02a429191b20152000c00100a90a3e2db805485130fdc02a4279851e0152033c06700a902e605c805484e734f402a41498d160522138c4a900a909be215805484d7271c02a41cd839a0152133c94900a9098e3458b4e84c31a2c2f4425f9522015212ec6a900a9096e2bc805481eb03d402a425384ce0152124c60100a908ce345860883b7076c02a422f87c601520e5c1cb00a9089634582908393072402a4223ab9a015210cc54900a908568878054841f1a2c9da420991220152021c04300a904a60948054840f27d402a420591ba01520ffc46d00a90796232805483c7118402a41e1aba201520efc45100a906a6acc8054834b1a2c9bf40a18d1602820ced23900a9066e3c0805482fb209402a416f88be01520b3d1fd00a905968ad805482bb17bc02a415b8d4601520a9c69900a9050633e8054827319ec02a41378cf20152095c67700a9049e32980548247194402a41218bfa015208dc5fb00a9041e345848082070abc02a40ff88e6015207ec46900a903ee355805481df1a9402a40e78d5a0152032c06502d6002c19a40118a76004206fc641024d019e3aa806681b7074c07f40178db6005a06cc02902710286014920e813f0f9406c408586922a3a033c6510b6101565ec806717ee021402a820f0de2308446d8b0a810b156c0338055062e083c378874b17ee2f1c58584a5090e1ddc15e8889235e4b744788c15096a57d4606406780aa0c5c1078553184228dc0b280a116150156107805500ce30840428bf70aa215345e38be9025e28da042c20f00ce0aac610406790ee2d9a02acc0303a628da027c04f0f0215645f4804f0ab21c5c3c486850aa61e8c321815c809f036c04f804f00ce156438b969123e2297c04280df03c2418482d84df09ae12bc1a58f8926ea06440c4819b1e7e3f047fa8eeb02de015206fc09f010a0e2c38b87890d0a2bf2042c0db0e2e5a448f88a5f01ce027c02780670ab21e2434280df010a417486e81e109ae2c5a042c7172d22019c2ac87890d0a1e0404240df889e037c2e585cd02062c1c0f0853e81cf036c38b969123e2297c04f804f00ce15643c486850f0202145e3838b21ba417426b81e1165102168f894eb073e0e740188085272e07c400640db8e2e154c2ac87890d0a025c26a809f0f022f1c0be8bf6813f013c38b87890d0a1e048f88227182a2f143f48bd6809f151c8f8804f044a1e0466a86430e2e1e243428c5b17a627442a98cb6809f019c2ac87170f121a1433096910f0247c42a3809f0492086404b838b009e42ec07385cb11c222c48c2885d118e03bc349860f084e09cc06d40ef8d0a1884135826f20ba3c146e0815281cf438408185cd04f1013e2ac87810a8e092404b87170f121a14310969123e253ac1cf839d275e00c402787452bba09e42e686e681b7575482e409f80ce156438b87890d0a198431896910f0247c42a3809f218e036c2e580e70716437ca75839f04a63c2c018874504e6577483140dba1d64ebc86f838b18ba190c06d88ab230a1e4c46392b50ec61a4c62c833b053e4f1a04fc5590e2e1e2434287810a8e2f4c04f85cb01ce03bc07d84d502fa154c65c40fb8e2e4eea077c5470f021c5c3c486850ab22f4c04f80e70b961bc424280970c861734081940f0aa632d2073c5cb18ba025c2e6810318b1027e37880670e2e1e2434287810a8e1d5404f8c5d2d3e23bc8f280dba05e2c7204fc6f10e96238413088ab0f264ad404f969f057632e466785110b31019e2ac87170f121a14b4891f10a8e036c04b8067042a2b5c55d864301ce23844558793250e2f4a073c5cb0b9a040c56a40678ab2036c04b87172d2247c403380e701be172c2e6810303fe1fa456040e784ba1fa456140df889e0a2430888e080cf1c5cb4895e90ab2036c04b87890d0a47c43aa800900ce1d040d4858924c242ea06dc7172d221e0455640d1938e19dc14740c7a1463d6c0bb8fd881631154227820681531cec054408f867a028203cc11307920332032c55f0a6a107202ec14700b9015604780fa809f17dc1bc8d28809728b411b8167046e012c51e870d009e285451184e511f21e4c02a86b325b101560278a151446012c51e870d09ca23ec515848500a9013e02582370956013c1764055818e286a027c065146201e402a804f147101e60258a3d046e1d5c51b80792d0a1a241f0836b0cb223e45138a330f262182032c0650a6e01e651b804b147a28a403c924911fa47948a38a3510f2202406d4065809e012c12d4055846e11b41148a27058a08cc514404b9446015438b9581142a088c06f855b046e28dc51486430cd201948f88553146a28bc2c2804a80cb288c50d82bd069212ac06f8a37012e156c514890d121e015438b9581142a08dc0048ce70e7a0c042e592df146a17ac51980650dde048a02ac0df046e288c058834906b228dc51c8a1b142a190c37480d100a902c606f855b0956151c51880e7183a293426e8553016229a2073c2370a8e28c48f8855b1446190c77680e7149e29fc22785850aa629ac0ad87f5063e012a073c2370c86151c51891f10ab6) (q (ReplayFast.packedGroup 6 0x24e4523897c8083260c0568195078e065c49c8109018500d67c38399077a1d0a00bd4e9169a1d5c19c401390da02dc725400d806a004c00694912bd500360028013006a02c4006817f02e6004c01a82cd029e1be414180410126005c1828d9512fa346a049c75705b90106332817306021c8c380871b0e321ccc39881c126ea07b40c181570876069cb42828b11fa23ec47c88b9102243f43c980bb043609d413482850502089c13b82bd05fa037c08b8986801b004c01a82d9001a3fbc02087170e361c64399873105064dd40f69029087640b47c084ad01260cf46fe4093843609a415e82270662164413b40419b6a0b72009c013001a01045a6902a8083004c05e800526520a0c2a681c103da5a1447f8795039e07d419e81aa802702f40029329050600d405f8013016a09a2009c0bd000a05cc9948009006a528c006854d00823fe41188fcd1eea0bcc17a85511fb63f040a4835b04fe024c45a8151223e004a020c1970082065452340bf82e602fc1f381ed01324dec08340bf856a07ba05ec035015f002438b87550326339a006c0bd015e00d40a681b501c6459ca51818f007e0a4c0068a82817b00d40a693ad135e01bc8b380bc815f4eb401a814d135e01bc8b380af017b0b6412c40b18eaa1c5c16e40af806a053437c809301161c6c1fd80ab1cad024e08987410e8a0fbc1714035815e02340498005275a26bc05881b522ce01bc07185530506063c0bd80348163055418985ce815f02f40498ed304163b4c00f813a8127024c0c38b4d1481024e5a68862811f154c5a6407f833204944c1407b86820152018c0b10449007e01591330056145401c804b07b6154c3ab844700e601ecaf5835b0cbe007c2a68551083a09ec8a3872f089e22d478e808f02e600c203dc553088e00e401580730a2a012c00f84bf0e321ccc44c807b29d2528c01681f100ea00fc2a88e0880f71ccc36b804b035a3a145f2401f8012144428a804b07b61d5c0c9830517ca1d9c16480cd081a02bc0228007003e083a039c1230eae0f6c03d807307fe15342a8911f00fe024c523818106b5024e00494a3035a042a03fc12300960f6c3ab826704fa0a1c2a78b1280e701ec09187570a2a0f6c039818126520d6a039c0e50246012c1ed8757049601cc1e0854f014e263c0a58a4704fa16bc2fc407b824614443ab80090a2a012c10a80e701f60d0c3978141057e064c2fc835b0146263c07294790216291a018cbcd04262eec276850c8057154c02580390a2a15342a881c1017e01fc288875701260cec0f087010e3200c4015844f037a40a2018c7230096111c50e80dd0ac22694a5182d705be40fc84b90dd08a6080c1d28e508057154c02580390a2a15342a881c1017e1d5c288809303c21c640db844700562f9474287310496039a015c12307b6111ca5182d705be1d14021811b0242031420b8381005600bc018811f03e201ec0f587570192291c068832b0511034614b8f24818b0a5c3a283db0eae111c0fb82530512297ca3c8f248127111c2a681c1007214544cb85530096154405f807f248e08c43b38173081a528c04983ff03ee094c0f685f906b60452049c447132e491c0b98231089e49ec411808f01260384ae580c8817f111c029800b000a113c4cb80bf02e640a203fc5510a9a144428a80390eae111c03f4083823e0fec38c811080ff002402580c500fe020c1de873d0e320e7c017811f17ca1d9c125836702650316004804b073a1c643a081e105ba1d9a032c2530392097202ac1e306b500e62a681c10aa6154401c844f009607040d19329011e07a4b428c4905064af410840398312063c2a88511031a061c0bc854d275a29744d783db0aa61d5c223812300ca039c02a826b04be4ebc06293310096154c3ab84470bf200e414e81e1036e1cc41738251065d0316025800b055a0a9a032c18f030e4eb452e804b03821d5c64781cd00ca002c00282e1154e034412380c500690736089874505ce08e4144417987b64f34017802d031e05340da80e30aa226bc9d6806f22ce012c0048757078656cc2a681c10aa6111c0bc871903e2073403980e7041254e20e6c293089e00345de821304562afa0bcc04b00160014b3981cd046605e20f4c8f911fe1e4c3ca8565039e07f452c8b70811f2dcc1278b19011e314a0dec1fd0fda239c87991c90379078600481b7060905e645a81791fcd012e11b828d145a0a3402585af051a012c116826d0eb207a41578a29045e07841e68a150ce64a1451742af84da195c517428d851a1534517428d84da0a34136870f14350ab6b39820a84db09b451e8559009509b643b8a3c83d307a4994804a83d309b42ac81e8851b4a84515426d846e152c51e864304da23e43c99287145507a62ab81e8837f0a340df8ce883fb07f426b824e8557079445e8320855304dc38b8518843b00e4002413f9f36415477d906f15964222084d62f08d60ab49b940c5920a2a6409f80c480fb01ec03e8109057254b2084c36122d210c4acf95e10211083e04f8018840f1cbc0c941ff8d921b443a04107969a3f92061c20f020e030c49c41ab96b623dc5ae413d9da61f4c10e825703550346114829103fe04f4103405581a20152035c06b00a90096012805481b7036c02a4021804201520fbc1f700a904f609e8054854f181402a41f983f2) (ReplayFast.packedGroup 6 0x8148da8721054604fc02185f905be0cd2003c20b000b0014003814d01d2074c0da400783a600140018007001a4dd40088033034200542ae811900060034003803326ea001400881a1002a157409c809b0496049c994824306b6099400d85b5002d006e0018d8f1bd604c469b40178006088a00ac0150eae441c36a84c305ba55ea00ac757000a000c04d81272652090c1ad81410b6a0a42008c00304e10036001827100061c6c0b7809907f5001e001800504e21c5c00181370eaa02e40018123000e03fc07580fa800f000c0c980ca800b30fc0e98005029a459c0018dd3049208d2002cc3f03a6053400280330006036c04d811f05ae06240048003005e041400385570e360394158896302ba00d2003c2d705be000c0c7819b029a459c004855d011604e470093ad1ba611141cd950302ba1d0a002c14d000614ec8b3809b05be3804ab9400383a6000c0058007031e003443b8003002203040024011800a00342ad801104d200340038003268626bc0b0818923e207c401f4011801a21dc19e8b59000630e422588f10f2a001c0d1844f0acd001e00a80030016001c002800d10ee15642a980c1012e07b403f84dd2052264c0b988cd12fa265a006c003001600149948283018212ec14d4007a652000c005801700220034003897d10c5005e0038003001604b200ac00318710036001801c800f3fe40058003800e070400b86d50db6002400a800d004e082c01882d705aa1624001965d276203c43d880391699000e5f2840d0812092c1b38d6100061cec22c8a1d1182265c00d8fef20523cdcb0a8047040219b2018c015002e001c3718b1f2af60f2426182e714ba016c5f240278dc6009c58f957b09863b7c35c806d05cd009e16b8edf2cba1ae2003c0170012003400380ab004e02643b482d7062200ea00bc04f0012005c38d83050c720034018820b00824eb402b8027009a021a020c04f0012005c38d8305002a003401382d7142100c60278009002e1c6c72b8304802f014400b803126ea05348b3800d05ae005402c403180120034020801700a20b5c04587410e321d140a6916726ea070419d872300f24ebc001807700de00c42ae406fa1c6063c037403182f2098401881d5035d01de15b817080df436c7d590bf212612bc069401780a2003416b800900de005c03b80798aa22d3200bc6d1002e07fa03bc07700de010400681c100a20b5c9ba82df009e002400a8723060a1c6403e80790aba1044206801f2782434c7fe8fab204e424c81e80f3008e069c10180831ca20e8c86d407d85ae0b7c2008407056e4f0403e80d50e8901f61e38bac80f3157400f880c80ef082c037c041001a07040289375002a30fc03783410486095c125835b1cae01dc03c815f2aa901e64c182071f0501de88381d880df00cc0d0405180a201bc00a8be480df0144027801500de509c2be84970d7227341a1406f801a0144027801500de0b541898c8f0d7206d407884970b0e082c31c878c80df013c17380090e8a1d043ed871903ae4eb45d64051809e0034325804f00120054028805b05ce1ccc508830480b70944006405180a2036400a8ede80a30054006805104960d9a028c04f038200344c18b4d0eae161c742404f801a0b4436b86dd002a07840278edf273e1ae2027c00d05921b7436b81e100f20b4400a805117ca02846b08b4d003e013a028c009001a0b24013807914b9013e2a88ba88083023c02793ad0ab6098c006875500a2197c10f804106420f641ee807100ae016c7009167191e0534173405b83ae029202bc9af275a01bc0a6864a80a3010402787170eaa00241e1800d0eaa013c028804f275a156c13180151195014612b8134809f00340b18aa90eaa0054020808f015a04f44c140418f0e013a00ac041001a01a402881872c96005439980570eae0a9202bc0091cae0d041aa4015808201a40cb81910e463db47d790c7213203e400a4051830e01dc00681b700d201440e0866500820cec4c1964b0322065c0ca824b10b206940768251112a015c1a0800307d2597c06782e71a861c04398877906ee23e414087930fd901460048041001a1c6c003805f0132009c39e8311169a00ee255872300763db402890e917a603e4275965f074e0ec402d90df00fa439203bc0770ab2003403b95bd0c86001c38d833b00121cf42e587ed11de22e460496a52b6d01de04895bd01221c5c43b8009001a2aa40ac855b02c601dc1098255050a20a48f288b903ba1cf411385cb0bd60a2cb52409180ea02440068aa9009e0d2438b88770c860cec3b188e7223223bc45c81590ab602bc57e92d116b102be0048643253e5a92048c0750c86003419d876311ce44648e1815916222fbca228bfd015e05ac321833b0ec6239c8e18bef288a2ff43ab8b11223223bc45c885b16da02444548ab30442185c30e80b107c21a24291885681632f3422796a50846172c1c3838f036102be0ac833b06920cb49688b6c80830034020832d2bd10106a88800d05ae1c8c00482df008202bc21c85f929461d043a290c3211e40e438c81432baa00fc82d81b9038d02be00680ad85ae02ba020c00d008201de34387170eaa08a4004855306b20654290824d0531010600682d70012544401394a30e8a07fc0c38195020207040208077015a0934291827b0d12291c2ae40ad832e)))) (q (q (ReplayFast.packedGroup 5 0xc00581df002226bc9d68017024e00142a681e507b604ac0f9839d0386004c967809f036a051c0c685112ade003a009c011011a005c2a985f906b60034005801f000a103420081d0801f01c4011400d802600340058011011a005c003800300ce0d6c597400d800a2904002824b0d71002e008800f0416006c0088003003a0034005401d8022023400b800506b6171a00dc01100060014074939f2762036c04d81130c95005e00880070006050400b4015802a18b400880070006005e081818d031e0a6200ac7550dba1d6400880050bf20d6c6a58d8502ee05d4706864b1a11004600182710036005400295eb0022154c5a68ed304961f4a008c005000609cc00885f90496028a00ac00304e2006c0b78127000e001413780152bd617e41ad80a31442005c02f8b4c8037000c0b780050282018c09e8290802f01d4001816f002a57ac0048005002217e41ad94790342288406c800302de039c030872f0215005600380050006154c09b8219027a09e40fd400d826e1c5c5a24007801a18ec3188639000a000c14f81e3000e090c3e98029011e0046002835b0bf2263a003c0030c7618c400680070c7200143b2823d04820114189806a801b001c002863b0c6218e4314800d00220054647803d05c90056001826b03f215f42e74011800618ec3188639047e08ec13581f90afa06dc173400d8006059401285730399001e31d86310c720014001800d000e004499481e30bf2151c2a99343135e1564022877f002a01745a68729006e030405a81ba802b151c0054013800a1ae2008c00d000e18ec31c80032652078c2fc854704e10036001800d031e09c2006c5470c7618e4001932900a9001e002821d0016001401480c7144218ec31886390c5206cc02486b8800b001401480050006001c0298089001a1d5c2a8854d26ea00540a782d7059a0c4404981c50136072c399802b052a00440094015800a082c006854d0006154c002800700a600540a8821700e50056006854d26ea001428985510eae000c003805301120054090815d275e005c200828f03960dec08e81e6802f007c00181230a9a01d428985530eae005c0a98185013a004c03d8a46802f000c029812102ba006c00b859e8037000c0f9825b1405005e2a685510006154c0cf80171b9e06fc12981f2802f2bf41348aff162204bc5804015800a000c003874500a50046001855304a60cdca3c835b148d00365a68004800f0014044814d22ce001c6e99343169a000c3ab81c501cd001e0039499031e06340c48005169a374c4d793ad0006048c0a69167001200143ab85530a9a0f6c00f8417279a0f0c017802d0702) (ReplayFast.packedGroup 4 0x291c001898303b621640094011801e001400181970335002e007800b0022044c00b4011800a06540058011002a01d400e801b000e003c0018085003e04a401180ed00c1008e0028003244e03d4150401f80161d14007401d832e001200dc00f0006006c090820d2c560b9a00dc00f00063a4c0ae80b2802b0024007871b0e81002e0028187001600140038015012a3a149c686d70dc601c406b920b014d005600a85e7000900560028003032e0654009d22702ce17e2005c0050016004c0c38c3a80270b9416186e3000e001404a960f0316147490594cc800f074c0018127002a001c08185f904e6003c1898009000a004c0a9816f003605540a8872f002e148437180d7008a148c264401b8006049c00780070026001404c815b002a040c2fc83130226005c0a6807500d203da009c00f0626004c3a2401785ce09141724013800e003c1898151019a3a6459c40078006049c00a800f06260204004800503a6004c0be815d02561c643bf81a90e8605540a88017169a04340038520802f1d5c1554015801e002400280030551004e0078313010200140018197032a06440b385f903e601a4491400f801e00460c38004801f000c0e98270801b00145a694911875002e0348004800f0b946d68d551d0a3452002c1d3001a2d340068007002a)) (q (ReplayFast.packedGroup 3 0x560078009000a000c290873101dd0036001816f001d0006007800302de00440e98005032e065400181670bf2049c00582c9001a004c4848187000e003c00a871b00ea1574030819d000203f40104015802200140cb81950006059c2fc8013030e00241aa8069244d0036009801103a6002c0078009000a000c399816f021e05b400680e500021572006c0050026000c007801103a6002c0b780090e660d540c3800c802700440e98005032206540cb8187001e002c188800700061d5c0b4851b148e147400987330152051400c88bf0136482c2fc81cb00c9004e0e980110a9a01d4005800f000a061c0cb8191032a) (q (ReplayFast.packedGroup 1 0x4ca400280010202001c08f4001801e00440e9800b0622001c00480050006061c0cb80130002026c09181cb001a00540a081390bf21574264871b06a9) (ReplayFast.packedGroup 0 0x96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33097 : (runProg 6 (evenMask 217) (s33097,get4 s33097 0) p33097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h90 h91 h96 h106 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33097 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,Z7439,(R u1 Z4 1)⟩,⟨(R u4 Z982 4),Z4683,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1961,(R (R Z5633 u32 32) u96 96),Z1961,Z1961⟩,⟨Z2714,Z6514,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z171 68),Z3727,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1161,(R Z4898 u78 78),Z1161,Z1161⟩,⟨Z2081,(R Z5770 u106 106),Z2081,Z2081⟩,⟨(R u117 Z2844 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3886,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1394,Z1394⟩,⟨Z2293,Z5982,Z2293,Z2293⟩,⟨Z2999,(R (R Z7008 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z669,(R (R (R Z4429 u32 32) u96 96) u106 106),Z669,Z669⟩,⟨(R Z1762 u106 106),(R Z5543 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2507,Z6250,Z2507,Z2507⟩,⟨(R Z3237 u47 47),(R (R Z7201 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3587,Z7469,(R u65 Z24 65)⟩,⟨Z1023,(R (R Z4812 u78 78) u91 91),Z1023,Z1023⟩,⟨Z1984,(R (R Z5649 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2737 117),(R Z6586 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3776,Z7736,(R u65 Z219 65)⟩,⟨Z1189,(R (R Z5235 u32 32) u96 96),Z1189,Z1189⟩,⟨(R Z2157 u46 46),Z5794,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2901,(R (R Z6817 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z493,(R Z4032 u78 78),Z493,Z493⟩,⟨Z1469,(R Z5461 u91 91),Z1469,Z1469⟩,⟨Z2376,Z6038,Z2376,Z2376⟩,⟨(R Z3050 u91 91),Z7059,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4450 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1818,Z5582,Z1818,Z1818⟩,⟨Z2607,Z6314,Z2607,Z2607⟩,⟨Z3355,(R (R Z7264 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3641,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1108 86),(R Z4842 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u111 Z2021 111),(R Z5708 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2754 53),(R (R Z6669 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3823,(R Z7787 u46 46),(R Z307 u15 15)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5271 u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u111 Z2222 111),Z5825,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2927 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4250,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5492 u91 91),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6110,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R Z3101 u128 128),Z7109,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4520,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),(R (R Z5601 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2659,(R Z6386 u46 46),Z2659,Z2659⟩,⟨Z3415,(R (R Z7331 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3690,(R (R Z7626 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u86 Z1127 86),(R Z4872 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2056,Z5737,Z2056,Z2056⟩,⟨Z2806,Z6719,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),Z3861,(R (R Z7832 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u90 Z1335 90),Z5302,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2254,Z5852,Z2254,Z2254⟩,⟨(R u121 Z2943 121),Z6940,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4369 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1689 65),(R (R Z5514 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6178,Z2472,Z2472⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7154 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z935,Z4611,Z935,Z935⟩,⟨(R u117 Z1911 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2689,(R (R Z6448 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3469,(R Z7388 u46 46),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,Z7447,(R u1 Z9 1)⟩,⟨(R u4 Z989 4),Z4704,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1965,(R (R Z5637 u32 32) u96 96),Z1965,Z1965⟩,⟨Z2718,(R (R Z6532 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨Z175,Z3737,Z7699,Z175⟩,⟨Z1165,(R Z5215 u91 91),Z1165,Z1165⟩,⟨(R u57 Z2091 57),(R Z5775 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2848 117),Z6770,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3990 u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1417 u26 26) u32 32),(R (R (R Z5438 u32 32) u91 91) u96 96),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5996,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u57 Z3003 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4434 u32 32) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1770,Z5553,Z1770,Z1770⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6270,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3259 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R (R Z7482 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2004,Z5654,Z2004,Z2004⟩,⟨(R u117 Z2741 117),Z6602,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z250,Z3784,(R (R Z7753 u64 64) u128 128),Z250⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5240 u32 32) u96 96),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2162 u46 46),Z5801,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2908,Z6830,Z2908,Z2908⟩⟩,⟨⟨(R Z518 u15 15),(R Z4048 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1473,(R (R Z5469 u91 91) u106 106),Z1473,Z1473⟩,⟨(R Z2395 u106 106),Z6054,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4456 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1828 4),(R (R Z5587 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,Z6330,Z2613,Z2613⟩,⟨Z3373,(R (R Z7277 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3647,Z7582,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1115 86),(R Z4853 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2032,(R Z5716 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2759 53),Z6682,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z330,Z3829,(R (R Z7796 u64 64) u128 128),Z330⟩,⟨(R u90 Z1315 90),Z5278,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2230,Z5836,Z2230,Z2230⟩,⟨(R u121 Z2931 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1553,(R Z5500 u91 91),Z1553,Z1553⟩,⟨(R u111 Z2438 111),Z6134,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3105,Z7119,Z3105,Z3105⟩⟩,⟨⟨(R Z887 u22 22),Z4536,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1864 68),(R (R Z5605 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,Z6402,Z2665,Z2665⟩,⟨Z3422,(R (R Z7342 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3696,(R (R Z7642 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1132,(R Z4879 u78 78),Z1132,Z1132⟩,⟨Z2062,Z5748,Z2062,Z2062⟩,⟨(R u53 Z2810 53),Z6732,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u90 Z1339 90),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2266,Z5861,Z2266,Z2266⟩,⟨(R u57 Z2947 57),(R Z6967 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4382 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1706,(R (R Z5518 u32 32) u96 96),Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),Z6200,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3203,(R Z7163 u46 46),Z3203,Z3203⟩⟩,⟨⟨Z942,Z4636,Z942,Z942⟩,⟨Z1924,(R (R Z5621 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2693,(R Z6478 u46 46),Z2693,Z2693⟩,⟨Z3473,Z7399,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,Z7456,(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z4726,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1970,(R (R Z5641 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u53 Z2725 53),(R Z6556 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3756,(R Z7719 u46 46),(R u1 Z193 1)⟩,⟨Z1174,(R (R Z5222 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u121 Z2123 121),(R Z5780 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),(R (R Z6778 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z4000 u32 32) u78 78) u96 96),Z436,Z436⟩,⟨(R u90 Z1435 90),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u111 Z2322 111),Z6010,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u57 Z3013 57),Z7042,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4438 u32 32) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1789,Z5562,Z1789,Z1789⟩,⟨Z2575,Z6286,Z2575,Z2575⟩,⟨Z3327,Z7243,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3603,(R Z7508 u46 46),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2009,Z5675,Z2009,Z2009⟩,⟨(R u117 Z2745 117),Z6634,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u86 Z270 86),Z3791,(R (R Z7762 u64 64) u128 128),(R u86 Z270 86)⟩,⟨Z1215,(R (R Z5245 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2209,Z5815,Z2209,Z2209⟩,⟨(R u57 Z2914 57),(R Z6844 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4202 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1479,(R Z5476 u91 91),Z1479,Z1479⟩,⟨(R (R Z2399 u78 78) u106 106),Z6078,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3087,Z7076,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4461 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1836 4),(R (R Z5592 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,(R (R Z6345 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3382,(R (R Z7292 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3675,(R (R Z7596 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1119 86),(R (R Z4859 u78 78) u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2040,Z5723,Z2040,Z2040⟩,⟨(R u117 Z2782 117),(R Z6694 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3837,Z7806,(R u4 Z340 4)⟩,⟨(R u90 Z1320 90),Z5290,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2235,Z5841,Z2235,Z2235⟩,⟨(R u121 Z2935 121),Z6904,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4330 u91 91) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1571,(R Z5506 u91 91),Z1571,Z1571⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6150,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7128,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u86 Z897 86),(R Z4578 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1879 53),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2670,Z6416,Z2670,Z2670⟩,⟨Z3428,Z7356,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3712,Z7655,(R u68 Z163 68)⟩,⟨Z1141,(R Z4884 u78 78),Z1141,Z1141⟩,⟨Z2070,(R Z5753 u106 106),Z2070,Z2070⟩,⟨(R u53 Z2820 53),Z6738,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3878,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1346,(R Z5423 u91 91),Z1346,Z1346⟩,⟨Z2276,Z5867,Z2276,Z2276⟩,⟨(R u57 Z2952 57),(R Z6978 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z654,Z4400,Z654,Z654⟩,⟨Z1734,(R Z5532 u106 106),Z1734,Z1734⟩,⟨(R u111 Z2485 111),(R Z6218 u46 46),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R Z3207 u128 128),Z7179,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z967 u91 91),Z4656,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1948 u46 46),(R (R Z5625 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2701,(R (R Z6490 u64 64) u128 128),Z2701,Z2701⟩,⟨Z3491,Z7418,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,Z7462,(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R Z4781 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,(R (R Z5645 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u53 Z2731 53),(R (R Z6567 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3761,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1179,Z5229,Z1179,Z1179⟩,⟨Z2138,(R Z5786 u106 106),Z2138,Z2138⟩,⟨Z2892,Z6787,Z2892,Z2892⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4012 u78 78) u106 106),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1449,(R Z5455 u91 91),Z1449,Z1449⟩,⟨Z2330,(R (R Z6026 u64 64) u128 128),Z2330,Z2330⟩,⟨(R u121 Z3027 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4445 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,Z5570,Z1814,Z1814⟩,⟨Z2583,Z6298,Z2583,Z2583⟩,⟨Z3341,(R (R Z7256 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3633,(R (R Z7538 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1103 86),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2013,Z5692,Z2013,Z2013⟩,⟨(R u117 Z2750 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3800,(R Z7778 u46 46),(R Z302 u15 15)⟩,⟨(R Z1233 u96 96),Z5259,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2215 u47 47),Z5819,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2920 57),(R (R Z6855 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4220,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R Z5484 u91 91),Z1499,Z1499⟩,⟨(R u111 Z2430 111),Z6094,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3094,Z7087,Z3094,Z3094⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4465 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2648,Z6354,Z2648,Z2648⟩,⟨Z3388,(R Z7303 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3683,(R Z7601 u46 46),(R u4 Z146 4)⟩,⟨(R u86 Z1123 86),(R (R Z4865 u78 78) u106 106),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2050,Z5732,Z2050,Z2050⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6710 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3854,Z7821,(R u4 Z347 4)⟩,⟨(R u90 Z1328 90),Z5294,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2245,Z5846,Z2245,Z2245⟩,⟨(R u121 Z2939 121),Z6919,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z599,(R Z4359 u91 91),Z599,Z599⟩,⟨(R u79 Z1599 79),(R (R Z5510 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R (R Z6166 u64 64) u128 128),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7139,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z917,Z4599,Z917,Z917⟩,⟨(R u117 Z1903 117),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,Z6430,Z2678,Z2678⟩,⟨Z3445,(R Z7366 u46 46),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3719,(R (R Z7672 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1156,(R Z4890 u78 78),Z1156,Z1156⟩,⟨Z2077,(R Z5762 u106 106),Z2077,Z2077⟩,⟨(R u117 Z2834 117),(R Z6744 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z5429 u91 91),Z1355,Z1355⟩,⟨(R Z2289 u106 106),Z5966,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u90 Z2976 90) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨Z660,(R (R Z4421 u32 32) u96 96),Z660,Z660⟩,⟨Z1741,Z5538,Z1741,Z1741⟩,⟨Z2493,Z6234,Z2493,Z2493⟩,⟨(R (R Z3232 u47 47) u64 64),Z7193,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z973 4),Z4674,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,(R (R Z5629 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2707,Z6498,Z2707,Z2707⟩,⟨Z3500,Z7428,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R Z7440 u46 46),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),Z4690,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1962,(R (R Z5634 u32 32) u96 96),Z1962,Z1962⟩,⟨Z2715,(R Z6518 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z172 68),Z3729,(R (R Z7687 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1162,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1162,Z1162⟩,⟨Z2082,(R Z5772 u106 106),Z2082,Z2082⟩,⟨(R u117 Z2845 117),Z6764,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3922 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1403,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1403,Z1403⟩,⟨(R Z2294 u106 106),Z5986,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1763 u106 106),(R Z5544 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6254,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u111 Z3254 111),Z7220,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7473 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1998 u47 47),(R (R Z5650 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2738 117),(R Z6588 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3778,(R Z7737 u46 46),Z225⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5236 u32 32) u96 96),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2158 u46 46),Z5797,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2904,Z6820,Z2904,Z2904⟩⟩,⟨⟨(R Z514 u15 15),(R Z4039 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1470,(R Z5462 u91 91),Z1470,Z1470⟩,⟨Z2377,Z6042,Z2377,Z2377⟩,⟨Z3052,Z7062,Z3052,Z3052⟩⟩,⟨⟨Z758,(R (R Z4452 u32 32) u96 96),Z758,Z758⟩,⟨(R u4 Z1822 4),Z5583,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2608,Z6318,Z2608,Z2608⟩,⟨Z3357,(R (R Z7271 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3642,(R (R Z7566 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1110 86),(R Z4845 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u111 Z2023 111),(R Z5709 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2755 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3826,(R (R Z7790 u64 64) u128 128),(R u79 Z315 79)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5272 u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2224,Z5829,Z2224,Z2224⟩,⟨(R u57 Z2928 57),(R Z6874 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4252,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u90 Z1533 90),(R Z5493 u91 91),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u111 Z2435 111),Z6118,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3102,Z7112,Z3102,Z3102⟩⟩,⟨⟨Z859,Z4524,Z859,Z859⟩,⟨(R u68 Z1860 68),(R (R Z5602 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2660,Z6394,Z2660,Z2660⟩,⟨Z3417,Z7334,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3691,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u86 Z1128 86),(R Z4873 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2058,Z5740,Z2058,Z2058⟩,⟨(R u53 Z2807 53),Z6722,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R (R Z7836 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u90 Z1336 90),Z5305,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2256,Z5856,Z2256,Z2256⟩,⟨(R u121 Z2944 121),Z6941,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4370 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1692 65),(R (R Z5515 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6182,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7157 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z938,Z4616,Z938,Z938⟩,⟨(R u117 Z1913 117),(R (R Z5618 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2690,Z6450,Z2690,Z2690⟩,⟨Z3470,(R (R Z7391 u64 64) u128 128),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R Z7449 u46 46),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),Z4708,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1966,(R (R Z5638 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u53 Z2721 53),Z6534,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3738,Z7700,(R u1 Z176 1)⟩,⟨Z1166,(R Z5218 u91 91),Z1166,Z1166⟩,⟨(R u57 Z2093 57),(R Z5776 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2859,Z6773,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3992 u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1418 u26 26),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5998,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 Z3010 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4435 u32 32) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1782,Z5555,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6274,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3317,(R Z7234 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u111 Z2005 111),Z5657,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2742 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z251 u22 22),Z3786,(R Z7755 u46 46),(R Z251 u22 22)⟩,⟨(R u86 Z1209 86),(R (R Z5241 u32 32) u96 96),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2189,Z5802,Z2189,Z2189⟩,⟨(R Z2909 u128 128),(R (R Z6838 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4194 u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1475,(R (R Z5472 u91 91) u106 106),Z1475,Z1475⟩,⟨(R (R Z2396 u78 78) u106 106),Z6058,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3075 u64 64),Z7071,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4457 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1831 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,(R Z6334 u46 46),Z2623,Z2623⟩,⟨Z3375,(R (R Z7282 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3649,(R Z7584 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1116 86),(R Z4854 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2033,Z5717,Z2033,Z2033⟩,⟨(R u53 Z2761 53),(R (R Z6685 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,Z3830,Z7797,Z334⟩,⟨(R u90 Z1316 90),Z5281,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u111 Z2232 111),Z5837,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2932 121),Z6888,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1564,(R Z5501 u91 91),Z1564,Z1564⟩,⟨(R u111 Z2439 111),Z6136,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7122,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z888 u26 26),Z4552,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1865,(R (R Z5606 u32 32) u96 96),Z1865,Z1865⟩,⟨Z2666,Z6406,Z2666,Z2666⟩,⟨Z3424,Z7344,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3707,Z7643,(R u68 Z160 68)⟩,⟨Z1134,(R Z4880 u78 78),Z1134,Z1134⟩,⟨Z2064,Z5749,Z2064,Z2064⟩,⟨(R u53 Z2817 53),Z6733,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u90 Z1340 90),(R Z5420 u91 91),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2267,Z5864,Z2267,Z2267⟩,⟨(R u57 Z2948 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4384 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1712,(R (R Z5519 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u111 Z2481 111),Z6206,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3204,(R (R Z7166 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z956,Z4644,Z956,Z956⟩,⟨Z1937,(R (R Z5622 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2694,(R Z6480 u46 46),Z2694,Z2694⟩,⟨Z3475,Z7400,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R Z7457 u46 46),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z4732,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1971,(R (R Z5642 u32 32) u96 96),Z1971,Z1971⟩,⟨(R u53 Z2726 53),Z6562,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3758,(R (R Z7722 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1176,Z5224,Z1176,Z1176⟩,⟨(R u121 Z2126 121),(R Z5782 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2881 u64 64),Z6781,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,(R Z4004 u78 78),Z440,Z440⟩,⟨(R u90 Z1436 90),(R Z5451 u91 91),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u111 Z2323 111),(R Z6014 u46 46),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u57 Z3014 57),Z7047,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4439 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,Z5565,Z1799,Z1799⟩,⟨Z2576,(R (R Z6290 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3331,(R Z7244 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R Z7511 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,Z5676,Z2010,Z2010⟩,⟨(R u117 Z2747 117),(R Z6638 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3794,(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1218,(R (R Z5246 u32 32) u96 96),Z1218,Z1218⟩,⟨(R Z2210 u47 47),Z5816,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2916 57),(R (R Z6847 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4204 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1495,(R Z5477 u91 91),Z1495,Z1495⟩,⟨(R (R Z2400 u78 78) u106 106),Z6082,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3088,Z7077,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4462 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1837 4),(R (R Z5593 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,(R (R Z6346 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3384,Z7297,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3677,Z7597,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1120 86),(R (R Z4861 u78 78) u106 106),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2042,Z5724,Z2042,Z2042⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3839,(R (R Z7807 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u90 Z1322 90),Z5291,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2239,Z5842,Z2239,Z2239⟩,⟨(R u121 Z2936 121),Z6910,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4340 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u79 Z1593 79),(R Z5507 u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6154 u46 46),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7131,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u90 (R u86 Z901 86) 90),(R Z4579 u106 106),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨(R u53 Z1885 53),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2671,Z6418,Z2671,Z2671⟩,⟨Z3430,(R Z7358 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3713,(R Z7656 u46 46),(R u68 Z164 68)⟩,⟨Z1146,(R Z4885 u78 78),Z1146,Z1146⟩,⟨Z2072,(R Z5754 u106 106),Z2072,Z2072⟩,⟨(R u53 Z2821 53),Z6739,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3879,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1347,(R Z5424 u91 91),Z1347,Z1347⟩,⟨Z2278,Z5954,Z2278,Z2278⟩,⟨(R u57 Z2954 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z655,Z4408,Z655,Z655⟩,⟨Z1735,Z5533,Z1735,Z1735⟩,⟨(R u111 Z2487 111),Z6226,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R Z3208 u128 128),(R Z7184 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z968 u91 91),Z4660,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1949 u46 46),(R (R Z5626 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2703,(R (R Z6491 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3493,(R Z7419 u46 46),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,Z7463,(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,(R (R Z5646 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u53 Z2732 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3762,(R (R Z7732 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1180,Z5232,Z1180,Z1180⟩,⟨Z2145,(R Z5787 u106 106),Z2145,Z2145⟩,⟨Z2895,(R Z6789 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R Z466 u26 26),(R Z4016 u78 78),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1450,(R Z5456 u91 91),Z1450,Z1450⟩,⟨(R u111 Z2334 111),(R (R Z6028 u64 64) u128 128),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 Z3028 121),Z7053,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4446 u32 32) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1815,Z5571,Z1815,Z1815⟩,⟨Z2585,Z6302,Z2585,Z2585⟩,⟨Z3351,Z7259,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3635,Z7540,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1104 86),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u111 Z2014 111),Z5693,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2751 117),Z6654,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3803,(R (R Z7781 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1235,Z5261,Z1235,Z1235⟩,⟨(R u111 Z2216 111),Z5821,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2921 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4236,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,(R Z5485 u91 91),Z1500,Z1500⟩,⟨(R u111 (R u79 Z2431 79) 111),(R (R Z6098 u64 64) u128 128),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3098,(R Z7091 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4466 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1853 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z6358,Z2649,Z2649⟩,⟨Z3390,(R (R Z7306 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3684,(R (R Z7604 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u86 Z1124 86),(R Z4868 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2052,Z5733,Z2052,Z2052⟩,⟨(R u117 Z2787 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3858,(R (R Z7822 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u90 Z1329 90),Z5296,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2247,Z5848,Z2247,Z2247⟩,⟨(R u121 Z2940 121),Z6923,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z609,(R Z4364 u91 91),Z609,Z609⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R (R Z6168 u64 64) u128 128),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3158,(R Z7141 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z922,Z4604,Z922,Z922⟩,⟨(R u117 Z1905 117),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2679,(R Z6434 u46 46),Z2679,Z2679⟩,⟨Z3451,(R (R Z7369 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3721,(R Z7674 u46 46),(R u68 Z168 68)⟩,⟨Z1157,(R Z4891 u78 78),Z1157,Z1157⟩,⟨Z2078,(R Z5763 u106 106),Z2078,Z2078⟩,⟨(R u117 Z2835 117),Z6746,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1358,Z1358⟩,⟨(R Z2290 u106 106),Z5970,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2977 121),Z7003,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z663,(R (R Z4422 u32 32) u96 96),Z663,Z663⟩,⟨Z1750,Z5539,Z1750,Z1750⟩,⟨Z2495,Z6238,Z2495,Z2495⟩,⟨(R Z3233 u64 64),Z7195,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),Z4676,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1955,(R (R Z5630 u32 32) u96 96),Z1955,Z1955⟩,⟨Z2709,Z6500,Z2709,Z2709⟩,⟨Z3501,Z7429,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3543,(R (R Z7443 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u4 Z986 4),Z4692,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1963,(R (R Z5635 u32 32) u96 96),Z1963,Z1963⟩,⟨Z2716,Z6526,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z173 68),Z3733,Z7688,(R u68 Z173 68)⟩,⟨Z1163,(R (R Z5212 u91 91) u106 106),Z1163,Z1163⟩,⟨(R u57 Z2086 57),(R Z5773 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2846 117),Z6768,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3963,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1404,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1404,Z1404⟩,⟨Z2295,Z5990,Z2295,Z2295⟩,⟨(R u57 Z3001 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1764 u106 106),Z5551,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6260,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u111 Z3256 111),Z7221,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,Z7474,(R u65 Z27 65)⟩,⟨(R u53 Z1041 53),(R Z4820 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2001 u47 47),(R (R Z5651 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2739 117),Z6594,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z3780,(R (R Z7740 u64 64) u128 128),Z228⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z5237 u32 32) u96 96) u106 106),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R Z2159 u46 46),Z5798,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2906 u128 128),Z6823,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4040 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1471,(R Z5463 u91 91),Z1471,Z1471⟩,⟨Z2382,Z6046,Z2382,Z2382⟩,⟨Z3072,(R Z7064 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z771,(R (R Z4453 u32 32) u96 96),Z771,Z771⟩,⟨(R u4 Z1825 4),Z5585,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2610,Z6322,Z2610,Z2610⟩,⟨Z3359,Z7272,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3644,(R Z7574 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1113 86),(R Z4850 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2026,(R Z5714 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2756 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3827,(R Z7792 u46 46),(R u79 Z321 79)⟩,⟨(R u121 Z1279 121),(R Z5276 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2226 111),Z5833,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2929 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4314 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 Z1535 86),(R Z5496 u91 91),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6126,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R Z3103 u128 128),(R Z7114 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z864,Z4528,Z864,Z864⟩,⟨(R u68 Z1862 68),(R (R Z5603 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2661,(R (R Z6398 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3418,Z7337,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3692,(R (R Z7632 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1129,(R Z4874 u78 78),Z1129,Z1129⟩,⟨Z2059,Z5744,Z2059,Z2059⟩,⟨(R u53 Z2808 53),Z6725,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u90 Z1337 90),Z5311,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2258,Z5859,Z2258,Z2258⟩,⟨(R u121 Z2945 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4372 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1694 65),(R (R Z5516 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6190,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3183 u46 46),(R Z7159 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z940,Z4620,Z940,Z940⟩,⟨(R u117 Z1914 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2691,Z6460,Z2691,Z2691⟩,⟨Z3471,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,(R (R Z7452 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z4716,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1968,(R (R Z5639 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u53 Z2722 53),Z6536,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3739,(R Z7701 u46 46),(R u1 Z180 1)⟩,⟨Z1167,(R Z5219 u91 91),Z1167,Z1167⟩,⟨(R u57 Z2095 57),(R Z5778 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2871,(R Z6775 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1419 u32 32),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2320 u46 46),Z6002,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3011 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4436 u32 32) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1787,Z5556,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6278 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3319,(R (R Z7237 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R (R Z7488 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2007,Z5661,Z2007,Z2007⟩,⟨(R u117 Z2743 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z254 u22 22),Z3787,(R (R Z7758 u64 64) u128 128),(R Z254 u22 22)⟩,⟨(R u86 Z1211 86),(R (R Z5243 u32 32) u96 96),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2193,Z5808,Z2193,Z2193⟩,⟨(R Z2910 u128 128),Z6839,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4196 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1476,(R Z5473 u91 91),Z1476,Z1476⟩,⟨(R (R Z2397 u78 78) u106 106),Z6068,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3078 u64 64),Z7072,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4458 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1833 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,(R Z6336 u46 46),Z2634,Z2634⟩,⟨Z3376,(R (R Z7286 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3651,(R (R Z7587 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1117 86),(R Z4855 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2036,Z5721,Z2036,Z2036⟩,⟨(R u117 Z2780 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3833,(R Z7799 u46 46),(R u4 Z335 4)⟩,⟨(R u90 Z1317 90),Z5286,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u111 Z2233 111),Z5838,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2933 121),Z6892,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4322 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1566,(R Z5504 u91 91),Z1566,Z1566⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6142,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7124 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z890 u22 22) u26 26),(R Z4566 u106 106),(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,⟨Z1871,(R (R Z5607 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2667,Z6410,Z2667,Z2667⟩,⟨Z3425,(R (R Z7352 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3708,(R (R Z7651 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1135,(R Z4881 u78 78),Z1135,Z1135⟩,⟨Z2066,Z5751,Z2066,Z2066⟩,⟨(R u53 Z2818 53),Z6734,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1342,(R (R Z5421 u91 91) u106 106),Z1342,Z1342⟩,⟨Z2268,Z5865,Z2268,Z2268⟩,⟨(R u57 Z2949 57),Z6976,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4392,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1726,(R (R Z5520 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u111 Z2482 111),Z6210,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨(R Z3205 u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z964 u91 91),Z4648,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1945 u46 46),(R (R Z5623 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2696,Z6486,Z2696,Z2696⟩,⟨Z3488,(R Z7407 u46 46),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R (R Z7460 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1972,(R (R Z5643 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u53 Z2728 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3759,(R Z7723 u46 46),(R u65 Z206 65)⟩,⟨Z1177,(R Z5225 u106 106),Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R Z5783 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2883 u64 64),Z6783,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4008 u78 78),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5453 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u111 Z2325 111),(R Z6016 u46 46),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u57 Z3015 57),Z7048,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4440 u32 32) u96 96),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1808,Z5566,Z1808,Z1808⟩,⟨Z2581,(R (R Z6292 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3337,(R (R Z7247 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3620,(R Z7518 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2011 111),Z5687,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2748 117),Z6646,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z3795,(R (R Z7768 u64 64) u128 128),Z281⟩,⟨(R u86 Z1221 86),Z5252,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2212 u47 47),Z5817,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2917 57),Z6850,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4206,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1496,(R Z5478 u91 91),Z1496,Z1496⟩,⟨(R u111 Z2428 111),(R Z6086 u46 46),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3092,(R Z7078 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4463 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1838 4),(R (R Z5594 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2646,(R (R Z6348 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3385,Z7298,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3679,Z7599,(R u4 Z144 4)⟩,⟨(R u86 Z1121 86),(R (R Z4863 u78 78) u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2044,Z5728,Z2044,Z2044⟩,⟨(R u117 Z2784 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3840,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u90 Z1325 90),Z5292,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2242,Z5843,Z2242,Z2242⟩,⟨(R u121 Z2937 121),(R Z6913 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4344 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1594,(R Z5508 u91 91),Z1594,Z1594⟩,⟨(R u111 Z2444 111),(R Z6156 u46 46),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7133 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4588 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u53 Z1888 53),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2672,Z6422,Z2672,Z2672⟩,⟨Z3441,(R (R Z7361 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3715,(R (R Z7659 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1151,(R Z4887 u78 78),Z1151,Z1151⟩,⟨Z2073,(R Z5757 u106 106),Z2073,Z2073⟩,⟨(R u53 Z2822 53),Z6740,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z384,Z3880,Z384,Z384⟩,⟨Z1349,(R Z5427 u91 91),Z1349,Z1349⟩,⟨Z2285,Z5958,Z2285,Z2285⟩,⟨(R u121 Z2973 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z657,Z4416,Z657,Z657⟩,⟨Z1736,Z5534,Z1736,Z1736⟩,⟨(R u111 Z2489 111),(R (R Z6230 u64 64) u128 128),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3209,(R (R Z7187 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z969 u91 91),Z4663,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1950 u46 46),(R (R Z5627 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2704,(R (R Z6492 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3495,(R (R Z7422 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R (R Z7467 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z4807 u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,(R (R Z5647 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u53 Z2735 53),Z6578,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3763,Z7734,(R u65 Z213 65)⟩,⟨Z1181,Z5233,Z1181,Z1181⟩,⟨Z2151,Z5791,Z2151,Z2151⟩,⟨Z2897,(R (R Z6792 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u90 Z469 90),(R Z4024 u78 78),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1453,(R Z5457 u91 91),Z1453,Z1453⟩,⟨(R u111 Z2336 111),Z6030,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u121 Z3036 121),Z7057,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4448 u32 32) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1816,Z5573,Z1816,Z1816⟩,⟨Z2598,Z6306,Z2598,Z2598⟩,⟨Z3352,Z7260,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3637,(R (R Z7556 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1105 86),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u111 Z2018 111),Z5695,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2752 117),(R Z6658 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z304,Z3806,(R Z7783 u46 46),Z304⟩,⟨(R u57 Z1248 57),Z5265,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2220 111),Z5823,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2922 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4237,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1510,(R Z5487 u91 91),Z1510,Z1510⟩,⟨(R u111 Z2432 111),(R (R Z6100 u64 64) u128 128),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R Z3099 u128 128),Z7098,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4468 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R (R Z5599 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2657,Z6374,Z2657,Z2657⟩,⟨Z3412,(R Z7316 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3686,(R (R Z7617 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u86 Z1125 86),(R Z4870 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2053,Z5734,Z2053,Z2053⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6716,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3859,(R (R Z7826 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u90 Z1330 90),Z5297,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2248,Z5849,Z2248,Z2248⟩,⟨(R u121 Z2941 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z619,(R Z4366 u91 91),Z619,Z619⟩,⟨Z1659,(R (R Z5512 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u111 Z2448 111),Z6170,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7144 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z924,Z4608,Z924,Z924⟩,⟨(R u117 Z1907 117),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2680,Z6442,Z2680,Z2680⟩,⟨Z3454,(R Z7384 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3725,(R (R Z7677 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1158,(R Z4894 u78 78),Z1158,Z1158⟩,⟨Z2079,(R Z5767 u106 106),Z2079,Z2079⟩,⟨(R u117 Z2836 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1363,Z1363⟩,⟨(R Z2291 u106 106),Z5974,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 (R u90 Z2979 90) 121),Z7004,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨Z664,(R (R Z4425 u32 32) u96 96),Z664,Z664⟩,⟨(R Z1760 u106 106),Z5541,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2498,Z6242,Z2498,Z2498⟩,⟨(R (R Z3234 u47 47) u64 64),Z7197,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z978 4),Z4679,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1957,(R (R Z5631 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2710,Z6506,Z2710,Z2710⟩,⟨Z3503,(R Z7430 u46 46),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,Z7444,(R u1 Z8 1)⟩,⟨(R u4 Z987 4),Z4696,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1964,(R (R Z5636 u32 32) u96 96),Z1964,Z1964⟩,⟨Z2717,(R (R Z6530 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z174 68),Z3735,(R (R Z7696 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1164,(R Z5214 u91 91),Z1164,Z1164⟩,⟨(R u57 Z2089 57),(R Z5774 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2847 117),Z6769,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3984 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R (R Z5437 u32 32) u91 91) u96 96),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5994,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u57 Z3002 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4433 u32 32) u96 96),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6266,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u111 Z3257 111),(R Z7223 u46 46),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R (R Z7478 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2003 u47 47),(R (R Z5652 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2740 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z249 u22 22),Z3782,(R (R Z7747 u64 64) u128 128),(R Z249 u22 22)⟩,⟨(R Z1207 u32 32),(R (R Z5238 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2161 u46 46),Z5800,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2907 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z517,(R Z4044 u78 78),Z517,Z517⟩,⟨Z1472,(R (R Z5466 u91 91) u106 106),Z1472,Z1472⟩,⟨Z2388,Z6050,Z2388,Z2388⟩,⟨(R Z3073 u64 64),Z7066,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z773,(R (R Z4454 u32 32) u96 96),Z773,Z773⟩,⟨(R u4 Z1827 4),Z5586,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2611,Z6326,Z2611,Z2611⟩,⟨Z3372,Z7273,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3645,(R (R Z7577 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1114 86),(R Z4852 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2030,(R Z5715 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2758 53),(R Z6674 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3828,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u79 Z327 79)⟩,⟨(R u121 Z1280 121),Z5277,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2228 111),Z5834,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2930 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4316 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5498 u91 91),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6130,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R Z3104 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4531,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u68 Z1863 68),(R (R Z5604 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2663,(R (R Z6400 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3420,(R Z7339 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3694,(R Z7639 u46 46),(R u4 Z158 4)⟩,⟨Z1130,(R Z4877 u78 78),Z1130,Z1130⟩,⟨Z2060,Z5746,Z2060,Z2060⟩,⟨(R u53 Z2809 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,(R (R Z7842 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u90 Z1338 90),Z5312,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2264,Z5860,Z2264,Z2264⟩,⟨Z2946,(R (R Z6958 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z639 79),Z4380,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1698 65),(R (R Z5517 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6194,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7162 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z941,Z4624,Z941,Z941⟩,⟨(R u117 Z1917 117),(R (R Z5620 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2692,Z6470,Z2692,Z2692⟩,⟨Z3472,(R (R Z7397 u64 64) u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,Z7454,(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),Z4720,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1969,(R (R Z5640 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u53 Z2724 53),(R Z6554 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3741,(R (R Z7704 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1173,(R Z5220 u91 91),Z1173,Z1173⟩,⟨(R u121 Z2121 121),(R Z5779 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,Z6777,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2321 u47 47),Z6006,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 Z3012 57),Z7038,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4437 u32 32) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1788,Z5558,Z1788,Z1788⟩,⟨Z2560,(R Z6280 u46 46),Z2560,Z2560⟩,⟨Z3323,Z7242,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3599,Z7492,(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u111 Z2008 111),Z5662,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2744 117),Z6630,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3789,(R Z7759 u46 46),(R u86 Z264 86)⟩,⟨(R u86 Z1212 86),(R (R Z5244 u32 32) u96 96),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2198,Z5811,Z2198,Z2198⟩,⟨(R Z2911 u128 128),Z6842,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z546,Z4198,Z546,Z546⟩,⟨Z1478,(R Z5474 u91 91),Z1478,Z1478⟩,⟨(R Z2398 u78 78),Z6074,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3086,Z7073,Z3086,Z3086⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4459 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1834 4),(R (R Z5591 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z6342,Z2635,Z2635⟩,⟨Z3380,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3671,Z7588,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1118 86),(R Z4856 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2038,Z5722,Z2038,Z2038⟩,⟨(R u117 Z2781 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3835,Z7801,(R u4 Z339 4)⟩,⟨(R u90 Z1319 90),Z5288,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u111 Z2234 111),Z5839,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2934 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4328 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1568,(R Z5505 u91 91),Z1568,Z1568⟩,⟨(R u111 Z2441 111),Z6146,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7127 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u90 (R u86 Z895 86) 90),(R Z4567 u106 106),(R u90 (R u86 Z895 86) 90),(R u90 (R u86 Z895 86) 90)⟩,⟨(R u53 Z1874 53),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2668,Z6414,Z2668,Z2668⟩,⟨Z3427,Z7353,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3710,Z7654,(R u68 Z162 68)⟩,⟨Z1137,(R Z4883 u78 78),Z1137,Z1137⟩,⟨Z2068,Z5752,Z2068,Z2068⟩,⟨(R u53 Z2819 53),Z6737,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3877,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1344,(R Z5422 u91 91),Z1344,Z1344⟩,⟨Z2274,Z5866,Z2274,Z2274⟩,⟨(R u57 Z2951 57),Z6977,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z653,Z4396,Z653,Z653⟩,⟨Z1729,Z5531,Z1729,Z1729⟩,⟨(R u111 Z2484 111),Z6214,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R Z3206 u128 128),(R (R Z7172 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z966,Z4652,Z966,Z966⟩,⟨(R Z1946 u46 46),(R (R Z5624 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2697,(R (R Z6489 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3489,(R (R Z7410 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,Z7461,(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R Z4778 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,(R (R Z5644 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u53 Z2729 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3760,(R (R Z7726 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1178,Z5228,Z1178,Z1178⟩,⟨(R Z2131 u106 106),(R Z5785 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2891,Z6784,Z2891,Z2891⟩⟩,⟨⟨Z462,(R (R Z4010 u78 78) u106 106),Z462,Z462⟩,⟨Z1447,(R (R Z5454 u91 91) u106 106),Z1447,Z1447⟩,⟨Z2328,Z6022,Z2328,Z2328⟩,⟨(R u121 Z3026 121),(R Z7049 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4441 u32 32) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1813,Z5568,Z1813,Z1813⟩,⟨Z2582,Z6294,Z2582,Z2582⟩,⟨Z3339,Z7248,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3632,(R (R Z7530 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u111 Z2012 111),Z5691,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2749 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z291,Z3799,(R (R Z7775 u64 64) u128 128),Z291⟩,⟨(R u86 Z1224 86),Z5257,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2213,Z5818,Z2213,Z2213⟩,⟨(R u57 Z2918 57),(R Z6852 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4214 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R Z5479 u91 91),Z1498,Z1498⟩,⟨(R u111 Z2429 111),(R Z6088 u46 46),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3093,(R (R Z7081 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z811,(R (R Z4464 u32 32) u96 96),Z811,Z811⟩,⟨(R u68 Z1848 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2647,Z6350,Z2647,Z2647⟩,⟨Z3386,Z7301,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3680,Z7600,(R u4 Z145 4)⟩,⟨(R u86 Z1122 86),(R (R Z4864 u78 78) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2047,Z5731,Z2047,Z2047⟩,⟨(R u117 Z2785 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3841,(R (R Z7817 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u90 Z1326 90),Z5293,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2243,Z5845,Z2243,Z2243⟩,⟨(R u121 Z2938 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4358 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u79 Z1595 79),(R (R Z5509 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6162,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7136 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u90 (R u86 Z908 86) 90),Z4596,(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R u117 Z1900 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2677,Z6426,Z2677,Z2677⟩,⟨Z3443,Z7364,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3718,(R (R Z7666 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1155,(R Z4889 u78 78),Z1155,Z1155⟩,⟨Z2076,(R Z5760 u106 106),Z2076,Z2076⟩,⟨(R u117 Z2833 117),Z6742,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨Z1353,(R Z5428 u91 91),Z1353,Z1353⟩,⟨Z2287,Z5962,Z2287,Z2287⟩,⟨(R u121 Z2974 121),Z6992,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z658,Z4420,Z658,Z658⟩,⟨Z1738,Z5536,Z1738,Z1738⟩,⟨Z2491,(R (R Z6232 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3211,Z7191,Z3211,Z3211⟩⟩,⟨⟨Z970,Z4672,Z970,Z970⟩,⟨Z1952,(R (R Z5628 u32 32) u96 96),Z1952,Z1952⟩,⟨Z2706,Z6494,Z2706,Z2706⟩,⟨Z3498,Z7423,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,Z7468,(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R (R Z4810 u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,(R (R Z5648 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u53 Z2736 53),Z6581,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3775,Z7735,(R u65 Z218 65)⟩,⟨Z1182,Z5234,Z1182,Z1182⟩,⟨Z2156,Z5792,Z2156,Z2156⟩,⟨Z2898,Z6809,Z2898,Z2898⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4028 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1455,(R Z5460 u91 91),Z1455,Z1455⟩,⟨Z2346,Z6034,Z2346,Z2346⟩,⟨(R u121 Z3039 121),Z7058,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4449 u32 32) u96 96),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1817,Z5576,Z1817,Z1817⟩,⟨Z2602,Z6310,Z2602,Z2602⟩,⟨Z3353,(R Z7261 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3639,(R (R Z7560 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1107 86),(R Z4838 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u111 Z2020 111),Z5699,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2753,Z6666,Z2753,Z2753⟩⟩,⟨⟨(R Z306 u15 15),Z3808,(R (R Z7786 u64 64) u128 128),(R Z306 u15 15)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5267,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u111 Z2221 111),Z5824,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2926 57),(R Z6870 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4248,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R Z5490 u91 91),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u111 Z2433 111),Z6106,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3100 u128 128),(R (R Z7106 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4490,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R (R Z5600 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2658,Z6378,Z2658,Z2658⟩,⟨Z3413,Z7323,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3689,(R (R Z7622 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u86 Z1126 86),(R Z4871 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2055,Z5736,Z2055,Z2055⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6718,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3860,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u90 Z1331 90),Z5301,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2249,Z5851,Z2249,Z2249⟩,⟨(R u121 Z2942 121),Z6934,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4368 u91 91),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1663 1),(R (R Z5513 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6174,Z2454,Z2454⟩,⟨(R Z3180 u64 64),(R (R Z7151 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z928,Z4609,Z928,Z928⟩,⟨(R u117 Z1909 117),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2681,(R (R Z6446 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3458,(R (R Z7387 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3726,(R (R Z7681 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1160,(R Z4895 u78 78),Z1160,Z1160⟩,⟨Z2080,(R Z5768 u106 106),Z2080,Z2080⟩,⟨(R u117 Z2843 117),Z6755,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1367,Z1367⟩,⟨(R Z2292 u106 106),Z5978,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z7005 u46 46),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨Z666,(R (R Z4426 u32 32) u96 96),Z666,Z666⟩,⟨Z1761,(R Z5542 u106 106),Z1761,Z1761⟩,⟨(R Z2506 u128 128),Z6246,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7198 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z980 4),Z4680,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1959,(R (R Z5632 u32 32) u96 96),Z1959,Z1959⟩,⟨Z2713,Z6510,Z2713,Z2713⟩,⟨Z3505,(R (R Z7433 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33097 ok33097)
