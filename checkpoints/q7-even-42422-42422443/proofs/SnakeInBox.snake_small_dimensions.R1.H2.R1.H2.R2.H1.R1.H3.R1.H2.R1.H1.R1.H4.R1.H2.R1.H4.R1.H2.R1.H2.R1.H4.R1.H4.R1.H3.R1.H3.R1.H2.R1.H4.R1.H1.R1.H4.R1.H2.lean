import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s31207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391803) (lf 1153030367264423972) (lf 155653)) (node (lf 1384489) (lf 1035953267547095140) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 9371981929517390020684) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 1130525566756962392) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812045835) (lf 3342697) (lf 990899682778054716) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 8043744281021662281772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 9371972933313251541088) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 846754799298019342) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 1135001672419213319) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 9371927869829187059758) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691792317210304249880) (lf 124809334915092) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986798679) (lf 140747420925972) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832607381) (lf 981896877879017548) (lf 14832607381) (lf 14832607381)) (node (lf 17248526513) (lf 8855355991966666555450) (lf 17248526513) (lf 17248526513)) (node (lf 123709890961617) (lf 140752723410980) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178761) (lf 120957419438112) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3342663) (lf 8191246172719034187814) (lf 1335435)) (node (lf 15637815465) (lf 1144040758250029158) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 1035951066443415636) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941731) (lf 6051198665889813790732) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 3506547) (lf 7969930296323065118788) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 8486529189186280128556) (lf 131403519221927) (lf 131403519221927)) (node (lf 8855446076609772716176) (lf 1022395190134030348) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856689) (lf 120955808972814) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256777027746147745798) (lf 1080959577006932014) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 837768492375031860) (lf 12013854871) (lf 12013854871)) (node (lf 122610379350227) (lf 1022439171270885398) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089211) (lf 82467130441750) (lf 2089211) (lf 2089211))) (node (node (lf 122056126677134) (lf 123154228576340) (lf 122056126677134) (lf 122056126677134)) (node (lf 55530505150531) (lf 8265123232001670463546) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876069) (lf 138002668585016) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 936852081955274784) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3424599) (lf 1153029268558086192) (lf 122887)) (node (lf 12550758539) (lf 8412499018511429255212) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 9298140915524447191126) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 1153011673955860492) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745222795) (lf 3473791) (lf 8560262142076933308496) (lf 11745222795)) (node (lf 11216124826914660876304) (lf 9371756733043346669614) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308436063486623764) (lf 1130517865075179532) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974931) (lf 1044956069359321102) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 1026919680013271092) (lf 5972893717) (lf 5972893717)) (node (lf 102816351084699) (lf 1008905279020630068) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 124806381305888) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 999881586957074454) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 1026938371710943318) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 9371981919621785370682) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 65428391796839) (lf 140754334220348) (lf 65428391796839) (lf 65428391796839)) (node (lf 3277089) (lf 140751984590880) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253511) (lf 3375457) (lf 120959432949816) (lf 1253511)) (node (lf 97318390292621) (lf 8855274919476792344620) (lf 97318390292621) (lf 97318390292621)) (node (lf 13624729743) (lf 8412724223781565628506) (lf 13624729743) (lf 13624729743)) (node (lf 16980484301) (lf 140752253452300) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 918828890909671468) (lf 11879456911) (lf 11879456911)) (node (lf 3557187603) (lf 963865983540953134) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 124809334865934) (lf 119311441748119) (lf 119311441748119)) (node (lf 1126034062429536434) (lf 140747420729364) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1794203) (lf 981886979388424199) (lf 1794203) (lf 1794203)) (node (lf 12685107373) (lf 9298167918430513791028) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 138003608223776) (lf 17114587355) (lf 17114587355)) (node (lf 17249050849) (lf 999883785980280858) (lf 17249050849) (lf 17249050849))) (node (node (lf 6641602578041397330052) (lf 1135026961791287386) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 8855401037858544992332) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 1022435875957178438) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408175) (lf 1044925280483213348) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 990910676283883556) (lf 548871)) (node (lf 7046766631) (lf 1135032459349426276) (lf 7046766631) (lf 7046766631)) (node (lf 1679563) (lf 1008923970718318676) (lf 1679563) (lf 1679563)) (node (lf 909421) (lf 138004280344680) (lf 909421) (lf 909421))) (node (node (lf 9597722763) (lf 3457387) (lf 7969930291925018607676) (lf 9597722763)) (node (lf 26941189316623) (lf 9298122878036193493036) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716473473078722576) (lf 9298240000213807661152) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1974385) (lf 120955808776206) (lf 1974385) (lf 1974385))) (node (node (lf 46732801122323) (lf 810743599364210734) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 9298167915131978907694) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272265) (lf 140754333892628) (lf 15101272265) (lf 15101272265)) (node (lf 17248887001) (lf 990895282047123476) (lf 17248887001) (lf 17248887001))) (node (node (lf 120958896783508) (lf 1026932874152804428) (lf 120958896783508) (lf 120958896783508)) (node (lf 17181409456) (lf 981886979388637242) (lf 17181409456) (lf 17181409456)) (node (lf 9445746397716005191888) (lf 124806381371440) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293449) (lf 972874282441244704) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3457357) (lf 8191327237512327004198) (lf 1597603)) (node (lf 3959791659) (lf 1144046255204073477) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 1080989262411497556) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958115) (lf 990874390789013516) (lf 1958115) (lf 1958115))) (node (node (lf 112711552835723) (lf 3219847) (lf 999920076709412932) (lf 112711552835723)) (node (lf 1071953480082866342) (lf 8855473077860397006892) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 6107619411) (lf 124803965255692) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314353) (lf 936826793187852302) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14429659287) (lf 1144009971319816199) (lf 14429659287) (lf 14429659287)) (node (lf 1360022) (lf 8412553066105004310580) (lf 1360022) (lf 1360022)) (node (lf 9224371956933029609626) (lf 1022413882771505178) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711436586065756268) (lf 738672806019235862) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 158336117121040) (lf 126452763508820) (lf 158336117121040) (lf 158336117121040)) (node (lf 55531042086981) (lf 9371927876426256826426) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 138003608223800) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 14764458016) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1171591) (lf 3211609) (lf 8191327243009885143088) (lf 1171591)) (node (lf 33538393350181) (lf 7527082324569524437036) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707800064226900869260) (lf 8855446079352376918102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 1153018271025725452) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 98964972404743) (lf 140752254009424) (lf 1187857)) (node (lf 11879702673) (lf 8043618181331607306286) (lf 11879702673) (lf 11879702673)) (node (lf 52232775721043) (lf 1022439170599796748) (lf 52232775721043) (lf 52232775721043)) (node (lf 679987) (lf 675621311724306452) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 1135006070465789957) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 8043744285419708792884) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 124807186710560) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544365527102) (lf 8191291199919214952470) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078370853) (lf 1135024762163740677) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512067) (lf 963882476215369804) (lf 13490512067) (lf 13490512067)) (node (lf 57731273252903) (lf 127558583386174) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 1044957166320730144) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3490145) (lf 972891874627551288) (lf 1253509)) (node (lf 130304007577765) (lf 7896125292435443646508) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040648847) (lf 9371954915616207143002) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 990873291411587086) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 981879285692973100) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 1135002771931168814) (lf 12148170899) (lf 12148170899)) (node (lf 999917878962176198) (lf 140754333843470) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8389566517) (lf 7231862348601457147924) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698373275) (lf 1026922978682372154) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 9371972909123995729972) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 17181728800) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 990906277566218266) (lf 17248952545) (lf 17248952545))) (node (node (lf 8412526040113757855876) (lf 1144034160575987719) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 8486484170782192386124) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227497) (lf 1022435876628267088) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260721) (lf 7674692301558441803812) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 140752253648932) (lf 548883)) (node (lf 3825606697) (lf 1144039658738401380) (lf 3825606697) (lf 3825606697)) (node (lf 1663171) (lf 1144031961552699476) (lf 1663171) (lf 1663171)) (node (lf 909411) (lf 140752723886174) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 3441009) (lf 8191327249606954909756) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 8855419034664868462636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432081) (lf 9371981942711529554020) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488510992464) (lf 990882087504740366) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980840614172431630340) (lf 963865986695086126) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 9371972905825460846638) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905947) (lf 1022413882503069718) (lf 52232909905947) (lf 52232909905947)) (node (lf 16376463576) (lf 1153029266679037972) (lf 16376463576) (lf 16376463576))) (node (node (lf 14966546583) (lf 1080976068271767559) (lf 14966546583) (lf 14966546583)) (node (lf 97322144410151951708749891) (lf 1135009369000935482) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 827491) (lf 1022435874480783408) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 140749299908640) (lf 3244301) (lf 3244301)))) (node (node (node (lf 172037) (lf 3244369) (lf 120958090674224) (lf 172037)) (node (lf 11745468587) (lf 1144052852273938437) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 1144040757645852756) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 76969572302860) (lf 1859787) (lf 1859787))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 1153049061109858372) (lf 7527046280383705464964)) (node (lf 1450033) (lf 9372026947921477763116) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1022413881831981068) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014896) (lf 1153029266276384782) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1761431) (lf 918833288956182580) (lf 1761431) (lf 1761431)) (node (lf 171527639564312) (lf 918833285667848244) (lf 171527639564312) (lf 171527639564312)) (node (lf 15101305051) (lf 1130517866014703642) (lf 15101305051) (lf 15101305051)) (node (lf 14020088513050675347516) (lf 8191147084731138834454) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 87650737709102135901454371) (lf 138547391594580) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125907840311491) (lf 9298167921729048674362) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 1022424880169648188) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293463) (lf 1044942872669356064) (lf 3293463) (lf 3293463)))) (node (node (node (lf 139271) (lf 3359067) (lf 103358254252088) (lf 139271)) (node (lf 90671650296583557193433100) (lf 8412526040109193527340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027415751) (lf 9298185951520720978006) (lf 14027415751) (lf 14027415751)) (node (lf 7315497005) (lf 1153024868095590412) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 138547391594503) (lf 140752254074968) (lf 5435957263)) (node (lf 16174686381) (lf 9297996778346138517550) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 140754333827084) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 792714901499150356) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 1144013270325116980) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9371909858729212428340) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321431) (lf 124807857881120) (lf 15101321431) (lf 15101321431)) (node (lf 1153061709118554334) (lf 8560289131788860375062) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 88253503491431971867082756) (lf 1144031962022789206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 1035940071327039564) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 124809335308356) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 792723698531827748) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384593) (lf 3424613) (lf 120960775290936) (lf 1384593)) (node (lf 103915460010125) (lf 9298077842039919706156) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074081079438) (lf 9298194960918998990938) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523735143) (lf 6936651389728249266190) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 1026915279751708679) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 8412679163596036030510) (lf 12550824099) (lf 12550824099)) (node (lf 999917328870719638) (lf 1022413882368851988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072821) (lf 7674638249566820237332) (lf 2072821) (lf 2072821))) (node (node (lf 10403094669) (lf 1080966172666970119) (lf 10403094669) (lf 10403094669)) (node (lf 12685058221) (lf 9298239976024551850036) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 1022420480512458788) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 792723697592205344) (lf 3162371) (lf 3162371))) (node (node (lf 11342766243) (lf 1035951068523839584) (lf 11342766243) (lf 11342766243)) (node (lf 14564270279) (lf 8486511192379956658252) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659657) (lf 1022439175163199568) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473717) (lf 8560136017098110894116) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1044926379994841126) (lf 1335429)) (node (lf 11879653543) (lf 1135033558861054054) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 1080983764853276756) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 6936615359831718608908) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 3359091) (lf 120960775290942) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 8486511174787770613804) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206673) (lf 9298240003512342544486) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488242360368) (lf 7305703364793423233038) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147957909) (lf 1008901982968873006) (lf 12147957909) (lf 12147957909)) (node (lf 1098981675319574676) (lf 9298239972726016966702) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12765696389844703002650) (lf 1130517865746268182) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1040507) (lf 990910675210141716) (lf 1040507) (lf 1040507))) (node (node (lf 122056126677134) (lf 1144026464464650316) (lf 122056126677134) (lf 122056126677134)) (node (lf 14161600707) (lf 8486466146488078221370) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 124807186710584) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 14764408864) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3473749) (lf 990895283926171696) (lf 1220741)) (node (lf 11745452195) (lf 7527055302971760164908) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 8265123247394833252438) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 999876089398689804) (lf 1663147) (lf 1663147))) (node (node (lf 1215997189231337478) (lf 3359103) (lf 999920076843630662) (lf 1215997189231337478)) (node (lf 62125695672361) (lf 7896017207143898185774) (lf 62125695672361) (lf 62125695672361)) (node (lf 981902380672499858) (lf 1022424876948422668) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958563) (lf 990906276760911886) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 981883683739484212) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 9298077846437966217268) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305037) (lf 1044959918455324698) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 999881586957025302) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11476983971) (lf 139646433132551) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 9298185936127558189114) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8707908163813707907236) (lf 120958896332860) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277083) (lf 999913472794427424) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335889) (lf 3490139) (lf 999902477677985848) (lf 335889)) (node (lf 90673421238057828838834188) (lf 7896044227642150830124) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027382927) (lf 9371981935014948159574) (lf 14027382927) (lf 14027382927)) (node (lf 16175177901) (lf 1153030365653811212) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 810742499852582956) (lf 3288604689) (lf 3288604689)) (node (lf 8855234388183685070992) (lf 8043699246124900122670) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103366625961301253300994070) (lf 1022424877082640398) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056371) (lf 972858889278324756) (lf 2056371) (lf 2056371))) (node (node (lf 1270064574753816586) (lf 102263507550266) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12685107373) (lf 9371927873127721943092) (lf 12685107373) (lf 12685107373)) (node (lf 14967070935) (lf 138003205521440) (lf 14967070935) (lf 14967070935)) (node (lf 17249067249) (lf 1044919782924877850) (lf 17249067249) (lf 17249067249))) (node (node (lf 125906229436579) (lf 1035947769988956250) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 8043744298613848326220) (lf 4899528773) (lf 4899528773)) (node (lf 1071984270166999206) (lf 1044959921273897028) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457325) (lf 846766893926121508) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646761) (lf 3408231) (lf 17181671480) (lf 1646761)) (node (lf 8707709976289488486564) (lf 1026915279752036396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 9372081016405773746266) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 1153003977508569102) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 1080958477495304236) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 9371909855430677545006) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348761) (lf 1130511268542185492) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549813) (lf 972858889278521364) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832328845) (lf 1144016568389681159) (lf 14832328845) (lf 14832328845)) (node (lf 174826577149998) (lf 7896125300132025040954) (lf 174826577149998) (lf 174826577149998)) (node (lf 12986944728738332016672) (lf 1022431475628900388) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326211) (lf 120957285204000) (lf 3326211) (lf 3326211))) (node (node (lf 127005338427555) (lf 1135030260326170720) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 9298185946023162839116) (lf 15638012101) (lf 15638012101)) (node (lf 15638257865) (lf 140754334384208) (lf 15638257865) (lf 15638257865)) (node (lf 3227961) (lf 7674728330355460833316) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 990906278237306916) (lf 90119)) (node (lf 2751782949) (lf 1080989263820882020) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 9372026965513663807564) (lf 6107537483) (lf 6107537483)) (node (lf 16175145161) (lf 124809469722718) (lf 16175145161) (lf 16175145161))) (node (node (lf 2885787659) (lf 3359083) (lf 8560172059089269456956) (lf 2885787659)) (node (lf 1433647) (lf 8265105209906579554348) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 8855473106447699329120) (lf 62128917192721) (lf 62128917192721)) (node (lf 2089199) (lf 78069486583822) (lf 2089199) (lf 2089199))) (node (node (lf 14161240211) (lf 1144008871808172037) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 8412724199592309817390) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272279) (lf 1130525562193559572) (lf 15101272279) (lf 15101272279)) (node (lf 17248985321) (lf 846758097967349780) (lf 17248985321) (lf 17248985321))) (node (node (lf 14832607373) (lf 1008918475643289676) (lf 14832607373) (lf 14832607373)) (node (lf 1540272) (lf 9298077849736501100602) (lf 1540272) (lf 1540272)) (node (lf 141302345474265) (lf 1022424878693253158) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 999890383049900064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3375437) (lf 1153030367398641702) (lf 1597579)) (node (lf 1044931881915957412) (lf 1135039055815114757) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388872717) (lf 1080987063388209236) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 6493920523659648335884) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270329483268) (lf 3252619) (lf 990906280384790596) (lf 9887797121270329483268)) (node (lf 131403519221903) (lf 8855464070661142249516) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 1022398488668962828) (lf 1728595) (lf 1728595)) (node (lf 141303419347121) (lf 140747018272782) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1252047977019793414) (lf 1080959575597105159) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1458342) (lf 7896044232040197341236) (lf 1458342) (lf 1458342)) (node (lf 122610379350171) (lf 1130525562327777302) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056411) (lf 120956345647126) (lf 2056411) (lf 2056411))) (node (node (lf 158331889188880) (lf 123151745449991) (lf 158331889188880) (lf 158331889188880)) (node (lf 55531042021443) (lf 8486484160886587736122) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930430971941) (lf 124809065988152) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195157) (lf 972880879511109664) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3473751) (lf 7969930285327948841008) (lf 188423)) (node (lf 6862972516324592599178) (lf 8855220876281263800364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306960629901) (lf 9371927891819419615318) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194637) (lf 7674638245168773726220) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171595) (lf 3506559) (lf 1153040265822011472) (lf 1171595)) (node (lf 11879702701) (lf 7527109347266800336942) (lf 11879702701) (lf 11879702701)) (node (lf 12544308434414017740820) (lf 1022435872064864268) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974899) (lf 140752253468686) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 1026919677798285319) (lf 3825475609) (lf 3825475609)) (node (lf 1126003273486450858) (lf 1026919677798547508) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332690034775) (lf 138000520839200) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902529118) (lf 8191237156723686408214) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 29140078338083) (lf 1026938369496236039) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736542807803314182) (lf 9298239979323086733370) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616103) (lf 124808529051710) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359011) (lf 122060555403296) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1384583) (lf 3408225) (lf 999906875724562488) (lf 1384583)) (node (lf 103915460059277) (lf 9297996777246626889772) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966939791) (lf 8486511200076538052698) (lf 14966939791) (lf 14966939791)) (node (lf 16980484269) (lf 1153049057351761932) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940559) (lf 918828887084204039) (lf 14026940559) (lf 14026940559)) (node (lf 1482931) (lf 981880382318870574) (lf 1482931) (lf 1482931)) (node (lf 122610110881991) (lf 1022439170734014478) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 6493992585651732906004) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 1008908580038639674) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 9371954894725486215220) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 127558583386144) (lf 17114587351) (lf 17114587351)) (node (lf 2105597) (lf 999883785980330010) (lf 2105597) (lf 2105597))) (node (node (lf 8412490009117514285188) (lf 1135026961187028999) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 9298122895628379537484) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 124809335324742) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440943) (lf 140748494667812) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155659) (lf 3162431) (lf 8191327236412815376420) (lf 155659)) (node (lf 3288670245) (lf 1135032459483644004) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 1026938369496236116) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 17181728988) (lf 893027) (lf 893027))) (node (node (lf 10403029131) (lf 3285391) (lf 990906279847919676) (lf 10403029131)) (node (lf 34637770711055) (lf 9371909854331165917228) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 9372026976508780085344) (lf 14027432137) (lf 14027432137)) (node (lf 62129856913489) (lf 6493992582353198022670) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801155093) (lf 837765197128482862) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 9371954891426951331886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272217) (lf 124804636344342) (lf 15101272217) (lf 15101272217)) (node (lf 140753864818904) (lf 8191201126827155750932) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 120958896783500) (lf 1026932871938015239) (lf 120958896783500) (lf 120958896783500)) (node (lf 2097328) (lf 1008908577555513402) (lf 2097328) (lf 2097328)) (node (lf 1153045214564942040) (lf 1022420481317765168) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326217) (lf 120958090608672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 999920074696146982) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1144046255673950320) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1144039658134208596) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056431) (lf 8191029985643268849676) (lf 2056431) (lf 2056431))) (node (node (lf 11611021453) (lf 3375485) (lf 1044956072983199812) (lf 11611021453)) (node (lf 1071953480082866318) (lf 9298194935630231552044) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 6107586627) (lf 137998104789004) (lf 6107586627) (lf 6107586627)) (node (lf 132506789224625) (lf 972855590743687182) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237139) (lf 837768490630152197) (lf 1237139) (lf 1237139)) (node (lf 11946737814) (lf 8486340042399976734772) (lf 11946737814) (lf 11946737814)) (node (lf 9224362949183415074970) (lf 1022420479841370138) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020088513050675347516) (lf 6936714444521079078934) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297089471455625232) (lf 131950321729620) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926090784102505085681668) (lf 8412724206189379584058) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598382910851810972958756) (lf 127558583386168) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211543) (lf 122052099424288) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3227993) (lf 999920075367235632) (lf 1237127)) (node (lf 26941055082509) (lf 7896017206044386557996) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 9298167937122211463254) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 120955674755084) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 102263507337223) (lf 1153043564356943952) (lf 1140973581)) (node (lf 16174686383) (lf 8264979110216524578862) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 1130525561656688652) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 8191029990041315360788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877015) (lf 1135006071070359604) (lf 14563877015) (lf 14563877015)) (node (lf 1126002723126591642) (lf 8265105214304626065460) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1576329145255452758) (lf 138001326243872) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 115457101795695841518534718) (lf 990910675344359446) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528357437477) (lf 1135024762768031830) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503794375) (lf 981896874993287244) (lf 15503794375) (lf 15503794375)) (node (lf 108203214782563847118798918) (lf 1022425980218163268) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 140752387293216) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384581) (lf 3514795) (lf 120960238354488) (lf 1384581)) (node (lf 103915728511117) (lf 8265060173910305767468) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845455) (lf 9298185953719744233562) (lf 16040845455) (lf 16040845455)) (node (lf 7584211047) (lf 1153002877996924942) (lf 7584211047) (lf 7584211047))) (node (node (lf 936845489248256140) (lf 1008900883457245228) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1532083) (lf 1144009971320127534) (lf 1532083) (lf 1532083)) (node (lf 999917878962176150) (lf 124804502126612) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7852564565) (lf 7674584206371291693076) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698111123) (lf 1035930177802911802) (lf 14698111123) (lf 14698111123)) (node (lf 1548461) (lf 8855473082258443518004) (lf 1548461) (lf 1548461)) (node (lf 53332690018385) (lf 17181925408) (lf 53332690018385) (lf 53332690018385)) (node (lf 2105585) (lf 990910675612794906) (lf 2105585) (lf 2105585))) (node (node (lf 1368103) (lf 1026943869269082208) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 9298140910026889052236) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960348811304) (lf 1130522267685158992) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309873) (lf 7969840206738331500580) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359043) (lf 1153043561404153892) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 1080990363332509798) (lf 7046832169) (lf 7046832169)) (node (lf 1794251) (lf 1008926169741606996) (lf 1794251) (lf 1794251)) (node (lf 909387) (lf 140754334498910) (lf 909387) (lf 909387))) (node (node (lf 11476787339) (lf 3457393) (lf 999920076172542012) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 9298140892434703007788) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15101206729) (lf 9298240002412830916708) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992432) (lf 1153011674090078222) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981059645284720644) (lf 963865983540641799) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103915996881045) (lf 8855473078959908634670) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909840411) (lf 1022424877619511318) (lf 52232909840411) (lf 52232909840411)) (node (lf 17181769944) (lf 8191246162823429537812) (lf 17181769944) (lf 17181769944))) (node (node (lf 14966546575) (lf 1135019264605519877) (lf 14966546575) (lf 14966546575)) (node (lf 13356277955) (lf 1144016568389894202) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 124809335144496) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 103358120001568) (lf 3260685) (lf 3260685)))) (node (node (node (lf 303109) (lf 3260753) (lf 999895880608186416) (lf 303109)) (node (lf 11611234467) (lf 1144052852743716988) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 1135039055815114836) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859755) (lf 76969974956044) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 3473789) (lf 7969930297422576746566) (lf 1171471)) (node (lf 62125695688749) (lf 9372080991117006307372) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 124803965452300) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 990900779202691086) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253401) (lf 98964972666932) (lf 1253401) (lf 1253401)) (node (lf 171527639466008) (lf 7896125296833490157620) (lf 171527639466008) (lf 171527639466008)) (node (lf 14832853197) (lf 1022435873004388378) (lf 14832853197) (lf 14832853197)) (node (lf 141304224653533) (lf 8560081966206000955414) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11208532131) (lf 138546787287047) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 9371954898024021098554) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 1022431477239513148) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 999907975236206624) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204807) (lf 3391835) (lf 936852081955274808) (lf 204807)) (node (lf 90673421238059478307651620) (lf 8855247897879028072492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966989003) (lf 9371972927815693402198) (lf 14966989003) (lf 14966989003)) (node (lf 16175177957) (lf 999876089398935564) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 139646903238663) (lf 1153043564893814872) (lf 2214731789)) (node (lf 132503030833297) (lf 9371783754641110941742) (lf 132503030833297) (lf 132503030833297)) (node (lf 65427317907527) (lf 1022398488803180558) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007219) (lf 81367618813972) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707987) (lf 1144013269854748679) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570860077) (lf 8265123228703135580212) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321431) (lf 124808529051680) (lf 15101321431) (lf 15101321431)) (node (lf 140204511707358) (lf 936833390257373210) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 88255274414891845003001860) (lf 1144031961552699399) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 1080976068271833164) (lf 15503909063) (lf 15503909063)) (node (lf 131407277777063) (lf 138003474841668) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375405) (lf 7674638258362913259556) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646737) (lf 3457381) (lf 999917870841004088) (lf 1646737)) (node (lf 130303739076749) (lf 9371864818334892130348) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159822) (lf 9371981937213971415130) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7449927727) (lf 7305586271203111387150) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570207763) (lf 1026915282100977708) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 8486466139891008454702) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 124804502323220) (lf 1777753) (lf 1777753)) (node (lf 2007269) (lf 1153018271562596372) (lf 2007269) (lf 2007269))) (node (node (lf 12684845205) (lf 1135009369000722437) (lf 12684845205) (lf 12684845205)) (node (lf 16980091061) (lf 9372026952319524274228) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457315920) (lf 1022424878559035428) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227907) (lf 90163711868960) (lf 3227907) (lf 3227907))) (node (node (lf 11745435815) (lf 1035951066443415559) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 8855446073854818779212) (lf 15638012103) (lf 15638012103)) (node (lf 128108608659625) (lf 1130525566220091472) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522869) (lf 1153024869706203172) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 990895283255083046) (lf 1597573)) (node (lf 15637749927) (lf 1144040757645852677) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 1135026961187029076) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 7305550241306580729868) (lf 614443) (lf 614443))) (node (node (lf 42334217707533) (lf 3391859) (lf 122060555403326) (lf 42334217707533)) (node (lf 97318524510375) (lf 8855446056262632734764) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948497) (lf 9372026979807314968678) (lf 16174948497) (lf 16174948497)) (node (lf 13577312604388730732592) (lf 7674638246268285353998) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 810731505810817156) (lf 1008901980485435399) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 9372026949020989390894) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696389844702937114) (lf 1022435872735952918) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007707) (lf 999920073488187412) (lf 1007707) (lf 1007707))) (node (node (lf 14899429526) (lf 1144026463994478599) (lf 14899429526) (lf 14899429526)) (node (lf 14161633475) (lf 8855401027962940342330) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 138001326243896) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 122052099375136) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1351813) (lf 3490133) (lf 1153024870511509552) (lf 1351813)) (node (lf 12550791339) (lf 783720898799976492) (lf 12550791339) (lf 12550791339)) (node (lf 130306960662733) (lf 8412697199984778100822) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023323630321834) (lf 140746883858444) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11745239183) (lf 3383707) (lf 140752253927494) (lf 11745239183)) (node (lf 62125695672337) (lf 8264952088618760306734) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972254741) (lf 1130511268005314572) (lf 48933972254741) (lf 48933972254741)) (node (lf 958547) (lf 990910674807488526) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 1008905281503756340) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 9371864822732938641460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980386013) (lf 140752723329050) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 1044917583901818902) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013854883) (lf 981902375437156438) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878448541828) (lf 9371972912422530613306) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003056068993060733092) (lf 1130525564877914172) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178785) (lf 140751447654432) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598033) (lf 3539291) (lf 1044938474622779448) (lf 598033)) (node (lf 90673421238059478307602444) (lf 8043618180232095678508) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845521) (lf 9298239994716249522262) (lf 16040845521) (lf 16040845521)) (node (lf 16980484325) (lf 990906276626694156) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436088337) (lf 810742494416699399) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 8265060175009817395246) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1022425976594284558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 120956211429396) (lf 1859795) (lf 1859795))) (node (node (lf 1269907) (lf 963872583764852794) (lf 1269907) (lf 1269907)) (node (lf 1548475) (lf 8412724202890844700724) (lf 1548475) (lf 1548475)) (node (lf 14967070935) (lf 15235514400) (lf 14967070935) (lf 14967070935)) (node (lf 2105599) (lf 140747823382554) (lf 2105599) (lf 2105599))) (node (node (lf 99517413531813) (lf 1080983766262743130) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 8265105227498765598796) (lf 5436416071) (lf 5436416071)) (node (lf 1044962122311188646) (lf 140752723673156) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3506477) (lf 90164114685988) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7379454317793767374980) (lf 3424615) (lf 1044957166320730168) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 1080958476085788716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 8486529217773582450784) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974511) (lf 738668406630514702) (lf 1974511) (lf 1974511))) (node (node (lf 12013707411) (lf 1080958476085460999) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 8265123225404600696878) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287332377) (lf 1022431474555158548) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443547829) (lf 120956211626004) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832607387) (lf 112159112200268) (lf 14832607387) (lf 14832607387)) (node (lf 174830805049402) (lf 8043699252721969889338) (lf 174830805049402) (lf 174830805049402)) (node (lf 1585320401054597152) (lf 1022435873675477028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 999889283538255904) (lf 3416479) (lf 3416479))) (node (node (lf 15503515811) (lf 1135030259721961479) (lf 15503515811) (lf 15503515811)) (node (lf 14564335817) (lf 9371972922318135263308) (lf 14564335817) (lf 14564335817)) (node (lf 15638257833) (lf 124809335472216) (lf 15638257833) (lf 15638257833)) (node (lf 3277113) (lf 8191237164420267802660) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 8191291207615796346916) (lf 155655)) (node (lf 3288670247) (lf 1080989262411497479) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 9372081008709192351820) (lf 6107521091) (lf 6107521091)) (node (lf 16175145129) (lf 138003609256030) (lf 16175145129) (lf 16175145129))) (node (node (lf 5033271307) (lf 3391851) (lf 1153029269363392572) (lf 5033271307)) (node (lf 34637904994347) (lf 8412679162496524402732) (lf 34637904994347) (lf 34637904994347)) (node (lf 12396644407632368042000) (lf 9298194964217533874272) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718383) (lf 891790796242812942) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 1144008872278605868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 8486511175887282241582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 1044959918052671508) (lf 14564384969) (lf 14564384969)) (node (lf 17248985305) (lf 7674692292762348781588) (lf 17248985305) (lf 17248985305))) (node (node (lf 103364428988556) (lf 1008918473160097799) (lf 103364428988556) (lf 103364428988556)) (node (lf 17181409456) (lf 9371864826031473524794) (lf 17181409456) (lf 17181409456)) (node (lf 141302345474257) (lf 1022425978204897318) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227913) (lf 96760781733920) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3391821) (lf 990906278371524646) (lf 1335443)) (node (lf 1400875) (lf 1135039056419192944) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 1135030259721961556) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941707) (lf 7231790286609372577804) (lf 1941707) (lf 1941707))) (node (node (lf 11610988683) (lf 3449251) (lf 8560226106682844512324) (lf 11610988683)) (node (lf 96218744414351) (lf 9298185928430976794668) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 1022399588180606988) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 7674692289463813898254) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893331) (lf 1135002772535476270) (lf 10268893331) (lf 10268893331)) (node (lf 1458326) (lf 8043618184630142189620) (lf 1458326) (lf 1458326)) (node (lf 9224371956933029675210) (lf 124804904779802) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056379) (lf 999881586956828694) (lf 2056379) (lf 2056379))) (node (node (lf 1297089471455625232) (lf 123154362794068) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55530505183301) (lf 8855419042361449857082) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 15235514424) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 120958896013344) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3490135) (lf 8191291214212866113584) (lf 319495)) (node (lf 1417261) (lf 9297942734051098345516) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 8412724221582542372950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194605) (lf 990888684440387596) (lf 7584194605) (lf 7584194605))) (node (node (lf 11745222795) (lf 3539327) (lf 999920077514719312) (lf 11745222795)) (node (lf 132503030849709) (lf 837765193840148526) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063486509076) (lf 124809334849548) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 811091) (lf 1153049057485979662) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 1026919680147488820) (lf 5972959257) (lf 5972959257)) (node (lf 1126003273486450842) (lf 1080962874132299828) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701915) (lf 15234170912) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529086) (lf 8191246163922941165590) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528357404707) (lf 1035945570965700694) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821732469624815622) (lf 9372026955618059157562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65427989127239) (lf 124809065988158) (lf 65427989127239) (lf 65427989127239)) (node (lf 3457315) (lf 127558113624096) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1646727) (lf 3440993) (lf 140750642249784) (lf 1646727)) (node (lf 103915728511141) (lf 9371783753541599313964) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845511) (lf 8855446081551400173658) (lf 16040845511) (lf 16040845511)) (node (lf 15906480301) (lf 6493920524759159963662) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 94566926155820) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 1008901980485746734) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 1044959917650018318) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 6936714443421567451156) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627467) (lf 1008908577555300359) (lf 12550627467) (lf 12550627467)) (node (lf 12685058221) (lf 8486529193584326639668) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 138004279394336) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 8191246166121964421146) (lf 17249050865) (lf 17249050865))) (node (node (lf 8412526037914533249156) (lf 1144034160575987717) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 9371909871923351961676) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243913) (lf 1044959921408114758) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457327) (lf 846766894060372004) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3309887) (lf 999920074561929252) (lf 548875)) (node (lf 3825541157) (lf 1144039658604183652) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 1080981565829988436) (lf 14698520779) (lf 14698520779)) (node (lf 893003) (lf 17181925596) (lf 893003) (lf 893003))) (node (node (lf 11476770955) (lf 3375473) (lf 8191291220809935880252) (lf 11476770955)) (node (lf 61027123585063) (lf 8265123224305089069100) (lf 61027123585063) (lf 61027123585063)) (node (lf 15101206733) (lf 9372081019704308629600) (lf 15101206733) (lf 15101206733)) (node (lf 62129856913457) (lf 7305649321597894688782) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182836929063844724740) (lf 918829990421299246) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 8486529190285791756334) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008925627905540248) (lf 137998775877654) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17181868264) (lf 8560136008302017871892) (lf 17181868264) (lf 17181868264))) (node (node (lf 120958896734348) (lf 1035940073407561804) (lf 120958896734348) (lf 120958896734348)) (node (lf 17181409456) (lf 1035930175722389562) (lf 17181409456) (lf 17181409456)) (node (lf 1153045214564942032) (lf 1022424879364341808) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178765) (lf 999895880608120864) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3178833) (lf 140752253665318) (lf 1089541)) (node (lf 3959775267) (lf 1144046255204073479) (lf 3959775267) (lf 3959775267)) (node (lf 12249124497688531337228) (lf 1080990361923141716) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958091) (lf 1153006176397639692) (lf 1958091) (lf 1958091))) (node (node (lf 13758505101) (lf 3391869) (lf 140752253911108) (lf 13758505101)) (node (lf 1071953480082833550) (lf 9371981911925203976236) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6107586579) (lf 1022407284762116108) (lf 6107586579) (lf 6107586579)) (node (lf 141303419117745) (lf 7305793436785970806798) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14429642899) (lf 837768495663366196) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423310975000) (lf 8855274923874838855732) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9224371956382669815962) (lf 1022424877887946778) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711436586065756220) (lf 8191093041535610290198) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2617548835) (lf 131950455947348) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 8486511182484352008250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 17181728824) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 891820483057057824) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3277145) (lf 140752253747248) (lf 1368199)) (node (lf 33538393350157) (lf 8043591158634331406380) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854107422429315212) (lf 9371954913417183887446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 140746884055052) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731791) (lf 126452763508743) (lf 999920078051590232) (lf 2214731791)) (node (lf 11879686313) (lf 8486340039101441851438) (lf 11879686313) (lf 11879686313)) (node (lf 65427317923927) (lf 1044959917515800588) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056437) (lf 8191048004439824875540) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 1135006070465789959) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 8855401024664405458996) (lf 1548349) (lf 1548349)) (node (lf 15101321435) (lf 15234220064) (lf 15101321435) (lf 15101321435)) (node (lf 140754603163886) (lf 999920073622405142) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 55528894308389) (lf 1135024762163740679) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430036163) (lf 1008918473160163404) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563847118798886) (lf 1022431477776384068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260709) (lf 792723698129174564) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646725) (lf 3375461) (lf 999913472794427448) (lf 1646725)) (node (lf 130304812916909) (lf 8412634126500250615852) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071978771065159878) (lf 9371972930014716657754) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523751535) (lf 675618011578810382) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 1008900880973791239) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 8043744282121173909550) (lf 1466531) (lf 1466531)) (node (lf 972895731106496662) (lf 137998641659924) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564533) (lf 990882087907393556) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111115) (lf 1035930177937129530) (lf 14698111115) (lf 14698111115)) (node (lf 16980091053) (lf 9298194940028278063156) (lf 16980091053) (lf 16980091053)) (node (lf 53332690018337) (lf 1022413883442593828) (lf 53332690018337) (lf 53332690018337)) (node (lf 2105569) (lf 999920073890840602) (lf 2105569) (lf 2105569))) (node (node (lf 10847144907794660253702) (lf 1026943867054456839) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13490512069) (lf 9371927886321861476428) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 124809335406672) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375413) (lf 990895283120865316) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3490115) (lf 792724797640802342) (lf 1138821)) (node (lf 7046897705) (lf 1080990361923141639) (lf 7046897705) (lf 7046897705)) (node (lf 1663115) (lf 1026940568519524436) (lf 1663115) (lf 1663115)) (node (lf 909355) (lf 639588115048153100) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 3482023) (lf 999907975236206654) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 9371927868729675431980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948553) (lf 9372026978707803340900) (lf 16174948553) (lf 16174948553)) (node (lf 111225344864161882050265136) (lf 1153012773601722382) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268876947) (lf 981880385204600878) (lf 10268876947) (lf 10268876947)) (node (lf 846776247694688404) (lf 9298194936729743179822) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 50033349713947) (lf 1022425977131155478) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 990906277163565076) (lf 2056315) (lf 2056315))) (node (node (lf 14966513807) (lf 1135019265209892940) (lf 14966513807) (lf 14966513807)) (node (lf 13624713411) (lf 8043744288718243676218) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 1044959919931719728) (lf 811075) (lf 811075)) (node (lf 3293453) (lf 114354578456608) (lf 3293453) (lf 3293453)))) (node (node (node (lf 565253) (lf 3375445) (lf 1044931877552980016) (lf 565253)) (node (lf 12550774955) (lf 1144052852273938439) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 1144046255204073556) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056395) (lf 936825693675978764) (lf 2056395) (lf 2056395))) (node (node (lf 1215980696489771014) (lf 3506557) (lf 8560226107782356140102) (lf 1215980696489771014)) (node (lf 62125695688745) (lf 6862999539014284247086) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569923) (lf 1022420478901846028) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107209818288) (lf 8560181040999756775438) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677910037) (lf 98961684070407) (lf 1677910037) (lf 1677910037)) (node (lf 1405154423310975000) (lf 8265060178308352278580) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16980353243) (lf 124809334964250) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 891795194289520662) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11476967587) (lf 139646433132549) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 8486529196882861523002) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 1130517868296405052) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195163) (lf 1044943972181000224) (lf 3195163) (lf 3195163)))) (node (node (node (lf 335879) (lf 3440987) (lf 972880879511109688) (lf 335879)) (node (lf 90673421184014633310388236) (lf 9371756731943835041836) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027415695) (lf 8855473100950141190230) (lf 14027415695) (lf 14027415695)) (node (lf 16980517101) (lf 140746884104204) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473613) (lf 783720902088310828) (lf 1044957174105440350) (lf 3288473613)) (node (lf 16174686377) (lf 918829987132964910) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 1022407284896333838) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 846758097832902676) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707979) (lf 918836587491065914) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570810925) (lf 8855419039062914973748) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843423) (lf 138002668584992) (lf 1843423) (lf 1843423)) (node (lf 17249067261) (lf 120956614082586) (lf 17249067261) (lf 17249067261))) (node (node (lf 99517413499043) (lf 1008926172224684122) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 1135019264605585484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 1022439174357893188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391789) (lf 8560081973902582349860) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384601) (lf 3506533) (lf 122060555403320) (lf 1384601)) (node (lf 130304812884109) (lf 981879282807242796) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978771065127054) (lf 9298239996915272777818) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523735087) (lf 7674521152677973508110) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 1035922481221517356) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 8855401021365870575662) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1022420479438716948) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007221) (lf 81368021663764) (lf 2007221) (lf 2007221))) (node (node (lf 14832328853) (lf 1135009369605242938) (lf 14832328853) (lf 14832328853)) (node (lf 16980091053) (lf 9372080995515052818484) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315872) (lf 1130511269615927332) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260675) (lf 846766893925957664) (lf 3260675) (lf 3260675))) (node (node (lf 15503532199) (lf 1080987064931844192) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 9298167931624653324364) (lf 14027399365) (lf 14027399365)) (node (lf 16175145191) (lf 1044959922079203408) (lf 16175145191) (lf 16175145191)) (node (lf 3178809) (lf 999889283538468900) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 8191201136722760400934) (lf 1335431)) (node (lf 11879653541) (lf 1144040758115811430) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921925) (lf 1144034160575987796) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133264657432618) (lf 7674485122781442850828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887652990688889487364) (lf 3424627) (lf 7674737355146901635140) (lf 9887652990688889487364)) (node (lf 97318524510351) (lf 9298167914032467279916) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353741) (lf 9372081023002843512934) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363505) (lf 891790796243009550) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 1026916381478387758) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 9372080992216517935150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696388194831515674) (lf 124809334931478) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 140752253517844) (lf 1007675) (lf 1007675))) (node (node (lf 14899429518) (lf 117656670355540) (lf 14899429518) (lf 14899429518)) (node (lf 8338874188302428700867) (lf 9298122885732774887482) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 124807723647032) (lf 1859779) (lf 1859779)) (node (lf 3244303) (lf 127550328602656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3359063) (lf 120958090723376) (lf 1613957)) (node (lf 11745452171) (lf 7895990184446622285868) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 8486484176279750525014) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 6493992581253686394892) (lf 1941613) (lf 1941613))) (node (node (lf 1187983) (lf 3408255) (lf 1153049061244076102) (lf 1187983)) (node (lf 11215841098488869093392) (lf 8412526041208705155118) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486623812) (lf 1022425976460066828) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958515) (lf 1153040261392826382) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 1008905279020367879) (lf 2214797333) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 963869282075836468) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353229) (lf 140754333941786) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513899808129212) (lf 990895282181341206) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12013887651) (lf 981902372551442439) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878649892996) (lf 8855473085556978401338) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074083391570215076) (lf 1044959920737026108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 120960775290912) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79791760605869320014184452) (lf 3162463) (lf 14764458040) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 8264979109117012951084) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966988943) (lf 9372026971011221946454) (lf 14966988943) (lf 14966988943)) (node (lf 15906676941) (lf 990910674673270796) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 837764092583575557) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 9298077843139431333934) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 1022431474152505358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859763) (lf 999880487445200916) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 963872580610506759) (lf 1269899) (lf 1269899)) (node (lf 16980091067) (lf 8486511179185817124916) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 16846127136) (lf 17114587355) (lf 17114587355)) (node (lf 17249067233) (lf 8191093043734633545754) (lf 17249067233) (lf 17249067233))) (node (node (lf 125905692598437) (lf 1080983766396960858) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 8412679180088710447180) (lf 5973286983) (lf 5973286983)) (node (lf 1071983720075411622) (lf 140754334285892) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3522861) (lf 936838887815708708) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1138699) (lf 3457383) (lf 120958896029756) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1135001672419541036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 8855464099248444571744) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 792711602964267022) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 1135001672419213317) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 8855419035764380090414) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691760790363645214744) (lf 1130517865612050452) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800679) (lf 999880487445397524) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684796045) (lf 963882479369502796) (lf 12684796045) (lf 12684796045)) (node (lf 1432213954964701230) (lf 8265060181606887161914) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123710025212121) (lf 124809335046180) (lf 123710025212121) (lf 123710025212121)) (node (lf 3514795) (lf 1044925280483049504) (lf 3514795) (lf 3514795))) (node (node (lf 15503581351) (lf 1144037459580928096) (lf 15503581351) (lf 15503581351)) (node (lf 15638077641) (lf 8855473095452583051340) (lf 15638077641) (lf 15638077641)) (node (lf 16175145189) (lf 138003475005528) (lf 16175145189) (lf 16175145189)) (node (lf 3309881) (lf 1153029267752779812) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 286727) (lf 3506491) (lf 8560226089090658467876) (lf 286727)) (node (lf 3825541159) (lf 1135032458745249797) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 981902372551442516) (lf 6107521035) (lf 6107521035)) (node (lf 8855486620552901755048) (lf 127558584336488) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812062219) (lf 3441003) (lf 990900782289698876) (lf 1812062219)) (node (lf 34637904994343) (lf 8855401020266358947884) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716465226405969936) (lf 9371981940512506298464) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958063) (lf 936826793187606542) (lf 1958063) (lf 1958063))) (node (node (lf 1220629) (lf 1144008871808172039) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 8855446057362144362542) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384921) (lf 140752723279892) (lf 14564384921) (lf 14564384921)) (node (lf 16443580633) (lf 7969840197942238478356) (lf 16443580633) (lf 16443580633))) (node (node (lf 120956615032972) (lf 1008918475777507404) (lf 120956615032972) (lf 120956615032972)) (node (lf 2097340) (lf 963872580610719802) (lf 2097340) (lf 2097340)) (node (lf 141302345441489) (lf 1022431475763118118) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260681) (lf 936845484885409824) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3440973) (lf 8191291208715307974694) (lf 1597587)) (node (lf 3154485291) (lf 1135039055815114759) (lf 3154485291) (lf 3154485291)) (node (lf 12248998395249496195084) (lf 1144037459110920276) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941675) (lf 1153002877862707212) (lf 1941675) (lf 1941675))) (node (node (lf 13758472331) (lf 3187075) (lf 8560262135479863541828) (lf 13758472331)) (node (lf 792729753094504590) (lf 9371972904725949218860) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 6107603027) (lf 1022401787203895308) (lf 6107603027) (lf 6107603027)) (node (lf 141303419314385) (lf 990895281644470286) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1253527) (lf 1144009971790233646) (lf 1253527) (lf 1253527)) (node (lf 11946737814) (lf 8264979113515059462196) (lf 11946737814) (lf 11946737814)) (node (lf 9224371956933029675162) (lf 137999044313114) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 1044917583901622294) (lf 2072701) (lf 2072701))) (node (node (lf 158336117121048) (lf 125353251864660) (lf 158336117121048) (lf 158336117121048)) (node (lf 55531042054213) (lf 9298140900131284402234) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 16846127160) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293461) (lf 999902477677985824) (lf 3293461) (lf 3293461)))) (node (node (node (lf 581639) (lf 3178841) (lf 990910677089189936) (lf 581639)) (node (lf 24741897609229) (lf 9371729710346070769708) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 8486511197877514797142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 8191147079233580695564) (lf 8389501029) (lf 8389501029))) (node (node (lf 1433743) (lf 95666437472263) (lf 1044956073788506192) (lf 1433743)) (node (lf 11879702697) (lf 7896044228741662457902) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 138003474382860) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 675621310113693716) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 1080962875541815348) (lf 5973155865) (lf 5973155865)) (node (lf 1126003273486385306) (lf 1144013269855010868) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 69825498701911) (lf 16844783648) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544902398014) (lf 990906277297782806) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 55528894275619) (lf 1080981567239487574) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504451858438) (lf 9372080998813587701818) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 65427989127207) (lf 138003608223806) (lf 65427989127207) (lf 65427989127207)) (node (lf 3178789) (lf 17181671456) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187973) (lf 3473761) (lf 999907975236206648) (lf 1187973)) (node (lf 97318390243469) (lf 918828887621337132) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966907023) (lf 9298167939321234718810) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007367613317292) (lf 7674512145478718750734) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14026940557) (lf 963864887183458348) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 1080959575597416494) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 140752723230734) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 738671706910261268) (lf 8389566549) (lf 8389566549))) (node (node (lf 14698111115) (lf 1026922978548154426) (lf 14698111115) (lf 14698111115)) (node (lf 1548469) (lf 9298185932829023305780) (lf 1548469) (lf 1548469)) (node (lf 2089183) (lf 17180680224) (lf 2089183) (lf 2089183)) (node (lf 17249050849) (lf 1153030366593335322) (lf 17249050849) (lf 17249050849))) (node (node (lf 8412526040113556504708) (lf 1144034161046044762) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 8265123241897275113548) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227529) (lf 140754334302278) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211569) (lf 7231970443788607258660) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 1044956070835716132) (lf 286739)) (node (lf 7046766629) (lf 1144039658134208519) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1135024762163740756) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 1130531064717836382) (lf 892971) (lf 892971))) (node (node (lf 13624254603) (lf 3408241) (lf 990910677894496316) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 8412697176895033917484) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16174948557) (lf 8855473108646722584676) (lf 16174948557) (lf 16174948557)) (node (lf 62129454063665) (lf 7674584203072756809742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981044251920580612) (lf 95666437783598) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996995733) (lf 8855464071760653877294) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 1022408384944848918) (lf 1794139) (lf 1794139)) (node (lf 17181868248) (lf 999880487445446676) (lf 17181868248) (lf 17181868248))) (node (node (lf 10403111055) (lf 1080976069681348684) (lf 10403111055) (lf 10403111055)) (node (lf 4765294659) (lf 1080966172667183162) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909264) (lf 1022431476434206768) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195149) (lf 1044931877552914464) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3211601) (lf 936845484885475376) (lf 106501)) (node (lf 3959775243) (lf 1144046255808168048) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 1135033558256894036) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958059) (lf 792710503452639244) (lf 1958059) (lf 1958059))) (node (node (lf 13758734477) (lf 3416479) (lf 1153043563551637572) (lf 13758734477)) (node (lf 1071952929991475342) (lf 9298239971626505338924) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14698602707) (lf 1022408384273760268) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107210014928) (lf 8560172033800502018062) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429642899) (lf 837768490630152199) (lf 14429642899) (lf 14429642899)) (node (lf 171527639564328) (lf 9371783757939645825076) (lf 171527639564328) (lf 171527639564328)) (node (lf 123709890977997) (lf 1022431474957811738) (lf 123709890977997) (lf 123709890977997)) (node (lf 1711436586065690684) (lf 8191102048734865047574) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2885984291) (lf 138546787287045) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342723) (lf 8855446063959214129210) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307766132933) (lf 17181925432) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277079) (lf 120959432949792) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3342681) (lf 8560289146082511536176) (lf 1630343)) (node (lf 33538124849165) (lf 8264952087519248678956) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898083468) (lf 8855464093750886432854) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 990895281510252556) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 131950321729543) (lf 1044956074325377112) (lf 3288473615)) (node (lf 11879686289) (lf 8855274920576303972398) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 140752723214348) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 738671705165398036) (lf 2007267) (lf 2007267))) (node (node (lf 118757524684948) (lf 1144013269854748677) (lf 118757524684948) (lf 118757524684948)) (node (lf 33539064504365) (lf 9298122882434240004148) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321435) (lf 124807723647008) (lf 15101321435) (lf 15101321435)) (node (lf 140754603163870) (lf 140752253534230) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 55528894341157) (lf 1144031961552699397) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 1026932871938080844) (lf 15503777987) (lf 15503777987)) (node (lf 108202919607636519910162470) (lf 1022435875822960708) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3162407) (lf 6936768495413189017636) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253521) (lf 3391845) (lf 1044949469739221048) (lf 1253521)) (node (lf 130304007577741) (lf 8855355984270085161004) (lf 130304007577741) (lf 130304007577741)) (node (lf 999913480043151502) (lf 8855473103149164445786) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584210991) (lf 6124994650483552600078) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 1026915281966759980) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 8265105211006091182126) (lf 1466515) (lf 1466515)) (node (lf 999917878962077846) (lf 1022407285298987028) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 7852433461) (lf 1153011674492731412) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698373275) (lf 1080966174076698682) (lf 14698373275) (lf 14698373275)) (node (lf 2072765) (lf 9371981916323250487348) (lf 2072765) (lf 2072765)) (node (lf 53332689952801) (lf 124805576065060) (lf 53332689952801) (lf 53332689952801)) (node (lf 17248952545) (lf 140752253567002) (lf 17248952545) (lf 17248952545))) (node (node (lf 96218610196643) (lf 1026943869403299936) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027399367) (lf 8412724216084984234060) (lf 14027399367) (lf 14027399367)) (node (lf 15638257893) (lf 138003474939984) (lf 15638257893) (lf 15638257893)) (node (lf 3424565) (lf 8191201135623248773156) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 8560081975002093977638) (lf 1204357)) (node (lf 11342766245) (lf 1080990363466727526) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 1035947767908483156) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 6493893502061884063756) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 120960238354494) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 8412724198492798189612) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16175079633) (lf 9372081021903331885156) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510795824) (lf 792711603501269006) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12147925139) (lf 981880382318559239) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319574692) (lf 9371981913024715604014) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12765696389844703002698) (lf 1022431474689376278) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1024123) (lf 8560226080294565445652) (lf 1024123) (lf 1024123))) (node (node (lf 10335993998) (lf 1144026463994478597) (lf 10335993998) (lf 10335993998)) (node (lf 14161584323) (lf 8265105217603160948794) (lf 14161584323) (lf 14161584323)) (node (lf 811043) (lf 140749300326448) (lf 811043) (lf 811043)) (node (lf 3326221) (lf 118753161838624) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155205) (lf 3424597) (lf 140749299974192) (lf 1155205)) (node (lf 11611234443) (lf 6862972516317008347180) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 1144052852273938516) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056363) (lf 120955674558476) (lf 2056363) (lf 2056363))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 8560262136579375169606) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 7527082325669036064814) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698569875) (lf 124803965501452) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 1153030365788028942) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 963869285229969460) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 8855355988668131672116) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 1130525562596212762) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513900345131228) (lf 120956345843734) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013838499) (lf 139646903238740) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 8855464078357723643962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 1022435875286089788) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244315) (lf 120960238354464) (lf 3244315) (lf 3244315)))) (node (node (node (lf 204817) (lf 3473755) (lf 120958896013368) (lf 204817)) (node (lf 90673421238059478307651596) (lf 7527109346167288709164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966988999) (lf 9298194958719975735382) (lf 14966988999) (lf 14966988999)) (node (lf 16175177933) (lf 1153029266142167052) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 810742494416699397) (lf 140752388325470) (lf 5435957261)) (node (lf 16174686353) (lf 7896125293534955274286) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 1022413881966198798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056403) (lf 936830091722489876) (lf 2056403) (lf 2056403))) (node (node (lf 1270046982567772170) (lf 102260219002885) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685107381) (lf 9298140896832749518900) (lf 12685107381) (lf 12685107381)) (node (lf 17114603743) (lf 124809065988128) (lf 17114603743) (lf 17114603743)) (node (lf 17249067261) (lf 999883785980084250) (lf 17249067261) (lf 17249067261))) (node (node (lf 125905692565667) (lf 1026940570734198874) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1144026463994544204) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999238) (lf 1130525565414785092) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3440941) (lf 1153018272636338212) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3539301) (lf 127558113624120) (lf 1646745)) (node (lf 6936768500368374268044) (lf 1008900880974118956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978770662473870) (lf 9372026973210245202010) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194343) (lf 8191029986742780477454) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 1035922479140667399) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 9298122879135705120814) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348809) (lf 1022424877485293588) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549861) (lf 936830091722686484) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684845197) (lf 1144016568860000314) (lf 12684845197) (lf 12684845197)) (node (lf 69823216705583) (lf 918836584202731578) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457250336) (lf 1022425978070679588) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293443) (lf 936838887815544864) (lf 3293443) (lf 3293443))) (node (node (lf 11745419427) (lf 1135030259721961477) (lf 11745419427) (lf 11745419427)) (node (lf 14564270277) (lf 9371954907919625748556) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 140752723771472) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211577) (lf 140748494716964) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 999890383050096678) (lf 1204363)) (node (lf 15637749925) (lf 1144040757645852679) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 1026943867054456916) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958125) (lf 990869992742436876) (lf 1958125) (lf 1958125))) (node (node (lf 9887797105876965343236) (lf 3473779) (lf 1153030369411907652) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 9371954890327439704108) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 9372081028500401651824) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 936826793187803150) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1252013892092182534) (lf 1035923578652311559) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1098981675319459988) (lf 7527109350565335220276) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 104576584825607806998102042) (lf 138003474464790) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 792716001010778134) (lf 2072827) (lf 2072827))) (node (node (lf 14899396750) (lf 119855693643860) (lf 14899396750) (lf 14899396750)) (node (lf 1613893) (lf 9371909862027747311674) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 124808529051704) (lf 1859747) (lf 1859747)) (node (lf 3293455) (lf 17180327968) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3408215) (lf 7969876242132420296752) (lf 1105927)) (node (lf 12550758563) (lf 8264925065921484406828) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 8855419057754612645974) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 990882087370522636) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745239183) (lf 3441023) (lf 990910679236673616) (lf 11745239183)) (node (lf 91882494582086001678942224) (lf 8855247898978539700270) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544182333624451366932) (lf 1022431474018287628) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974947) (lf 999920073085534222) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 1008905281637974068) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 981883680853753908) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232520908) (lf 124805575901216) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9335178535360133824700) (lf 8191201127926667378710) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8338730055520019054755) (lf 1008923973201428566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 9298194943326812946490) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130531062436134972) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 999917870841004064) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1106053) (lf 3318163) (lf 122052099424312) (lf 1106053)) (node (lf 103915728511147) (lf 8412553061706957799468) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730767) (lf 9372081014206750490710) (lf 16040730767) (lf 16040730767)) (node (lf 15906676909) (lf 999920072951316492) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956877) (lf 837764097616855084) (lf 9731956877) (lf 9731956877)) (node (lf 3557187619) (lf 9371864819434403758126) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 1022435872199081998) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 1044916484389994516) (lf 1728691) (lf 1728691))) (node (node (lf 1532059) (lf 981886982274367546) (lf 1532059) (lf 1532059)) (node (lf 12685107381) (lf 8855446060660679245876) (lf 12685107381) (lf 12685107381)) (node (lf 1827035) (lf 124809468690464) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 8191102050933888303130) (lf 17249050865) (lf 17249050865))) (node (node (lf 125906229502117) (lf 1135026961187028997) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 8486466156383682871372) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 1022431477910601798) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 120957285367844) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006739467) (lf 3178857) (lf 999902477678002236) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1144008871808499756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418129) (lf 9298185957018279116896) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958119) (lf 78069083930638) (lf 1958119) (lf 1958119))) (node (node (lf 10403111059) (lf 1135001673023848492) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 9298140893534214635566) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210438467608) (lf 1022435872601735188) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800663) (lf 1044916484390191124) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832279693) (lf 963882479503720524) (lf 14832279693) (lf 14832279693)) (node (lf 174830805049390) (lf 8486421110491804434490) (lf 174830805049390) (lf 174830805049390)) (node (lf 123710025179345) (lf 1044959919126413348) (lf 123710025179345) (lf 123710025179345)) (node (lf 3383707) (lf 140748494503968) (lf 3383707) (lf 3383707))) (node (node (lf 8486285992611741450374) (lf 1144037459110920199) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 9298194953222417596492) (lf 15638143177) (lf 15638143177)) (node (lf 15638241481) (lf 1022439175700070488) (lf 15638241481) (lf 15638241481)) (node (lf 3359035) (lf 8191246171619522560036) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p31207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4c03d4ddd9bf218d401e803708923774668842313111f2e45187ca94232834508807aa3c71b348f0c5fd0e19477e071807aa3bb0b5c16a807aa3b743a4373860d0e5130b60af8c2c90132024408885a9083229442050eb8cda152437f90eaa3b303a403d487d902220223a8c89510f9155e2ab8750a3af0f4c2eb48b991721ffc3a2c7190e8a1b0c19d51d590c615d28e9d1171155474634982b10551473e25485430a2d47364578862a3670d6c8d951cb8dfa19c43a151c98caa1d9439c51c7881211128e2c3f900f5470e3e09141a28201728e0c7bf0ff3228c3fc47fd90be1ff28dfc4a909b546f632b86ae90a719b442951bb8cda1d0a33ec67d0d694626444861c85e31c9436f82f105e64624296477b8ef622b28dcc2eb22cd45be38d84030c9a45ba3bfc77f236f22ac39551b38e4a08ec1a351af818e11ca429c71b10a646cc8d751a3a34621028dac665015e09f28d9c8510e861dfc35b88ab0e5146c645d8850a35f1c6c28d85190c2645fa3a4c7190e9146b61e990d890d319ec35748538e2e22e445e877f0ef622ac42991ac8efb1df443447fb80ba1fec19a51ad8a36146430686bb0e5145ee392917aa357057c8d351a989ea136a8d3c35b22171c9488551998c9e46643a151a582620caa8d1c8a5117d468620a84110055467e38c872922ca467638c86fd0ce21d122e8c5930ba1466e2cd867f07a617728ccd1650e5d465e10d82170b6d46562cd859f03fd43ae875874291071dfc441861ca3271cc48c8c61d115622ec441518f85960e2242cc77d10b146364578852a31710648c4c4170055461e207840b005546163a190eda1da214a04ac0950736040c01551838bc217328c0d161117d45fe3608742a2fb16742cf802aa2f70d6c1a35179895e156c2964829912a20a229bc5370cc21cf28bbc555033945d63499173915a22bc4475171a1c622328aec64522ba1a4c3ef88bb111945be45e877b10a622e43bf88ab0e521aec28b516d8cda45ae38c8744a2d302cc238516782620c928b2d14b1171458e36f84f0a2c3229443d515f84560a428aec22705660a423aec75d0c39456e43e8895108545663a591470521455e30e8857112a22228aac0af04fd454e25284d68e871c643a1515188f21a428a7c8511176208a8a6c851229722ec45547e5912a1f928a4c71904560ddc14c874b228f1f9444a88c0a28b03dc08d5143866601743fdc7fb2283222c3c3410185de1b8408083248ba701342e982a103fd0c7e01d82170366079218ac3150da60c7a89fc7a3227b22a43de40fd81a6068a07dc0fd01f61b8289dc003000a055a89cc2e5068544de17183249f1f44dc7c282151f1d44de10882131f3944d60d981e29f6b0134118823303fd3ec632e86570c0d3eb67d68fb507b23ec27d6c3df07ca3eb2899c1b9048544c639282350c7544be204863aa25b0844196512b82e205dc76a51298d4e1282893c04f07e601ea3e4c8a90f91449639086850e99448e38f865b0dee1ce2890c3fd00f5447e88f873111561dfc3ff889906761864365511f8c16183c365833b113a2294401511d80de143288dc4a509ea135a0b6c68708ed05ae0b5816d0055445e45d87fea21b0bb40f88322a1eb049c0cf50f1a20615ca876c77b1179437e09881a0a1b7436c2964c8f879a00aa637c725185b08d41ac834697fb031c1554a178b221bb432590f4942704c4275473399361ccc455877f10a222e461690ed0e32284c5fe8b1318de129c8868a1696271c8c2998b12942743b464790e91425323e2018a1398de058450b4733a22e326464d87330e32437c6168a130e5219345fe4a13815e1994373872d0e520d343238c8f21e22dac0ef827f046a284c5de50f1869a0d445de872502be43c288bc6f1222d446642884a707521dfc41a84bca22f1ccc88ac3750cc6444a876c54121d92aa629a81610e3e2aa2880c4f50ae52c4e0b08aa98abe104c294473395522c4c64c836f22021bc48898733070d444e38f87630e7144462cc85b4a2170bac1a251058f5a228c3ce510195522c4c64c90e186de440286ec38303823156158825296272c4c3bf88ab19361c648704b139936214445c910521da442a50bd10521da1c6450b911118aa1bfc3a190dd0cd219d46378b130e46104c063852d08e611dc25a83ef07a94446882910f8262066a876c5450a8e31bc62a872302c243b2885cc9b220a1c6488586c10dfe3154098819b221b05440b0851918dd442e88287190e8619d458980c721ba31bc884c1610339437638c87430c264372882c7190a82157c637856518aa1bfc2549104a20f031c0ce51058e86184c28b5103a1c62182880c6f10e3e1d8c39d4a13942e284c396872906a60d4431e86470c9a2aa45b58c8f17fa02bc37a859903be09fc18b831f0b7a08cc11b80fb076200aa2acc723095e15642098524a1ff1c8c2578559082614b287ec6e90c9e0d5439550fb8e321d1c3a486b70c121caa87cc8bd100322bc40050f785ba0cea87ac1cf0b5943ce38c885110a61dfc3bd88ab117a1ca43048742a1e308d41a350ef8f32229c41650ed882612bc29650eb8c3a22f43aec8af11091d46390875d0ea143a638d90e7894e145a872c39307da1bcc1dc50e3917622e2870c64f0e52437e3738c2ca1bb145c2538c2ca1b712d425b802aa1b3166c34081fd0bb9) (ReplayFast.packedGroup 6 0x48c200ec03b003916d632985b4858b19641625195809a4652892c75b2249439601e90e4a49309341248e408ee31dc4009524787aa16741cc86e0a48b1b840829240a48712c4259802aa48318cc92051fd828200d48fe52418c62025c8be523f803e12e291ec18d0312022c058523b8ce2173291cc6cf0e15484e2cd81fd242548de38d871d174d48d632581cf04a548c638d871918f1475e33d859b0bea475a917c6fd0dfe315a509c553142548ae27586d10e1d2c5633a86711629489e7d785a51ef1486e20a80c3012d48062849200a39b052c38751938cf61024239401d80c600740f247e18cf6123c35a477f824e0c92395c7170efd127e90580390076464c24f87e1243600f42da922f0cf21cac4848941125a25443238d758dca315611587d88e57127c33c87e1243648bc01e85b50dd235d4327872b123a259c50682270fb30ddc915472b893e1f8490d922f1aea073c3ec890b04521caa3ecc7e1245e089c0e7872b8c9e1ba438b872b116622543ec8c55071535d601b803b244e35d2456d1cd1159489e33c921b244e48c41bb890524670b441c54d759aea2352918c037007635d446f522f806e00ec1a6922d141624b41aa88dea45b0b44140522b8cea22e638b88b8a45304fc8a15227a43600dc01d8d750dd21c5c01e85b511aa237c47790f70c8e1dfa912c6d109c21c3a90dc05f00d6006403680692435488e2ef870ca36f1b943238717236d48863728647243f1c5c395521d8b36484a90dc2eb06460c948ca81ff0bea19dc35787130bae139c24b850ca4331fc490bc8950fb1485633d849708e91cb638b872ca1ef08ac87b52138bea1cc2908c25f0c75483690681eb05620a42907c67b092e1ad2906c5f50cee1ac28a5c4a90a92146245cc72b229622e23ffc5490e851dfe3bf87fea3fb12ec8fe44df89be1b826bac2d11ae91f863f0920b85960e2a1afc03900760b941af831c9bbb0c14439c873112a1fc2162c03700760b14118827a8fc300e401d89251bba1f844a5919386ce0c523f0c03d0b6a28243f085df07161bb42c882b105a223fc32582270b5221c445287d704a645a61a68386a29f094c88fc871114a1f5a6eecddd21cf252c69ec6f51a79377601e85b51412073c47f82d1007600dc6bac36b050134f601c803b05c60c6a3efc8bb0fbd33e60e78d70928b34f402e488980ba34f4051487b87523ff2428c10b228519e633c874c8fc326c401e85b5141200ec33d86b10d5e123c4ca83a91ffa00f42da8a090e1a1bd44a581cf05a223fa398c6770bb11c5642888bb10c215ca2e5d14f084916d62cc86f30bfa16d224fc49f006e00ec6ee89450c6e172c355827b091e17d42c887230e421c5439287e10c921cc44f08a3312ea286447f8403045219c430e8889112a215c24b840313f2151487389b08e6319242ef85910e461c8438a87250dca1cc443d4cbb912a21ca3f0c999131a25544ca88e113021bf43388353110a125c4c145cb893e00dc01e8ddd0bea177c4a285910e461c8438a86350c561c9435a84490b96191c37282d105961f8443d48858a8a466243dc95911ca25ec4db89a9133e0d4c11486710806464a3f0c6e5007200ec39187210e2a1b6439286cd0e6226644c6895511c2260448686fd06a6129c1bb911f05ba0c6c49847318dca191c01c8037007600f42c887150db21b341d485a7197633e46ba8871114a22c4398834d049e0c0c18e88d88b970ac42c889e1146625d450c89950dfa19c416882cb0c92100c47f892504520ddc30e8887110a2294457887b0fc2172c14a83bf22d1172e33885caa41320cc44587c08f0b228c3c2805ca40f12248f2d1e500b9481643888a51161480e27184e7033d1ea645387a8a403142c03d489b915e226c36547878f0e01728ffc1a523c347843d651fda3ee043c42487a391521e8a8fdc35114b947e652a835114c947de1f18500a3eb017404e8d3d9a121e0a668c7bf035525a60778120893f377430289690c56334435a86cd0e1e1b6439191ed093e34f28f9cc8d23e3319c2a48c4aa27b068c3c7d13d0f1d47be1ec9142893f142c24f807aa3db012c026832aa3d71bb444ec8a5113a1b2a425c8a310951e664538798a3d306948f1c84b23c3228c3df4cd199a21b34387515b8e02135c8ad85ca9a1322a43c74cd19bba1aac4b486350c5633446844dc1829636be36c83249a131b648ee814b06493346024804f08e1282e1a9835111b1251636691e1128925a631586cd0c061abc1fd870a928b342466886cd0e1a18143018dc112d225141a783511b5e2a924b4c72512d20e324a2c6d90c6e1b344a28319007247a450591e2a3d30d4c01c8daf11e6478e8ee838c9b5f0b441c64945928a2d9c4a0835300f6477452880ab04f9342666886d90e4a1b346ee85fd1b821c3c6d7814d0632342417e8b6716520e341a982d114a13776366870c99a335ac366870f23c618ac66891e90d6a3774366870d0c06181431a862b05ae01ec893804908e147a63918e0d0b02123c29f4de78a8a30ea668c6cd0e1a180c38791e30e461a24034850b029a34240188cd11a7b123c29f8e0c99a337e406d8e0d1bf21c8c31a853f02f6106c0c18d3d19a2112404083b9013e0e4c3c78de711520f6c4178486a3cf0e7c25e496992d2259c8ee47878f0e043c44587a4a3cb1e14451883085a7)) (q (ReplayFast.packedGroup 6 0x1bfc3a3530583fa0caa981c64d0e5d4c0636086130a2d4bfe46188b50e921d1c30492fd8d6e1ca297dc2eb0dc14a36279928c915319d4454434385d60d0a97cc67f07a6175a97bc1cf0dda16a297ac35b070d4bce1a88892a5e30b8c92f52ef8e06175a955c35925554bb6373872ca5d71bc438752e98df20da439c52e785da07fa972c2e3062d4b8e11882aaa5c3034c05152df86a22afa96ec1cf060929be3268a6ea5b7191c3278aa2a5b3129c28c52d7875216b2933c6fb24cd4a8e33f92a28c2f185c28b52d58c9e1ca2969c6e716890e261618388a5a3193493252cf8dea1c3a966c1df0b6d29be3278a6ea597177c2ec5139847644e2964c6e90e594b1e057866504620b0c13e52c58f8622aa961c0db2387470c0d152c186ce0e1a95fc6830e9946a625291a8a57b1a0c3a952bb879e00aa95cc06f094149be1b0926ea56f1e8c3c052b583be4ace32f85bca5631b9c926914d11754abe11482dd06794ab625284bca55708d41a1452b881a14cc29552a98dce13d439688ad0ae947968f28486a54f191c3728728a54b14f439f528f894e4a3a951c3d308d94a8633f86d107a6175c38384e8a53f1b9c37f84f5252a15d289cc35722714a761cb83b4a5371994057844aa1e743cc28b860d0c261ca48b28742a533496405f82aaa52f1bbc44e528f8dce228c8798517117a4a3a8d1d1a309b54a5643188610ef6438c949c7290c121d0a948d0e30a2e4a3e3098742a51b177c385528b90b21462944c36f0e794a1e8b2921ea50b0d6c7f952838d02175a940c1b703c149fe41d88b4a3b7476c45a527d875212f4212927b905220e293cd18d0a2d162629d8588a4ef1b9c92652758756203c02e47378cb61bdc39b43b38cba0ecc8885273913622f2938c3a922a9473e37891cea4df08d41a4526d89ea475645191d4a4d708ec1a1451ba4ca146a934c61f222143de32490f6a2ab455445d526783be0c5a932d14d243d498e327921e914746343bd88a2a4c30ea427a84a50dd612f292fc6f506311cee29d873aa4bb189439b525b86de1cea29bc36f0a6d496616482c700f5495e201886ea4ab0b7419f52538b4e494625e924f907621d2926c64d0e5148ee3269199245b453439451db8efa15ca8e7c6610a7a1cda8ccc4a92313100c28b515d843a07a28adc6f10e1945661108606859f0b3c166807aa2ab12f441b885485831e0c3f582c0a29719348cf514986de1ce287bc3a90b4d43ae115833e88df18b423750db87260f524b4c143228522ee20190e8911300bc44448af8e3243aa454c71922b1229e38b9198914b164c8ad48858e2e2212451c71723b52286159915c913f1c8c86d48998cea452244ac5932475224e38e90f69117010c4b448878cb248b2440c2eb064521c638c914a90df1c6c8e7486b8cca45522e7c5930b9d169e2c885a6821b00c408641d38066074a0e8c03303a10eb601a83ac875700d41d540a1805e028204ec02f0139027e017809e814700bc051412180860482091c0430245047e021811e822300c408840b7808202da05ac041016902e602080b8822700c408941ed808a07b2087c031021d0f0e02383c2878b011c1e243c1808e0f021e3c047078d1d1e38c87468b9b164c2e647d5915e1f52412c8af104920f6457886e8f8722ec3e1478b91761e2a3c4c8bb0f1120ce45d883c8eeb222c3ba4819911620623e6c88b0f991e4e44587928fd3222c3f4481f911620ca40ec88b103d1dce4518772902f228c40b47d191461f423d6c8a30f592046451881c8fe720443f947dd90221f721c8c86b072121164358844907721ac41d482b90d620aa42fc895231106c644a81b090bb225444947ef914a1fba41bc8a5106d206e4528870901f203c40d484f901e2202410c80f109d20564078820901b217c40647eb90be1faa3dac8a90f691dc645387709027229c42e480b914e202a3e7c8a70f9d1b2e45086ca8f8b227c36547c391321b2a30ec8870c390e4640a83908f17204c1c841b18f8a06c23c4c7c3036101763c5805c8f071e2402e47818f0601723bcc78100b9004e3bc80128eeb1dd400947778eee004a3b9c7730025492e1d486490dd610ac04c827f038216b28c1c66b0b26460a19dc71d06750cfe38e833e867b1c7419e47298e2e1ca2397c7170e5d1d2e38c874a8a371c6c28d451f8e36147a28bc71b0a2d146638d85188a3b1c6c28e45a98b2216a22d5c5910b5516b62c885ac8cf31c8433c47318b361cc28c9c48f23251f8632b87e0985b1c9461651c98e3e47222e9c2190ba5465e2cc9196a28b00e48a245378e3e14da8bcc72322f144e63929138a26b085c89a41ff809a07fa1eac04f07a91d3e390874e8e9b1c843a647538e421d4a0f1c03b03c514a639185288a4f1c8c293434b8e4a0d2a296c7230a59149639185248a571c8c295473b8e3e1cea0dfc59f037d0e762ce839c8bbb166c2ee40b1806e02c208dc039023516de2cc85b68b7716642dd45db8b36176a2ecc59b0bb1175e2cd85d683c300ec0f041e9807607a20f2c03b03c9079e01d81e6876f00f41db43b5807a0ed21ddc03d07750ee601e83b8877b00f41de43438e4a0d0a1a2c72506890d1e392834686931c941a450fd8e2e43f22dcc5990b7116f62cc85bc8e7f1c7c39f473d8e3e1cf239cc71f0e711cde38f8736a46f1c5c91b52318e2e) (ReplayFast.packedGroup 6 0x7fa12dc20706590946128860f04b551163fe832ca88704dc07a91ff023d4486106832ca23b01cc88e41d3840606b40e941a5834a44fc0874cc381d2448241ec83d10f132fe65f8571198537160a183309b8737142b88dc2a88302448be543f8752376299ec0cd267934ce69985711a5d50ee319943aa6bb012c026935ca87b367c2b88da299df33bc6b78d99060633ca66ec0cd19b950ee13f942504f950e667581411aad50de1ba866322271b3c88940a38846035c051543585fa04fc0865433826a50c6077811ea85f1f243fb832ca7f34fe46ec83e11be950b600781d0a6630c0c9984cff828a04f467f542b8f4a043a6b8c03b006e09fa13cc6330dba16642cf86cf04fa09e475e8d70a853034ca13c081013950962cc859f26a535c618c81e499df35c467a82fb19dd35c617e82ff1ae1508e6d985711b6d4fe61f483e51b9937fe06980db197d0afe34782be9be30fc49fc4d5f9be2355c6af856b1aa537c66ff8de90ada37c26ffc5710ade37faa10ccff0ae233eaa0fc0f123f950760698081013a506e3c781a4a8333ec43dd5417a22e1fb2a0acd9f1b3a108c65954138b4a353aa08c1370241345602380431a29503e36d84ed08ae13aaa06c0bd08e5502e6ad94099bda15c46fd54078c361472a02c5990b3e087c0f252538c920ea4929540388fa0ea46e654019a9e12ec6ab53ff8a864ff62548518a7f716642ce83b8a7f3166c2ce84e307a90afe14482be9d7b00e475e53f78dba0c929fac5e127e735fc68282ff1b554fc62cc859b185630d42f08c30a7df16642cd806500c6181a9f6cd6f0b4a36729c4c0e727114b366a28d3f05fe33aa762c21903fd3af607c808b22f93ade2cc859b00ee01d4303474d8d061d32758c6fb25993a8e2a48545172d39e65ca85471741250e02189431cf13a5630f862705553a4e18f93e71cd7197c8884ce986ae442a4a1cce90dea011474a8ea319d2011c75b91451cd63a4c75e90e50de61c1c758831f12863b12749d1451cd63a8c6748e9309764fb47584e93808a3a5449a82ff1d261bcc18f53ed99d2011c8728eb6a48f0e4c1dc49439d260bfc2d2894299d3011474a80471d6e33a438784e707e2012c190870d0baa491a9f5c5d50e154fa673582ff1d4545160a49144a7cf06cc0f053e585d60c9255ec6e90dca2af29f1c1e5063e087c2ec53e18b7a087c88853df8cba0ec42de53dd8cca09fa977d2ef0dc10bc607280e9089109061c386ad070508fe0b7824102de08fc1a542418dbe0bc211fc639047e090444f53db87524f0a9ecc2d10d614f5e33b85f50d5d4b4637f84a921e546669689198a50f4a1c3a153d58de247223a6c75b0e994f4e459885d0d210bc6296841905e11ffe37f87fe99a31e1466853d182de0d129e7c6fb03be4f361b28316a79707fc19147e781aa0af404e8d090fcd4f2621284790d5d1f1642f87c4a78f140c38753c59976215a9e1c5a7084a4f06415887483d3087c0f453bf8bde1c429dec2e30dc14eee3368643277311f434853b784520cea9dac54523954ece2ef82b10d2522be20188aea76312348e353af83be197c13c53ad907a223a9d5d0e322d54ea6174811706314e9e32e8445089a444407386010bfe01ea9d2c5e10b4d4e8e08e8324a743438c3a1539f8dd24e761a8921ea73745c43a15399895e14aa966c65f25994e5e3738728a72b1ccc64153938c0a127c03d53918d020aa2227c61f0c5a1122223c5dd0c0d110e2278625088d10ce22184330c754e3e086938d865a44be3fe87a683af075c869c65f0b6d3ec63d4811e9e8b00bc06b87788fd71bec2de47b387e617547d8912e88eb20543d9446f88de11d23c1c04700863d1215fc7830fd60afa407c57121a51e5e1d5880f0f2d4e2e07484a0a71310f4250538784421c4a9a8c64126a14e161ef8784a7070b8c19151638262458c8d253818d0207f42ec46f98df21cfa9bfc431087e18ea9bec20d0066010c09c9140a6f71344090444b8812112a9bcc4e30a194dde026804b06514d3606f934ca6eb06dc0f253738b0214329b8c65d26df1bcc2db536d898e14323e5c7cb0f2202729b5c0f1021d4da61c983b4a6cf1eac3d1810ea6cb0e4c86d85ef07714d7e03f935e8f3734243cd5319821a4c64090536385de00aa9b0c07f016d4d7e05a935f0f351ede07a815902421eb43db535f9a12027a3a2d0e3222e1d129aec6dd064d4d6e38e935b10be20144608744a6b71afc3639359a2d64d5e87c833aa6ab104c2af852c991f490c99b84e9025a323a9a9c21d03c94d468ba8728a69f468498b533d826e4cf407a879d0f5a04828e2c03d23894d3604480b0a697102429c929aa12312a42528c1aa1134244844856f1f454d262a3854918c14d1e304916aa68b48142d353438d860cea9a0c0f5023d4cfe06780cd1f0d4cf604380b4a677036c0688e7ca67300c401a80331dd14cde92184eaa66b1b7c275533384560a5286dc3ed21b54cc60d681d0a65f099c0f14de798a6379c622532d8dca467a881d1030aed4cae2ef8712a653193c39752fb8e4a4bea993d1650e5d4c9616f81c306114c8e8b2872ca6431294260531f8cfe4c760fd85dca637043498cc7a30f554c5e33f863aa62b19d43a543078fde0c1a989c20f22814c463739262a61f192496b530d8f261e92985c39909714c26201842aa60f))) (q (q (ReplayFast.packedGroup 6 0x1c42aa2c04d009e17720dfc1c1037d550e0a8951eaa8322c4396553f83660c9aa9ec1b303fd10a623f80d30d2e184c214547d8102034ca3e531ba636047aa9dc031006a130aa9cc65d0b7120b62a58813105954462c99510a9a70bb4a695537882615342945535882646baa99d1352705493e92785acaa631bac321950521ed54be26193092a5b041ca95c099030954a61d486eb0b22100c3218cbb1052217c87b868b08494b9637a92e4aa4f049c0a75525815a02ec07553c1a7824c22a91c4bd0d9720ec3655521895e1b82a8fc553221d547601483b129c5546e0a8833caa3307ac2ed55178c360cf2a8ac1fd06451be633086f890132024a835513a69a061aa88c70111394b2e3f2885d05221a4c0f592ca8d8f14e4a6b4619894e19bc115871d0c86541c8ab86bf0d8e1862a87c0f90235186638e885510b6227443e8619067d0ed61fb83b4a2af100c8ab550d8c4a18e413f47eb807600dc13b46858d0a1d4a2dbc7eb2a1a16da95ad2b51d6254361fc83b4aa17190c31f8bf8aa1303940585157a2ae541aa80c6eb07525404a83c4a72a0d492e65d88292495541e201851caa0b4eb434955038f8621b2a80d3c50b590eee20491ae872b0e541dd54ff87ee0ee2a7ec66f0d2553ee2f785d8a9f30634072923c83b3076401554f7872a0ed2a7ac5b70b760fb41c9865d076953ce0a6811aa9e3013c1e8802aa9df178464e539183fa4e42a76c4a70a3953ae0258049033d0e6e1cd84b8a9d307dc1535197a32e07fa1a2c15f0689539e3228256a9cb155488354e38b7a4f840f05269a4d2175aa70c7510ba146be34391aea4f31ffc254854924f222f2a6fc2d129bb196435a53b383d60a4272acff7049e3952154c68105524ecc2ec54db8bbe1a4aa6cc0bd08dd535e057818aa9ab07048c554d3847207dc0df518b8c8e1b942d442e98dbe0ba48c5852ca9a307ec0df44b5896a105c292531f881a02bc332844c896704c41e992a309e24c7c25991a0a99f057c172926ea99b089c91a51d18d024e040fe85df23a1487628184af14254836906921ca69712349a553538cca4f749a9827c8a37100c28d54cb8cde19d461a4385869e0e12a64c1610a59531e1aa8227056643f4a58d23528931f7445b53b7a73e474c97953a785ba0d3c9db438585ba08a419d8805242e48d4158838490f3164c43c53938c064e4a9c7c6f3274d1ece10d87b2a69f166c9a74c8f8aca323a977c59b25dd09e63108278834b04f40d252ad827e4e3a5e6c371179947fe37392aca24303d48ff4ea3826e448273ccea31cf114de3b38536a4db150c9365155894e4552938c6eb24e1228633788a0a6f704fca2443c387ca0f0a998c13b26f5080e1019330a6cb0fe49b252eb8ec64baa3c5c5950f1506c62cb81b08f13165c3c443918b2a0e42a27c21f29611be61b986f88aff15fca27544b8826512aa1dc62128754d860659360a65f0874997533f81a24cfa99dc0dd267529be3208a6ea5b7190496d52c786d64b1a44ac6fd1129222e09a888a928701044a1524787da491aa62c3f727f54ad637d92b4a26b00ec89a54c38d0e031c15754a385d2528aa60c87d116e1cb25e6c6fb03be21ac9ef8237046600ac174811706391cfe20685330a510db61b6873f183d0db631e863f0c9619243238c2314ee2f34612876506da14f439e480990120cf239fd4c1184a18f437b94c306da1cfc8e48c230c8614f45e654c3a982309437b8a770c8a308c1b791c8a983191c60f8641297a308aa5fc2e3279d52f62fe876b29771bcc38654b9843a0782a5bc3b529020ee2a5ac56509dd52ce3438470a96316cc0f250ef806a205c3c2800907551216065807f0ade02d48778484a95f18bc31c8476a95b1e3c07e54ab9a12520aa54c4590331529e3f487c0a90b039ca424cc38442330aa52c0e904421aac16c54a385ce00aaa50c67b0812195c31d549f8c9a100c21246f98a7a1be2a4ed1730d2d4f3617193cca44b13bc91284e8855b1e643d480b50016047a153c2ad0c5e0a9aa4dc66f052952662c9866b1105525e2f79380a92b23143a45493916632ec2d6549185d649aa9d2c63f2749523e3698324a91b19049cf536781de4d9aa45d141109a13faa44c0db19a1521e6849464a90b10e4058548380fe032c04f54818cba16daa3fc03507c24502a3ed41b013d51ee1f8807aa8af04dca2b547988365192a3bc08128cd51d604080d7128a519a140c2ff066909de13b8627050151ce23a83c4903b1ebc40e83c0a8e30fe41dc546f87e60f52a36c1e11cd60792a0cd4190345516ea2d810ca8d70e4c1f683b4a8d30fdc286546781ae108c04f54658102027a2b1c5632579518e1ed83c0a3ff04dc8ff8120a8c304e410a811f066650c63fe87b0a6cf04d49b39430a6bf032c9af545f80fe032c05a46b18bfa194c358545d83464704199545b8f461d663de81a28cf31d6433c5459843e449a9c2c047270944b609f82fd225a44bc08954578086470aa2ac395076d21e644d88790ba144a61fe85852251514e86d94518cfe1762047c13d26d50236046808f0c75513e1fd814b09ca14329f3c21727cd1e1e018878687870e3c2e483c288ab115422f863aa89b0e5c1dd544b8abe1492151c46108d218ea14ec29d054618ea1bcc33906f110c60738431011e02c2a24c0f105fe0432a23c029079e) (ReplayFast.packedGroup 6 0x19840f88b990a8e1bfc3a191bb0cea2ef42478acd0eca19f224ccb7f03e22e645c684f5094a218441a84930cc2126425e839f0a7a153c5d185430ae611e48e3454f892614f433081f1173215842068bc1088a151ca53449989261bbc37c8b2a89272efc2498bad03e22e6424c84b589ea2e3224ccbbf09262eb43a68bc103e22e6437f854709322ef432091bb117a1dec9cb8b8c89332efc2498bad0e9a2f040f88b990dfe151c24c857308f212d445592a70a9e2ed2434c21512d1153e32984790ed617f443444b5977e124c5d6874d178207c45cc86ff0a8e46c487187430c2619d44378acd2a6a2e8a24cc861252a438c3728743176a19a433a876b0d620b2c56644938926155c5e0449383e22e6437f8b8d0926562c5d144938a6207c42a7896b12da54dca2584b502d61b7c886877f0932124c3b6858c89330f5403d849929b158d62ef92f6a30b151494751638a8a46120f8c1310aca25ac4b681f122c646941e682ef05da58da0f8c1310aca25ac4b6963503e2459c36f82ef09e20f34b1bc02b0343030c0ae81a0ac6b58c40ff81312c670bb4192563182621594ac3562f87e20fec237562d894e1302b15c0c708e158a620d946aa3c34784a194111828203c40885627a1ee0ea49e056258812123c22256238eea1ee40ab55e1a1fa0d540e795e1116146f6247867b237958862ef961fa3164814953561da27e044ab0dc40310bd566636e9598a5af1bac96b43ad87ca0eb2a8ec65d2a394b462a292d0a75f0d949d7530f8dd64c3aad4c6fd2b5155fe32b957ea1ef1bac87b550b8c82542aa9ac55f2a69534617694d0a5ef192c97b52e98caa4ba2b0cd12700f601242374ddd8c964bdc0e78ddc87130dac1c445278a7605842a785268d07123c23645578d06155ab0bc34f15655856246858c8853036421447378a761cda93dd27b08551cf629d873cac2714f439e5611894e1294621560f82a25392b06c65b0b6d4ba63b292e8ac17031c0b656098cd61a42409c0af04ed152e409854aa63303bc98c560784560ceab02cc190a8a308ab01cc890a8a31d2b00c393076d57fe33d8470abfb031c0cb55fb8d8a4622afcc565220d57de23e86430d2d57d63368690abe7034c8e155f18c8629c29dcc66d277157be204844ca94f11e42b9520fa94e068a3b7c76f241d57b69d38b548a2b1b1428a95eb8e3a08a4322885ea5c715542c652b7818e0b0c34392e282234adc088454d8a621532af4c545231149761e984f08a5319ec32b848f0d5e0e0435945278a4e14a4368925c8a9b15342c655e784ba09a431d55e581f253ca907c2d10cb2483aaf1c1290232053aa91c5910752548aab8c1612a6d4eae0ae80c103391bee459935119760ac4ab8918a83b3194c37d81d8913743fc62646118e560cea305c89b0c1618449d58728abc31fbc18254d78a66535aa78d4f10bb9577e3208728a54b1984952406f80de0b62aeec3cd0739576e1258e60abb3012c0248196860f0c1c45853af85864ebaaebc5350e7b0dbc39e54078aca031ca03461786ce0c620d4c8b1115622748d88616834f069c02b81a8abab05849aa54e182c243fa421d4e11085501e34392f907a605b4a57846f08120aac1fe82cb27150aa611c82a8a75f08c49d75347a80e0cfa44dc7171136227445e88b1268d21c643890eda1da1ffaae9c66d0ffd574616887e0ab9f18fc15992f72b9b447c91a55cb85ba0c22ae4c2b10715571e0e792f710e60c22a0bc2dd0452073c19e9417061119f6165867ca6b30ddc33a822b26b157168d58ba08f8b1c642c986710f89570e2b2819a8e7b19543b2873cab83445c43655bf82c256f62af9106a4d70bac1ad926aab77478409155b98a661562adbc62f04f956d632c827aab6707dc19155b18dbe4d8c20b852cab5f22c441b84c0a68f4d1c39455ad82c2565aad5c3b10739059e0b384190a5956a633885d0868b0d6c1a247d986a608a432787d8a34f0ddcac4416982d2469aad3c2dd04560cf2ad2c2dd16bd568e8a28184a63f14cc98f55a186a64c42a60c35129814b1616e92c5273d4e4611882c32721567e8a692d8ab3b18fc42f559b84320b62accc6cf0b3244d418b536385da4d8a24ac49508d9565e209855f0a5107662db81d8ab2b14940bd852cab2705a487f431d807600e418e455d8aba4af28c2d1851175564606382a6ab1f150488350ad9e3a434425d90acaa832274aa0558d8cf6123c359558b8a924a3a8c9c0c72325562633a916aa7574eac4555587818e067a14cc0b305315306a60889299d3057c674551b9002546a2b0c5610e7f058439f55858cae123c225558382a24b62ac0c7750f7155fe247957d88121122abdc3f507794c6e0778135263555e672e935f1d7555de1b19490aaeb54342265573856255c60e08276aadf0b8c08c8318aadb0fdc1de556b88f211ba433c85d10cd16de01e803b0b7907660ec85b6a4e3129c9385569906e12f2ab3c72d0fe71fcc45b556589e612f2ab1c6310dc10ba617382e8a3071c048c1556182c2557e2989536877715541dd555d8cfe175aaadc6e70e2e55662529510aaaf104c29455558ee21e32aa9c4cd11390aa60fc82a8aaa31bd438843ad8b4a0eb2a71c6f329c5553e3688710aa9b0fa43c2554b8d0e11ca0b7c16f22f50eee24683baaa932a9c2f08aacaa5f0ea4a9755478da6)) (q (ReplayFast.packedGroup 6 0x18c436e9167064604ac62981eb22fa1c042e883bf0186597429b8470ad174d7436e86cf0e223adc94c91c52d07086c19155498d9e177c3884ddf9bbe372c2118cbca8830b741a88304a7f70b743e153ed99e212ec6c652998b32166c03980710c0d36662cc859b2a91362e2a18c6c99f31784a984c9b8b32167c1328a2f843a078a514c1cf1561178e16e86ed0452073c91a921906090a3e319828f06862f1494c8cf90b3232545148a2d0b36326c5178d991a92362c6de8215028603642f19142945f28bc5b9834f06a22ac4a1b8c9e945f0e345178a2b0c6618843678763193e0d4c558827d275202948be4cf9a7da18cc1478343178a166464a86dd0b3e1b3c16382c303c62ac418b8b73069e33e29f6c59b0dba167c762cec506454a66319828f06862f1436e968306460e0c10d91ef8586465258dc70f07fe4562147c59b0b320a3c31486330dba0c94191968704361c241c0876d0c0e465464583fd055606546af428f8b9e0a3c03c83f107f628bc51586290c621b749fb8323025646548be80c108e1173e36787108b4f03fca20428f945e28ac31486330dba0a3c1bd9195064a052c94c807a86f71b74191428f869a08042cc8c95145228b42cd8c9b0dba0c8c0f581f3042e086458d838b0ce61d8c64f86470dca48844598cbb0fca1d442d385e306f60a3c9fd93ec86f7166464a8d3f0b4a4fec6a7428f8286450c19980cd01b21fd41478293101608ac1bd45a79b56358c6ca85a70b9e050c06c91eead131c34b43c5990b361b3c10d870f2d0b0ffc30356838bbe166464a859f1562595c32592e516e61bb467782dd069e041cae355cf844e573aad4c13d0345477e27584ed0a820efc7c8518187f6477a7c8d1cb230256a271dcf7f1c76092c7c85681a6be0a4aaedcfc721a215c4864504d817a067a808c03700764044aed904cacff197c2f7936eacfb177ca404605860e487a032c6030c0a01ea030c06500c21432b3dc3f107f611b2b3cd1af2cca582ab3bc5f50bad59d692b8ba50ac22ea23f9c7f30611516601d945886af1dac38642e585ca0d5ab39d6730a8e152463256739892151461f56718096013c278452f8a5e1234221517982c245e2a3dc04f28f559be8408f090976423a14bc8bf0fde230490b8cbb0c9608a416e834f0dda073c97b8253060a57a418485ad07ca084c914428f852e1854147566d86a608a41bb966b8cea22e2b34c1eb0651599e36f877eaa971024aa5566587de0f52b31c2dd0dd21842b30c6bd243d558e39195630a591d2e37e874aacbf04dc8e15297894e4a5ab2ec415018611daacec5912b39596e053844ca3231644323919124411cae395833ca25316b440d88b1244110b60739128884f10b43068426a6af49dc902930ea2d732ec97b48b9917245ac35e9356a2d745ac35b88b8acb3190490f5657843e078ab2ac51310bd594e20d853eaca312a42a486ff21e5593e045802aa65b191c99655218e465482b26c6f5007600e418d564b89225032b24c2e322cd591e8e9833c8d0710243415645800e0742409c371102555d633295748df71bec953564388f255f2b20cb9306a629fab0ac5392c2958fe3239345254d58f62228183089158deb1b90f6ac7722c493b53d98cb24f62b1cc639088947fe1d4927724fe47fa2b3c1eb0acd58de9029276ac1319ec23655e984b2035412955d7841a462aacfd4450aee03640698256a88b037406b82568f6351143d85209a412121a948d1b12521562e1bb958aa383050c0d591c10659562e11588a8aad74e0457b55378c8e4e5a990c4f5264154be0bc8444a7630ddc3a4449d881219ec24e865708da14e492393b0848f186c12353438e921d1c30a9342a89718e423082aea7834a9c4588837116620a425383a92562527c2b584bca68f06440c252bb894a4aea295c1610a554bfe25383a909854aee27a84bca4bb0ea49e0930e9087210c26e435786ae4f422e5c63f0752100c45d847d0b9548b637f958aa38f1b0c2899346978319b43a44bbfab3e4e5a5ded0f7240a487a5dac5e12c112eb60788ba3827a516a5ccc4a72a5d2e3633f81fb08e611b406192ba96ff1d346154b2b82624972566c1510ea925b6320939692d722b43964755aa0e453493b47378da6545237cc047008a56a233ec3cd09e1159e158915e8a6f1504a5344b586ce0e0a123c2470855126645d93c5261d12561f883d48927193436086b7245a46221cad16f25fe1d1c42c86c12bd107c65c6849309322eb40f8853716fd07c624c8bad092607c45cc841b0ec212d45d184030ace1be45da83a90cfa2f042a49279215e19a433690db077a0e5424a8bbc8cfb19f424946f9892612645d687610e6d159e24c85551759149e336927889af104cb0544b589322eb42938492893307c45cc84990df219ec3aa85410ace157c5e08ba30dfe12a492b840324f221548d886751082218456680c7096a135c2b983bf08f258ac31c82cb055512d60f884b517311d56249849903e22e6433e8bc10a8e1bfc3aa8ba30952495c201927910aa46c433a884110c22b3406384b509ae15cc1df956a8eab124caeb86f983e22e645de875510c2438c2b086f88eab12645de847d03e22e645c684f50ae6151c37cc74d178119f63aa874e8ac3151c2a7c6ff237512662498b7f09322f043ab91ce89331264871849316fe) (ReplayFast.packedGroup 6 0x566415e87a50512012c6ce813f006216642cf8dcb1b1a46546b9803b0b4e34b4078810d05ea0bf418f940503ce36c46c18dd9048a09c4a498cb91a120cb28cac2bd0f4a372c6c6801d1b9a5664144804b1b3a04fc01882ff26f604346968005001e169c3c080370f9232e412581d09b97367408394231ae64dec0c78d2c857b0074ae082bc8fd3086414f9194857b00746e682891b3a04fc01886cf2282011c6e582bd07e20fcc38842bd806200746e682891b3a04fc8a0804119b2011c6e5844708ce373c6ea856b008a360c0028d9d027e166415e831f1ae65a2c0d58d4e857b0bd4956428987ae0f9c1ed943f1b9d00761448d2d01e2367400e82f5057900761448d2d01e2367400e82bd857a4ab2196c08101aa027200ec2891a5a367415e813f020e00c436d86dd0daa16642cf86cf05fe0bf46b98db10076508ca02801d03ce0c7c1388d8d1bb209146c18cb901aa0114a1387910f0a4e148f78dcb08b24912144cd4f1b3a04fc083828901b2034c0668d8d19723364a11803702ee012422e85a719de375468994ef26310a266ce813f0512068a15ec5990b36080410a82111bb2363435583fd0c0d0a266ce87bf0f821fa4b458d7305120bd419642899b3a041ca118d8d042204fc01885990b3e50140f3831f1bb209146c19385057a372c144845919b10cb66ce81072d1635cca118d8d04221efc3fc813f06595a2e3df87f9050304fc1068280ad1316642cf965706ca5012b43c45d19b1596e32493c2ac9b01fc04e562186060432135c6310c4209ac0c184452699585e0bd8dd0ab833734accc0db1a9d5526263888aa9df131c2cd859d099e13546e784951b95524e02282090f0147be1eb91ef07be50fe2238dcaa8471b743678c9b06325092a09c2210d52181aa01c15d22f9500637686e91549483e90782bc99af033406c8cd6a7eb1db438653f38d9e5a22678cd1101ee33c29f6c6cf0e1a1c3c0a680649b8719ac9a84d4d9b86353258dc5990b361b3c58d870c812300e42cf859d012203e401553cb8f321eec0d152cd9b922f1cb0b8b74a533588435951f98c8e1b94a4992a6a3df0f941f58dce9aef372c2d28d769ac75004675428f851e358a5dec6eb177936469f68d90945332545148b72a38b4bdcae093a6a29316642cf8a2ea25b35e465684231ae5444e6a082491a9137268fc835506a62cba6deccb51b62108c6d94bbd8c8e2ef26d5cca91a82092c69f4d99843607fa6cacd3f1a8a0bec6a4461184521842659cd891ade092c6594d6d841a08446b640c5818a1b742cd859f06461dac1c582d5059607fa6bfc76b0d6934e6165876b071534163b5838c8ba31b3c38886a70e1d14de1b2838c844707cc11142d38b32167c01d821d05a6078a223c59b0b3a139c1ea43b7a1fa4e7c532428fa82634fa0f2d4231a9103162cc859b0d9e0a3c06281e50bbe1c343b18279a9de325a0f2c5990b3e09e417a83b71b560794a1b81e71afe0bec1b78dbc83cb0edc6d5827905ea031436e859906460c7c6bf81e505f60dac6de43b784f21b7419182f5280a4fdc94c8eb70b3616649ae80c5051e18c4310968704361d8c3b68607238a325c64683fd228a33bc61b94032c7a301213cc6dd0b32166c3678279076e111c110915907fe1c3c1c0832323de5662223d35d0dba593431985990c42167c3678367062e4ea4b2b917d014a09f21dbc0c50c421b3c5ba8763229109e613c836f04f203141b38b7484f3031436e859b0b3e1b3c1db8b75062e111c0ed93cb018a18cc1a18bc71b7a4d7413c8d3906723722223c6dd2b320c8a1dbc6212225079664b81cf15650316147935d088e185c06293f50a6e36ac68281e527e635fc10692ad01da03c48be815d1a71079631985990b3e1674a1281e503ce365403c836b1b7a46d489682fd076e2ceca1f8b688a6f0a3c22386170dba16642e8853714370c7c19145d18b32166c2e84537851e1b3c062870d0eda552427984470dba16642cd86e919de0d341c0836b2cb20c949668d99116622d43a8877d14363244640866b0a6d286e2cd85e10bce17a40e78a1b143e35bc6b6814301b2450a9fac5990b3600ec4a88a0d27ea2872062c5990b360314036806b0c0d031636e80c52d0e0c8a8a8c2ff255903169fb935d0b3e1674062812b005503162ce859928e2111c30b94050bbe0a3c31486330dba454467783810646086c8ca80c50555454632086310b3218842cd8b6916de2d1cb1b866b272e2cec45980a7089221748a846178dba1b3c30b4447a6ba18cc36e85990c42166c2cf86cf0072111c9fb80f7228a45f41b383172cae087c052827d27970b0c9e54447888e166461586e70072041c9ae828f0c82167c2ce86cf0e2213cc9cb88b1106e130425284a718a631b40b590feac5b00cc1068cd0a8b318c4310965a888f111c9f8c6dd228a0c92223c6cf0dba0d9c18b81c102324ea49ae86290b325a2c9f8870d0e1e5a1c94c821f28b20ffc22353f1807245f437281070e4e0a3c3b693f72c5a4fc4aa4918b103622c4a9b924d17ad4fc62cd87092d1a381c6e885e127e20ea4600568d80721b6c36e86cf02ea05fc29f9241032a558ab16c6e5051e18c4310859b014e113429992a7116622c465d8837231655242f093f109e658b4639568ba98a5a2a2e8cb690bc22dba29bc59b0b323244506935d0c52)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3478f3084d7011479781f504bf1e0c0228f2f0406348c0208e771a420a8c0dc846908b23d2402381ff0432086c3a68f310d663d443478a151f2228b212dc079079607fa101c0411cee011479787831a46348415282a2800f1a240228f2f0432010473b80e1053e0b646908d230f06001c151825f1e7e024c1018f2d007e44dca238f39064a0bec4649362800f1a240228f2f008239dc14f821901c20b6479c826f1c56010473b82450006014402a87cb000d080e12e82690545001e3c180071a463484122825b0546097c12e820284b70914136826904073cfc79682fb03a1074e17f8f0c835b17849e141158c924f6a064c31f064d03169988d5080b71ea4090405780b6003c06980cd1962015c6ff8ca119ae1fa46668caf08b232f41c785c9018a32940648ca701ea04541e284752821045622c8cbd09aa117466440c9801e116465e838f012211746518cc909aa51cc44540c581a6015c6588dff19ae33340668ca10fd232bc22c8cbd0b92032402485a70189032600785990b3600ec0648a00818b015c0698cb1019a32843f48caf1bfe335c6668459197a172431986dd0b36329c0628cb5069207c419c8cb68193169465640c5819200e4138805701a632c40668ca10fd232bc6ff8cd7199a116465e85c9001e326c65685a50c5218cc36e85990b3632dc1a581f1032a03043a980c5161903260698057194e32c40668ca10fd232bc6ff8cd7199a116465e85c90092003c2cc859b030a326c65685a501922804095917c8193015c0698cb1019a32843f48caf195a06b40078dff19ae333465180f108b232f41c78051006a01f400988150785015e65880db00ae0324007839f0b32167c01b932f088e33741358d79009202243f48db322fa361c076858503a6045413884eb19f61e9c18187fd04b6367a0e9c59f0b324cbc6bc800f073e18c43108ebd19f6080c122952f0161045606d84471a2e32c4007859f0b324cbc6bc81d30b4a37d41108cdd009200dc044917d01921b6c36e81050f8e1ea43dd81a7022a05fc03d83ff28111f1e2238cdd009200dc044917d01da015c08f458581b6111c007859f196216649978d7919ba012401b808922fa03b41cf826b00ae1f1c3e687a509d63ec468b44eb9b6600dc138962119f5074e22380db196233743f48d87001e0e7c1358db30b3e16649978d7900ae01646cf82fb285e074a223c81d088e18a4318847727ee15fc6588cd70b9d111e65880cd103a1b6c19683ef08ae338422384eb0b024e243568ce6888f0334658881d001e335c672859f0b324cbc66a85a507de115c6708ce3088e337c2b68cdf001e161425d817f19a516162cc8c1f0b0a48e240eccf102f2012407f8037011245f4076881d1a3933c60448049006e45f422e812b0335335e1fe8d4e903b047402b805b001e117422c8cf71bc604841c7881c9963036406d86db0dba335c6588d8f0092022401b917d19e204746c9817902fe0412678c049006e02248be8cf11a2203fc6948e031b22023c3d187bd034d364668880ff0dba1b3c36d845d2ac6012401b808922fa33c4083800f073e36446c9843d0b02376a701cd1108ba03fc36e86cf0db6558c2b48d93087a376e9a694370a7d376698694649bab521c3c04dd181e21e1a6e7c5990b3617443034271809609c2658c0d901a632c26e6c145026e346a6c2c047008a36126d8c1431b45337606d8cdc801f003c2cc859d28e236c26e5c5990b36504a6d8c6cf298a1c426cec4e508d9363609a93189aeb192c1a98d749b07056ca014d738c5218c42384d4f8b32166c35591589a5b0d4c90f4d13894a130a67bce031bc6135468e40c586ee031265cc6e52c7d03fe02580ff06310cd6318862908e50a261f88446801f003c6e8401da9561ef2007c01d1a9e003c0a28dcf0b06376a007c00f19ee353c0bf8cb902ea34b40c082891b61007600e800f19ee00e43188633066a012c07b8191032a45f404b817f1ba10cd66898d73066a34b26b9c00f19ee00e436e80f902ba47b48be4335803a353c19a8cd9826e03d4a0c433581b60334b438dcc8513034c144913d28510af6356938a84e303dc8be401d9ba2003c67b801d02fe32e200ecdd5001e33dc00e814d1a9e034c6ed87091bb2367410a814303461eec3df87a90ff209c419a82f50235007600e8dd51b9e15b46a7401d801e33dc00e8dcf02ea06040bf8d2d1b62353c65c8145057902460248090865b166c2ce9664803b00740078cf70db60fec0a6850d2ce2353c0078cf702fe32e40a683fb0a1a131c0ba8d2d00721b7436780d32242344c07b9145248206048c08db11b3a0c5c0a1821d283a09346c6401d803a37346ea856f1a9d00766a7801d0286367215fcd09284d007600e8d2d001e33dc0c0817f1b6232e415ed41d05130914127824d1ae645246c64271801e33dc07680f71a2653bca08401d801e05d467b400f801e36740838211041a3634a118d72801f4fdc00e8dcd1b3a04fc018804b05120af43d2959904e2336402087810f920afc6b982ff26f6043469680ed001e074418c8cb9049e585c6d843198b3e167401b964e857f00746e695990512367409f827119b20af43d281070dba1b3c15f82f50632043407896171a590afe08394231b1a01046ce813f006216642cf831f280a079c6c18dd9048a0afa138c01d1b9a) (ReplayFast.packedGroup 6 0x4d9c9a38f2a902b1d941b7918e8ffb46e44e047c7807200dc1b7818c8f4f43f490f835312591e562a491988f07100c93c46b3839e587a352c2eb2a291a8636091ba8d2b11f49e946858b2247aa2a6c6410e5d146e326851a8a7b3dcc1818f9288f7449423d449782f643fa23dc47b1a7a26dc13589050ec60c745068951039e125c8708a2b063a2834033803b007a01b429e853b133212844fe83a908fa3fe224bc31d141a00ec01e8655092e14f443d899888f726dc69e8951146611ec5068695039e193c1aa86ef006e00f490f88b319764bdc96b89992afe1a1212fc037007a097a23dc9510d2a193c1aa82450dde006401d803d0b6a1bcca7185bb145619742ef85ef13322874335921f116622c442e88370c9e234c01b802d00764d4434882b105720aec23c847d08f627f43b6854d1c76279c66884a7027a0514260469f8de64aca34ac66312091a162ef93810a49198e1b5834a8ca7489c7e2461182863be2044c0c7011117263ca880d06fd11d64b3831d12e908ee2ef85bb134d06b63278610817f150434280bf00f606b44db81ad017e01ec23a823b133e15244ce45af818e1a1c15582a70c7207f4b3c423b818e006c2a0953509ae11e41ea938103fa177ca6182a7044a08c411d82b10d564e0c4ce8959126623944d5854705ba0d3c336864513421a54a72951b111d169e37592528b0b14ec3b3925a89d7260c2a28980892f1d7c94441ad835a11d609885412b0d06b605f807b035a11d424b801b0a821a142758999131215244c084d7018e0f549c081fd0bbe530c1538d3d044a08c411d82b11262238426a895489d702fc03d81ad08ea13ac24b45259456178450e44eb817e01ec00d85410d0a031c20483bb2cf214349c081fd0bbe530c1538d3d044a08c411d82b125d613ac297852513d6151c508452f920a151c4754525839e1354b0f897489d725442a3893a892f25f44e08497270207f42ef94c3018e34f4112823104760a9c49b88e712b60ac426ad2f7069e573224bc01b0a821024b3c4475817e11d403d44478cba111a0d6c0bf00f606b423ac541292e006cb3c8625088f1bcc2db41ad817e01ec00d85410d0a111c1ea81ad08ea1a1c063960b295e0aac20082b1092e151c2a489d513ae276490a867119f2276a24bc54108de11e44dd89c1138a15141d486490dd64f0c4df85e1242a271a23ac541017e01ec223801b07aa135a0d6c01b07aa15044e88a1d141a06b426b89e6835b1bac32483a90a82100c2a189fd018e11bc24b8479035a28aa223c41b0a821a149c0868121b207f4a2580c7298646bc15382250c4e08ec355938b29ca0c8c3b681510da60b6c36f83870e1e0d3427985810a4a4a249188475088e279c404897688eb26ec404895a888f152437f84a513ae10ce3759522878b1bd41719520878700dc01e852e87830ea450b434b85861faa193c641233d0c7637b960c86270dcc139426b86ea09aa139c6f505c60c72135c2310cc635c212fc48d0a72110a124c04d009218e431682ae817f013c02680490a82022634394af055d00fe1c7805d102a4db41e04007808a01043c18f2f1cee00fc04482491c56097c05f86570cba44d41358f2d1ea2080c798824b11f623c400385a51e9210dc7a1420381c2566a05fc03f0f0602fc329820304e63d240228f2f04be00fc05f8653226a3cb41248e2b0846238c4c5824b0b4a3cc43508f5084e70114797825f007e02fc32991351e5a0924715878307de1a9434f96011e623d447a1824b0b4a23c205fc0411cee1e0c05f82491c561e0c1398f51000e2644193831284e709cc12f82491c56022401f80411cee0114797821b0b5e16c47a18f2d0846238c1258f3101c20b62189c2491c561e0c4c8842326d23d0a139c25f049238ac0228f2f0f0644d41358f2d1ea2001c50289910b4a0c9cb008f4284bf0924715803f008a3cbc3c186650cb2197c1358f5104be0fbc1938f49000e264212fc03f0cbe19940208e770f0658047a180bf0f060114797803f0cb2197c1358f510cca0924715800708462642124c03f008239dc0228f2f0f0611647a482490cca09cc32c865f1e5a09ac7a8800704be2812135c21b07e617543034249808239dc01f86270c3e348c690934d08663d32044c08904d638aa044c089048a09240208e77008a3cbc14f8f31000a01541258f2d27ce0bd41898f39255a3b2a135c24903063d32044c249007e010473b834b1c56037c044827504d602c21a5c0411cee0114797829f1e620a0c00180550fcd0c9e1f783ed1e92108c7a142499e7e0924792426b808a3cbc0fe8685007e011c33289071f2223da124c0451e5e010473b829f1e6209ac01f80411cee01147978245049209347968e2b226a19749a6426b808239dc0228f2f053e3cc4141805100a60154907425f8b4a080e7a181b987da580205fc4591e9100fe0208e77007e02fc0dc80411cee1e0c6918d21054506e60208e77007e03847988f4101c63d2406f8e2b00e2011479787831a4218bc31c81b90ea607fc2ea8f510d66001c4918a2d06ee44dc4b8913111f64f9c1258f2c807f09ac3c18d23008239dc69082030546097c1e78f41008239dc049803f064a4f949b188c706ee232a135c783008239dc69180451e5e080c12f8d21054606e4135874d079e096c049803f11a601ec9b1877e800f)) (q (ReplayFast.packedGroup 6 0x54320803700760ddc223801b069a09da02fc0150c8202fc487895906ee111c9db834d04e624ca02ec641007600f446088bd10ba1dec4b6897b08fa493446586910dc608ea00bc6ff05890056298803d0b6a017405f890f0cc601744728663002a017400b89a700ba017c1aa893280bf089c33a82e100ba1c649109191116632ec02f8421142e24ca02fd2211166485c17082270cea1c648c884030c9a09640e781691271006e5058c54802f017400b401580ba198c170841b002a097c00bc0bf121e23944d38d7512b1005602f8017002a006c0ec4663806e00ec1b588868c0f1bfc2a3928685c3017417085308bd719dcb3b453180ba26aa223c22b2cd50d7e1a988b885c300dc01e957f12f50b162a3874280bb1c9c05f803b007a1b9c02e85b50ed6127c32b8d3d05c22624162890d12621f641aa81cf250a2552170cd3d0e4e1dac24f8659007a16d401c82e111b223bc9ab83a906873c4417f906485c300f42da87270ed6127c31386e7017e0b8448e87d912ce0d6c1a142e1a4ee22c441b86e7007200f49ab83a92c6e16140e58f1120ca177c956871301e65592042c151221d01761af88ab222e22c43f788b3242e32ec05f89210cea233c3738719005a00640358d3d128e11ec4b78c2d11f2193c1138355088e16440e792f7142e48d442f82592bd2084c1d383a3010a22040ff85bf0bd621fc427805d02160c2499282e10ee1111e69e8947088e0d7c4559117017e248423d896f185a23e42c28a03017e006401d803d00d622040ff86f30bde16ea23dc37725e50d7e93b92a7088d0d2e01c80370a620632189c76b093d0b1632b865911c109ae1b087ea84bf1bd41af40bf9a7a181c16280bf0cc60eec47540bf817e11ec37e86ff058a097c4df91ad13e1097e12f8606817f09ac43d86070626106cadf881d08f61c64034806700d601b446489db0696129c87e88b111561a148d882dd12de02fcac191b2919321ec035806900ce01b4135847b0cda2074373864f06aa02fc943487b8c0e0b141dd893a8c0f21ec46482c504d6207423d928f245a1bf4958898312fa26343b68606919b1b9c3269265117521ee46495bf130256fc47182c513aa1db4135881d08f649dc45590e323961d0c4ec86ff0e6e4f1c4dd47b3a37613ae8b295de858b56fc135872708f615a427587b30a8a276c16283130a7d1ece275847b04d656fc40e8741006e00f43d9957f13b648b48c289c70dfa46b439947b389d611ec13585692b7e1c9c40e853f058a48b48c292b1119a1bf44c791d713190b1627595bf13b60b143b582cb202223a2189c26b0e4e1dac18944eb88f609ac40e896d1156438c2b088b310ba190433685692b7e1ecc43d85df0d2211f4275897d239646b44c648cd84d656fc466881c90f709ac39385692b7e20743d9853f08f625b445590e30ac223248e5887b119b26ec958897c90f7019c03685690d1212842b292f9218a11f44c647b380d2019c035806d0f6611e405f847b04d6190440e896d11662174afa85df0cda1a5c10988b50efa22ac871802d239615cc2bb83eb09f603648e1938111991ece06384090d0e11ec135881d12da22ac8718561006e00f422491af2966188431186270a821594a6191cb138a1ecc9c046078a061cdc3874585875223c223ac6f30b750d2e223876b0695111e5018447131d0d2e1358727007a16d424f865713110c4e32b849e84d749ac1a5847512ea0c4c496826b11be073c3b1881d007600f48e7887b12a90d2e2c28d3d1296234423d802d007600f433188ff06961db43b589f9144a1914303899f11820a5c42e8a090b7616f42ef93b91329267e3b58a250eda27e4035806900ce01b405f847b2396158450c91ad1395267609883288c0f198c47f8d3d129601ac034806700da02fc468847b005a1bcc39b8a0914320a5c8e5434b8cc623fc1148d3d12960b7440e86ef069611ec38c86070da61bcc39b8a091432459c4e5838b094a544415887d72469181e33188ff045234f44a582dd103a1bbc23d870d0e1e177c9058a250c0e191428189cb07161bfc25282b109aa28242f785bd143226543e284032ac22782303c06d00d21c3c28689f90e1a177c0358067017e11ec51286450c0e17bc2de8a19132a472c23e88c110ba57d2303c70f0e1a34f44a5806b00d2019c03680bf0076282430381cf21b2138c809499189ce14322c2c9910d121d8c378831d00d201ac036858525d61c3428691ad0c0d26461b7826b0de226448e488f904e6207401d803d0de21d8c39c91c90cc2251c4c7834f039e0ea47f3499191a60c7437891c9140525c637a870c9247201490b92348b7b00ec01e865d0b7923ee336869291ef46ac4ba469f807600f434f48f1a1fa481450b434b9a7a252c1a6949112ea0d3c1a588fe903b207469e806b00d2019c03680bf08f624cc4d888f111ca43f445988ab1976438c8e589a9292e4e04b1a89a691e320744d888f11a7a24cc374806b00d2019c03680bf08f608c416289ab0cda190490f928711661bf442e91d1135123c669e8933069a0d44a48895891c711ec336867113b6484c4ec48d3807a28242da8a2491971b9492648c980d601a4033806d017d1f1e13989308a7714ec3e3481d862624cc13588e52aee25641a7831d134e073c035806900ce01b405f8039006e00ec1b78fef1dca) (ReplayFast.packedGroup 6 0x11e495142e18de200f439c82e121090ae615c80150ec600640168d3d03a60dd416242b9802a09cc3b186f1003200b469e816f007600f47fe82b90e720b8633088e107522392139c019005a34f40e982c5002a05bc0e7876304e50b164a382b311b1074e01680151a7a019c05f806b05b200dc01d82c511b21d8c7eb8e49049e074a162c067005a02fc03582d9002a00e401d87631fae3bcc17f903685730dbc00a416f80ce02fc03582d9063a00ec50188ef12820acc3b18fd702de074e1b7903a82df00e401b824f0606388a00acd3d002a252c17081d3005a02fc0338039006e00ec035816f05b20c2c1a682b92a1a0b14777430b8032019c01680bf00d605bc16c830b002a289434f8a090c7e0b8433a8c2d12ea08ac12f88930dfa201450c867f25950c2e00a83728573019c01680bf00d605bc16c82e1006e00ec1a682fd2a1a0b1415c416f85c2074c00c803900763b8c0b78fcf05fa3f320b7c03b002a3f441bb816e85c300540168a2505c200620e9c015005a289400c81d305c30ac418541d3802a439c00a801905c223fc0e9822b06b1074e00a802d144a0b8447f869f141218fc0e98039007a0f0c44688fb0b4a0d0a1e1c1d3003219d400a8c2d12ea0ddc3a2837585f60ae2170c1d3002a00b451280190cea1c6405f8067006e00f40358245044e19140e782d9141241047248d970de60b842de888f132a10843ae41d3805a02fc0338037007601ac0e982b105b20e04a8682c486e70ddc1accc2d12e90b1600a802d144a006433a8037007a1db434f89f914120b1431f888d0d2e11e423e89950627199422441d3802a00b4512801903a60c2e159844711fd074e00a802d144a006433a876d13f20b1444681d314121bcc170c03b007a16dc2dd863d29b50b1600a802d144a006433a90e30fbe15844e588f702620ddcb34915e83a718fc4d889f900d200f403686930bbe17842d28a1925f2272c28684f5207d05be1ad8974805b00b400a8d3d129605bc344803b007a234c3b581cf093e3ff432b8995075226c2016c02d02de00dc3b281d3058a092c1b78e50858b05bc016876504e7074c01d836f1fe5074e01b803b249100b6016827303a61d9415c803900760bec17e8eee857300e401d8fe306063c02139c02d069a074c97491c90da609cc496834d003219d4885815123724f4449b8871127109ce01681d30eca05bc00c803700760ddc72a41d3805a0d3400a81d304e6252a0e9c015005a0d340b7834f05c225d2016c689002a074c01688d284bf0b749ac402d802a074c69e894b11a200640b78227007200dc016803b039e48d43eb881b142e4bdc1f2876b1dde39047f18f7f027e0854af941d386de4f520b7c16f002a00dc01d93d5110e23fa0b7c01502de23fc32c831282df0dd41b98655069a006433a88d90eca0d7446f837704560b744499359100a1bf43f2920d11e9006600c80bf002a24941b48273003302fc48780bf121202fc00a89250032006c46a405d85f6074a00dc6f12229006605f8015124a0c7448e803b007a073c3b18ffd0752473c4864015817e019c03580150d1219b4320805d06b2006c02f82d902de243c46a825f121243f41aa88b3116232ec42e87ef0572006448e42b9817e231c01c802d0076073c97b85e70bd20ae415d82c5061625a476742c5817e231c016803b0216450c1ad8fd8857300e401b802d00761a5c71e8ee31f9a035c428416f8036097c00d805d06b2005433682b905664d442ef83c3298e05bc29782c513ae48b43fe452f807600f4a9c416f85720054320866d056601741ac801b2bbe22cc42e869708f200dc01e816e87870054320866d05720acc02e83590036577c459885d0d2e11e401b803d078624e40b7c40d0892189c0b743c39266006c91691b9126d0ae600a805d06b213ac00a805d0036017c3a082b911d214c4473854f078614ba298d1b900350ae602e801b00be239491691b911cd006e02e8359002a190415c85311a7a1c9c00d88de8e4f005402e83590cda0dac3328641006e00ec01e82772a1a0ac42248479293a577a331c35103b114c605f85311a7a2422298c0bf002a242ca4688b310ba017415c88d50cca19043368037007600f422382b10d2e11e4224836b2a19111e1b587ea857301741ac80150c8219b405f802d048a111c463890f12160d4c11495a1116622c465d921710ba1fbc69e890905ba14c415c82bb003224740e792f70bce0c1442883088033017400c803d0cba538a298c0bf007600f434992350bbe54e448e444780ba0d6400a86410cda00ec01e87d9056634f449687a7298e22cc4b3885d0cba536c2dc43598dc61b9c37285bd134d0b8601c803702be0612162c933298e269a02fc037007608d41ac93dc80bb46ac02e80150d1202fc02f8919017e019c035876d07160e1c11dc36b05b1017e02e80150c8200e401b805f1a7a08ec1bb81d9276e0d34499893b0696061456689388477017c02e895912c608ec4ad922d2ac2257a11dc9592a3e05443aa921d12bd07661bb844680bf0054320805e80bb005432080bf23560174486805f92aa0ddc22393b7069a1f1a02ec0150cda01748d5805f0ac202fc0ec8911026202fcae1815102c21d5448a41d99a7a0054320866d08fa46ac02f92771166217434b82b30dce0ac401b803b03b2237c1b5827683b3))) (q (q (ReplayFast.packedGroup 6 0x192c2d5911f04b124e632093270ac124de11489370e5d243e374890e884f00bc01a842692171b9c485927f2bbd24160198031120924dea248258926700bc01a84030c8649ec48549318dd64e92496c0e505b1249e3b6870e924b1bbc4d7492181f653ca48ec2b126a1246637993f4922b1db438786d30e260e2c3bf88d90b1d244641b963a910307ac440490f806600c41a895ca884f11f4213490d806600d437685ac9217129ca9d49098612486412c4905906e1fbca9d86c9061123fe3239221240a00cc01a86e50b59005600a93ec91f300546c14271802a09c247bc0152301019600a806491eb0054a3d48ef802a2e32475c0152c3123a600a94f0847f005411f48e7802a4d8a472c0152b61238e00a94f885d3005417444b3802a12ca470c0151799237e00a94a282d700540b548d9802a330a46ac015271d234e00a934e91a3005464748cf802a4cda464c0152485231e00a9258913f005491e4887802a491243fc01524810b3e00a82ce812b005404a487b802a480243bc01523b921c600a91a090a300548c3484f802a45f2418c015113d207600a912680570054015407b802a01ea01fc3d9007d1ff6094819e890f0e6c25c839908d902de00a83fb23b1028603f80cb0f221e7441880a1016e0acc24347eb8dd64f02214c64308511f1e38d92968f8b0d44b3147a78e2e4642123c60f048d0e562a283948f0f1ba4af041d3808e074a3b0c3fd1b9d135611484d48bc70d3c2f147578dd2510239dc64f1a591c9e204964a8d3f1bac97f46618d0e512a31ec6492c4d16f6324925c893f0d3c24f45b98c9254022dbc547253d0a7e078943484070a7c10144d78abe135a29dc4b12bb914c637a956e8a5f1bd49e645258dea4ea218bc6f5062d001e021800683e70b1c0f982a683531c6c0d444c58dfa1f1225fc71b22ad127e3769416888f1ba4a60441f8e3654a201dc54521e5003621190ef0f22027c001800d0075107621182e087871dec40082dd273e183c19d43b785860e0a1d2c61f0c4a11c21bac4231f5d0dce45d93c521ed0d764b691650ac10c6e37a831a86b347a427f434b8dea45121a1c01526c646920e9c3df03a50c760178dd486270f8401a80db02861e02185c32925ce0c9215ec3fb05790b8606994648247081c199943102450b1632c827d04ee18bc0e0929884e7191411382b304a507a661581cf0dda192c17a824513720cdc16e8229069e09cc97b84d52b8e37744368877103604fc10891170fba22c419e95e904b203c49b587870f4a0f5c3c9946508360e941de81e906de0edc61b41e99fce07a4841427384e630ac3258245186e0cdc4dc83b705170d3c11482dd039e1bb432588b3116222ac65d92170fde445c50b82532bd25104184833d07ca084409f8dd084e7177c3b1915a84d704ec09c90708153199411b80a904f5074e0199312817f131435d84be80db005403d82210e1901ae00a8cc30e1901a60b9819680cf3ae4145902480bf1b9c93294ec807b00bc0699456807700d421183e124e9005669e80148073187c317827e806f18e4224402d8566533200ac27303a600b400a874d146628ac01c8977291a00543a689b7002a02fc3a68927007225dc11588b30fca074c5158037120a0acc3378273058a27f40168a331156445c2aa835105ba0cf40a8819d01660a4c0f5951f13a2485c91a8a0d1162556c50e867f29f500de01b82b1088d00de00a80bf0e9a249c01c8977045600b4519827306a20b740e98a2b0c821c5c337806900ce01ac036826b13fa017c4cc803b116622ac88b833d02a200dc32f8a112b3a100caaf89e6806f00540168a330c820d4401b803b805a005451986e9243d00de00a826b13fa017c4cc80bf124e08ac459885d005a005451986410e2e02fc493866f00d2019c01b803b007a01ac03686970d26177c2dc8a112b3a107c20e876d1cad017e01b803d091a017a135c02d002a28cc32080bf124e19bc01b803d273e22cc42e869708f211f44cc805f88120c4a01cc01503a61d34515802d1466190413986e9017e249c337826b007227f4162890500be2664926847d29390b1601680151466190405f89270cde43f4a6388b3141a217434b869308fa177c297899884d7005405f892705620acc1358904807300b400a874d146602fc493827300d2019c01b803d00d601b401c8999091a102402f8449120a19741aa822721fa52c450840398e9a00b400a8a33007200dc1ad834b030a26dc56689e685730bfc7b84273802a1d344a841d3805a00540348067007a01ac03681d30b6a1dac24f86570cb219e4519890504e628420e9c01503a509ce4cc8585136d074e33c8950805b074c95f802c83a71d5c016416f8dda4b72016c7630059017602e905b06063bfa016c015136e00540168aa913cd00b600a802d239e2662016c4a7002a14ec4fe831d141a1bac37886490752100c016918902de177c929856b278505be00a853b13fa100c18e8a0d0de200b443789d10752192425386eb25f21c2c2799253097a149441c86550cf620a49e4402d8752129c375885710aa32ec41b90f7251a12f200cc6f10ec21cea00ac015003634f400a802d003219d40b781d3058a09cc47c863f0de21d8c15c82e106ba237c1bb822b04be224c3a2935b0dfe1bf443e888d0802239c47a870d118a177c5e095f50a82) (ReplayFast.packedGroup 6 0x276e1f58215291507860da81e093b30854018813f2709275e0a08145028e3b4a4eac62b0c6a11c22e9c1b30ba601341fc85b3226a579c428945493a303bca0849cb8e2e4b12037c07500dd271e27a85610a8e43c226bc6872c550e6620984d726aa0e64b3c49c58a162706463838a937f3d8476682ff1eb926263a089b713122a324ddcaef0a922bea4dbc9b70a8a151c54049b7952a150c54549b1973e150c5d448eba9b223aa4d5c3e70a0126a6070807a934f03841c549a1881219fc238499f8bc22fc24ccc04d043601ea4cac13106151b2e25286cb1a25263e2799568931b1bac88c9506931315245414983930615142a38b4893072d4c2a48b4a93032d8c5ac854316a125f637586ef16d1203e40790ca8b531bac2d4487382de21cc50b497b81de51824bbc07300f20b624bac0c71d2907a65a38a7f03d22e4a4b9c56f0ada430a4b7c3c90055259e23e8bc492c701e403a850c92bf0ea443a883b017d256e30686bb0a2d256623e910291e73f9482882ff1e050a16142895a8d7f1db41c34285850a2a9453c86e70d7e1db4960838b12b22944158876d0e9a2a9c479872d1156445c23d8a411a720b1c1648aa310f619b499593508d7f1afc54b495ba356297a35fc285154a1afc55192db12b6257c5289383226a4b924afc74d154e2a8c55292db2802237454291ab14be198cb188a4092b70a14552874d154e0d9c1ad8a5114be500433188dd148258c454246bf850a2a943a68aa705ce0d9c1ad8a511a72297c5208377088d0b9e3b58386850b0dbc1428a6d0de24a92142ca790e9a2a9c9ea801915462a5c336864308fa2aa4547854522c622ec35f86fd10ae21643288aa110ba105411291d10d2e0a1452041e385ce078a4acc351258229424abc68717f922b62bb88ad0e5d00960148025097125562f092f692a33c2c17f8fee9297190c23e869a929319bc4414947894e100c1d4930f0932250443a856b105610924a0c3a924a24c3a49dc36b030924de03b92b89257036427bc4f909ee470a492d6790c7221c40fb94c2920b29341a98b2491bb13ac2b0468585ba1a12412c5470a8a31021cdc39b07151e5e2a3854918cd08e60fe82388ecb092ca1443b9872e0ee23b1c0d319b11d2e07891508e9303bca1a473181ae51921e1c35107851bdea3384230f2d056607a81588d8b166437986e08d7310542a2928a8cc3151420a87470e922164980465b842a575a2fbc65f26dd17760a69468847319fc2ee83cf018e0abc11e823911ce00ac09593048be70ddc98a45ed843a0c5a2d7c5ef297513a62fa915a882b1054243c36f09d110562a288c3178222d420a85ed0e8e1d2435b86090cea1ca424385af235a316a2f6c54511864c1a20ac54511864c1c2a288c30e92230c45a85450c12105497e8746882b1514461841518ae58c458a45af8cea17d48eb956a89d31d8c1c3449b8aca0f4a243caf723ae2c6220ac6710e950be62c8830305f2540c2d640a983725134ab684e88037150495e85450a86150400d80a918b1066633d86550eca1aba054c1311442459c36f84f1079a068204ac2172a79006e2d785450a86150433f83d3012a0f2c1e7819918ba19bc0548be508fa190c20a8a8b185a2e7c00d8c5f090e17649c185df16a21a448b9939e890f19fcaa2849b03f607d403d80bd033e0674095815d0055006e2a1854500362a2a20ac5410cfe55142a1854507a602541e7849b0cde0f2c11382b30c8611f420185430a8a15a42a0871b0a1e1a5c447918d104a1dec3ae84250b221b1435c839f1bce1474926815118be1bdc32d819d27c202f403d40a98b5e15042a283d30a86066462e8095079e0f2c33f87272a8a126c03d81f50bb24e0c19185df0442087c2f98b5111ce0bac0548c53173e2a2c15984d48333105404a83cf079619fcaa28199090e01ec24dc1270efe06860d088e6890f126ca064451a20a517a046c08d016110560fa85f70e6106fe11b80a502ba486a0ccc0950cfe551423081bf0e6207ec438812b02b606621cdc77f10ed06fe33f9545012a0f3c20a88e708c2114431c862507a60f2c2ef85d50bda314c87a88770d6a0cac3b2812b18be21c40df961e812b55742fa80952aba19fc2ee821b2cba0f4caa2839b08121c9c23683fd00f6177c3bf88e7073a0e7c1d8843518a6438465c8c5e873715a4aae867f0bba086cb2e931d2a8a0e6c05e848708da1044473877f0bf201ea243c3fd09410e6e23b846f10e20ff4095904d0941025633f931d07a65514287848708ee02541cd812b0331121e1e9867f0dbe1984243812b0206066a330c0bd2aba19fc2ee821b2a8a0ff43bf807a87a719fcaa283d28b5f15142a1854111ba19fcaa285af15f20f4e8cd83d3026207ecb2e88c909e116be33f9545270243640fe91ad079e16bc06394c30cc211cc11e88d911ce1dfa46ecb172c623162433c57310ce1a4246bc2b329f9194638d961a8bfb02bca86929a8b57102c1ce4441805e00cc01a80311dda38842208ee88a530d341ad836706d614a42d588d70bfa23722d5c02f0066193c2d58937125516ae37490fd11621fbc482890f12ad14a61b5836706b60dbc1a6802f006600c44b9894911fa08a416e852904b21f5c3f78925061114a61a6860f0c8a194451189930b5614a22fec6e92ace243a2d5c02f006600d42ef85fd140e)) (q (ReplayFast.packedGroup 6 0x1b7436d810491bf237c92f473180861cc2551c3f729ed0e5e1fb8397296d09b6136921095432a845518fcd041e40d2554caa91f6d330e11089a8998337c46b940c9a5e24dd40644a1b843a4dd450d4cbd84c209bc31d4a118c3e56da09aca11026932de19493e704474ddc111807a996321c42384caf806204f48e14cad87ca0f7c84e4cab92d2470c09e8ef6994f29e47bb8f530e963e52650c13d02863bda29ec53d1d9e3b4c17d8ed4811f56a489f808e971b32845c68f0505fe3fa2652d06f200e0bfc78b4ca386d60b3c1c14c7f98fe3b5a15cced105723e12650cb8d05fa0bec775405d80ba3fc264dcef1205e0bfc7e94c8f8c821914af84c7f9f2a0bfc7bb4c5583e22e748c18bb897fb1ba4b2c4bcd828651725c6cfdd1dee0c0c8294b2586d64f9c1944b1586d60e0a586c031006a00bc7124a2194422c32398c0470e6104d609a8ec702723b4a542c21115092a865518aa0944303645104b0d9442037406a8e34851f0a3c6d5828494a329441068215201d2b36313963893f30bec08f47b1810e1c7a082c105109d016602c80db019a27e474f8e8f1cea399c18187b0946705dc0b88a3295733c7c3478f2695533e2c3478fc494bf010c52f41bb837600aa4fec0d913f927e606d89f886830d6c1a0818894f329e476b40cf819e27f2519c53d1465284609e8a10954f04dcadd81a2954b0ac43478a7914da3df43a58f58819f03740674aa38426082c1088a971fc12a865478a9784023a4c1024a8f841a08547ea4a8584163f8253cced10d1e3b7a536cf850d1e3e72089c20d05fe044a52fc045008239ba4cfc99f17dd29467ef820f20ed28ae0218a2a949b39ec17d8e809483013410c807a8a7b14f417e82ff1ee928ce8958ed305f63b3a4a2c0411289274606689d092e715bc2b89048901f25cc4074a2b808239b220ec215083918464eb8610944b0e948884135827e04f409a8f20935301244d44a219442034c06d8e42944338bc06b8f8682db21c40b6469b8d3639f40658e2e943b287451080d701a23852510ce3501963a1a50ec0d301b6033470e4a11828604dc76449fda67e4cec74d49d1827a58740d1469b81a6033470b46998d36182434c49ababde12824c8d2210dca4d124c1c6812a89206623e949e819f033c74347fb8cce02321edc3db216d1ede02783ed00f51eb62b889aa8f57431c2b890ce8e6301047394721819e035470a471fa79602d2315c0e313f910761f587fa8757039c25043138f460c4a089c13f271a044a180c6572c490a7e32f81218de64442077c13d011e37443d2800910320eaa02dc7230e3e15a4315805b01de04842b6856f146637ac67e817f02ea0fc40a6853f0a1a3304698841b098e139c1708d190f2203d43d69410824303bc02d862b143a1c8c38f85691be6340c06d85711c0238141f8814d02ea28940bf8d370a7e143466587090836139c7078da905c2001c0a187c90f2103be02d80ef1b5215bc6d040ef80b615a407781210ade28cc180818302f60a7a180c1070e461c8436c8db524be0bf44c0429f8ade330406987230ad228cc38f8d31053e594ca32429f827a44f2090c0ef00b604f4018862b143a15a46f980db0ae2380470283f10242060c0bd8ccb1a6e0a7c3c8850d0e12052c70780070f910a7e20e87312c52375a090c0db027a00c46dd82fd0346516c3df80050f921c2470740ef80b604f431584c7053e37cc06d85711c0238142738d2301de04846dd82fd28b50486077813d030605ec6658d37010204843db8d8d0f560c0468487a3083a1cc48aa810e853f131c391871f0ad215b42b78a331bd6139c68c89d11b1a1eac17e8d091b6a060c0bd8cc11a6214fc069947880b718ac50e87230e421b642b48d551ac228446ae899100b6035c655817902fe060c6938ced1a96497c6a3829f05fa1e843d48981098e139c4458d0c9303260c4c0499187e204cc51089911a19288609c8d4680b70fc402d8d0d09ce052c286405b94560fc46aa8a2100b60fa43848d6480b7010c5208ced02fe05d42868cab1a4e131c7a280f500b5290602180310ef21ea4aa4850c9443010c5158d550e461c7c0a68d4719da00c4384853f1aca106c1f491e50d1e350c1c08a211a9528ce2b78dee94571c246b282151a8d2896018802f1a0605fc6654a2185fa1ec250ecdf91ad615bc7094a1987c251d250ac6210c621122508cd610ad6356231ac0d70ef21e64a2f462b8c5618d42364a0d84ce5422102ca0d1422084c10290189423283480a82092069283610382150422405a505cf81040e3e62504c2fd06063f6a503c1432c5928160a588f48f930854aa6411f841a3a8c3fa87f70f521f24a16811e94072c8c5a8837715711ec609a87b128651356819906d0d1e41ea008d5c909a9002e8fe84bb0016004437b424b9d1a3a641258e1a801b0f84006494984562522500c5eb03e127f61fa84a093f3033475249f3831e231c15349c58a1227124f8c3530452193cb30833a93d707ec19142318462166432f863a86bf08a41af47d9890e31fa37cd0fd11661d4465d86e925ee177c4f5875b13fe1f6437c891b270227ca4f5c34f11621fbc16e816f0dd2073c184813f045222cc90b8cbb25ee085450b83e50c9e57a48a149e78c9e59b23aec71b08fa100c34b888f231a57ec3ae48f7809223da4f0c3f52715) (q (ReplayFast.packedGroup 6 0x14eea7584a70a8a327c55886e7262222c441b84bd073e14ec09881a183420c9235ccc9f03a61ae2396c72f12b61cb2442c6e91681218638c86fd24e6472a40bc6572b190f361e685868bef56a41f092088a9b17bc14f40bb8ac602ea1d6d0f90be50ae632382848177121c283850500120d341b3836b06b60e2c38287090ed60eb415c854d175e2d7c6448a9b0dd20b7453780ba8a9b0eb4004854d0bee29bc1a681d9134e0d340ec855925f24e5433886fd110a25aa2fbc861171d1536004854c85730d6c1b58367090e141c004834d102e054415c84e50bee544a1d6c5070a0a00241a68943075a2ebc5af8c8915361ba416e864f017708a44f3872b160e054405d43ad869a00244a1854d118a0eb45a28a7b0dd20b7487e864f0452279c455872b15ce438c0a8938127324e54b0291ca875b00241a692ed1156445c1d68a5308f6269eb188a42875b0d3497688b50efa22ac87188b1106e0024279864f0452279c1d68479134e4e6420492f9272a19c437e91cb110a15048d78afc934f1b9c1a6815102ee05ec39584430d92479a05dc13109ca02ec65b43ad869a1aec2b98541075a25aeb188afc918b2e3cadc92f9174a350c9ca454d97862dc4557854d2c62074a2a6d3a710fa23142a64943902e23de0a888e58aca443a430c34d170215645d285451199214e33095ed15210a2e459828b22d51e6e0a895f88ab30ae42ac46bb8a8a1d2c3cd88610d761adc948481796e6327c5e28c35156208a416e964726211e6e4b5874b8a8a15ca2a6d19d25f21cca0e9cbc306ee2c62004c1d300120e043448b1a89e3520c3cd936089c7012450a4497881258f2036c64103b100260368008824704d4091406d86d61a240e98381134e0124063897700de01b43699166801300246ba44518c8245d42a6440d8c82214a1d6c4af081a565218ec50700d500fe320949d0a99002618e8009007e05ec0e9838102ee05341b58689098e114409cc203065100fe18e803f03a60e041fd80e91482131c09c431d801200fc34481d307f64e2c0bb83810836063c55c403f82f60026098800903a60e041b583fb01d20c740a6803e863b1a241fd938b0812131c0c3843f063a01bc7b78f4f1c1a3f1c99e829d1d850c761fd80e9007f2904194400983a600241fd80e90652141c520400983a606041c0804b029602dc100821d00123d6c7708f9f0e963dfa004c68903a60fec9c5841b07024e2421a818109ce052c02588d9016e080410e8b0d007e334c0048cd5008e470c0698e2d1c4e39343a58e40807f139c0a583fb271210d45868cd31cc642f485880d3007d038e0718aa483a7074c384838a840b083c10a8205063e3f3201fc047007d0ae624b853e801333547b38e59213e0b8418e8791008a00244a18817204623dc1d682172001059e0b388e483a713c40bd83671982060c0c0910f09ca131c0ca84e3164a04d451081d31f1e0ae46534d4fa40611ba6a3d37d0f813306278817b09ca11748874cad856629924c8c8e7064917de490811b228a17da006c0d70019184609e861091af191c4c847ad828a1eb2152c64511ad024e04982a4866b330419a4a8f87d232b2341c211151d102e20595aa8b0f19ec34142bd8b0e0af20eec60103b914ee208853a973319245cc4b2b8aca2caa088c03102210c76069831c8c0b1ba430244b38aca12ca0e9cd4f03a504e67a790790272048a6a1c5450dfa4a3a5dcc1f10bc22ee2554c04700823aca278c56509e2443a550c367228917de07685f691171cbc37395ae89cb065c272819c89e313c41c544519cc23c7476184511e9d048e83c8f4f024640b2228c451111513c66b885070e1214140248177194613c451083671552350c6a3868f1a6e41aa278cd71031e064c22c84f10dbe459a54bca97154135d69018d738aca11ba6b8c5651ad704c40cf4d65ab52068c0a18efa93b31eec3df879901723a847348ec113b23aca6acc1771355074e55381d31e66355610a8bcc9a9f34dc0e9c1a3154e1f0479a8f3b03a63ca26a3cd3720ed056604381589a873e2c8188e451a6234f60698bcc9a6f08445e64d31840a4f9c5474d2d9d5e0f7c7564d299cca3a5c17f8e8a92f73b6c791897b1f31349e744935f1c6d348e06b8dd89a43209463c4d1f953e0acc5854ab995723b0a4c4c989136e2a7a688cfdf20c241d483b85a51a2134667e186531a21344e8628e5f084642a2152c2a5226534466f393491b163202686d16d22e223ea681cbf717ce15245ed4cfd9f923e343478fb899f7239c1914cf999f2036c06c904499f33e3406e8fb894db29b47ca4cf7828604dc79b4cf1819a034c70c4ced843a33969f3928106450dd61ba8e368bef347c70494611b4d07760ee85f699c700c491441bb809e51441e781ba99bf4e6c34b4ccb8c7e1914142472199963c5234dc7210d353376201805e99ab0f941ef909e99a704f40a18f0095570a142f08aaa999b29448e14ccba0d6044c8014cc986d606324fec4092965221e36786dd0db6221a390c0d90e41033e4fe80ce836b09dc0da93e295734d7c7304aa587f6128253cc4870a7d2856070806c8c4f17ec03d430d861a4a02045c08b016100de31380368a47148c29f440f888a05fc50a42b9954a29e455c82b92635025e2078096888b18843188444862b1884318844c83c7497c0f18314820b) (ReplayFast.packedGroup 6 0x740c581972bfa11ac23180ad81120e0a055c0db19b1024e2b88dfc8113030c06f910b065208646d78cbd2a120b6404994a080ff0c2c19487110cfe175423840599d7215c4744401dab5a01fc044841b00b22bf453780ab01723f0c8668145015a05c408f818f01fa007475f40ad831a10c421c843f04820e0c0568d86817320944c4815f06a639e44d840ad9e363f0c8668e0520ea42a414e82fd0976274475f40ab94de2bf420d80ab02e2047c1c180e9015a057c24583751b1902b613580e91f8641d40698ccd179a093c10a8207201a435481583fd06ea4f9a055ca6f031a02b4218843914de2bf4245838304d6053c03d88d911aa080410e8d111a320ccc3fb87a3083a15b478d87491e99019e247848b01560e0a02cc089083601fc0ad81910326016469395790ae2019c72d935f1d71019e20d81351a4e55e40a283ef03461eec3cc818d0922122c1c183750172019a09ace4f26be3a9a05cd585023601d4037828303c202e470f824f1d21019e0a28ccd19da27e202cc409032606440ae815f0a8205c405682ad157218d41c1814f00ce0efc232805907ae25dc1f983c907da0f2c3d588df159a23548ae92cd055e1c840f584531f2228cc9138b6480b304d40a7807b1482080410e822114be11043d5897b00b2360c8e14067826a053c66089fd0e6225dc16c8a410402087411084410f5625ec02c8d65238627641f480668c6b0e0c0a7830086eb046446c807b043a2c320f0d3e703c2530a180c4090cf60c0416a87b708e10ab60b88191091e122c1c1814f0157231c6c34089815601fc537808b023e2bf450a95ad055a063c22c8375049a174c35682030112334a2e9d04b208e15b47c54375936e3f0c8668f4d2172034c55342ad815601fc537808b031a03e450a819f02920e0c35688d927165544592411f9cbe39742b68e36815701fc0ad8191032602ac1568a1d070609ac08f8d5d1f323edc71b8d271f7a3a2451583e706ea00bca2f879d0c6a1f241068a0b0f56174c7bc42e7826e068a156c07f02ba54241c140ab8322056c120913719a901fe1738a6f0322064c12280ab143a09ac08f8e371d123c8c03f82ad0f1a027208fc26b143a068c3dd8799023e15c47a382ad1d71047e72e945f1d7502ae122817107060b3413380ab04d60f5c08f845314663b6c98d8f2288a701642b88d6520e23d2c6a39008823f2e3408f441da0e23c643a48f4a85cf56b417380af031a0e0c2298afd02be107422dc149228a2364aa8441d883a4b1c057841b048a067c204848b08b2117c16781330232363422d8d611f363efc7928fb32bce13445548f7a998f3f0c22dcccd1cbd114e1738383015e106c122845d08a6116c0c8848b059e04cc6938ccd198e579c4fcce4b1c7e393c4fc8e28999b52b49704aa985f6280a1f7c0d3019a387a173c2e72b5a24dc1c189e1271623641eb83ef1b2e364caa392ab0d9a0a7c57e817104ce0984137925f1a324ce422a8d8d15523afc86680cd1999365e173838327160fbc49b88d908b6064416682c3070e551caa786cd25de0c2a366c6cd0e21364e0c680f92aa2046a6c6c8251b1a26041a889b09b230ddc8754d8d9cf220941a889808f1f03f43c79428883b107484d4d8b87ea11326c3c0e9294a0b64aa382190645047e7db8f472006047c8354d8387d20fac85f42318d0e08c2381c7030dc135c653083551659353e37486e7168d350e0fe8328815705c4055814f00f534b61ef90b29a431bd49de47ab8f563f12390d0bf21461c8425d8f1499ef033438f441da13215b47d440e7828e1072045c0e70115335649b8b2502360eac0c64b438dce1b943748b4299a725dc9c54ccd828a3332553c4d1154d1aae3b586aa8573193c15c49dd85ae2772355c7130d4f1a9c355838c9983426484b85711f5129261a883531491147e33690ed0a3d32de2c8871d05ba540c50b46858e3a1a12653c4f524e1271e23e89c6964b01cc03b811b113d27c6400877b13e109ae67b826b1e452c36aa3831695fb423c7d2856d21252ae68478fa50ae2422a537cab914de15b42b790be95733ef47e1856b1f6d2a46119802a94df43142b890cc942b3f1c868856d21ad27d6aa8914493df03343d849dd8d4602324d6c1450ae23da43d88eb8904b209462f85431a41269e3cb8c8c930f39e45d9495b9e1e417c17f8ff4928734b41f283d91d69231632782290e55214e06c80d31c8d1ae6109821120f5156600783e507b2379229dc9a513de0ea44c3404b80961b748b34123a6ee21da025c35b0aca012a05dc87d2929012e02580bb0a0e1414091431d83f600aa091d4eb10ed012e004804b184602ec2838505090e2ebc64486e706ce56944fa834d06d64af44638a9b19162c1c1bb81ac80970d6c2b1804a810b4594330404b810a02ec2838505098e0e0416b88771482012caec817302f6048a042c48701760e0405d85070a0a00240428c3518662e3c4d688c7059e2b9c4f38a7a810b02142ad873f0ab1021605d85070a0a00241a6808518ee31d45d292ed1156438c88b89dd118e0b3cb248afd06ee214a042c56501760ac4283850500120d3427994eb059e14ec04286e7063a1bd437992a125b64e5490f88b31156485c8d890e321d2472c30d8ab11452094a18ed4eb0a0e1414271831d1a9d0216282850729d6231c25380850d71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c0208e9c8bf70f9c27f453d8ada15ac7d042ff9e0e0bfc7f544c98992554a28fc1cf0c96096228dd1cb0e6514062a389590ac113a63af84e889d742342b88fa689a30ac434c40bb86ee02ecb03446f856600fa0d4c4a90a8606a2235c76b2ba11196379951c87671bcc2ff83b288c71bcc2ff829f07ee1c4222dc3ff0a19114e254851e88970704b3e444180520f5218ed55d28a20f3c18e443f8c8a0acc1138256883b164c43043cb8cfe0f2c2fc85d6883305ac41841ef8bf607ba1fcc84b09fd0abe0f593828473260c11c41238ed20abc1c5850b0a12048a1f6c39f0a990eb60ef967e8737129434243338ed60aba198c64b039e46f43f085df0562453c97b42fd8dd2146a124c419082e092401542c184722492157c70f0e264ddc369860307350ab63b586b0853b07acac84271a442487c327828484df1ba44e5426b8dce2212130c6f3277d096e9bb8d4303fa049c4f9424d86ee0eb444942418be6081e87c8d90840b254482c41a1a9d606820f7c1f528a106e6312862d0d5d069e0f782a682671a0c0998fe1041640d209ad377132102960178211049a0292099c2130409033e9bb832513221b7c2d540cb9e2a41ac17e908a80ff01fc06540a581ba029423e82c080ff203c03f40cb901e3f0205ac3f529ed02b635c8205209d029606e82111111024e11e809681170fe44cc408986520c944cc954680ff3f2c2b58fba80430bd429e8a0d04ce0084a5c4067808e0104742403180ae024475e8ce12c9a331200ec01d001e0e7c47c81890316019c018945904e24fda033c0a51ab634d4138805719b23472018d34d1ab637ec69a8ce100ae05143d8401d890e0074885815f003b0074033803105ea423c7d29057028a069c3df87f9066100c6018807f003a02b40ce80672aae48c44c391f313020b7437480c70112423c6dc907d06ee313426684c92a81019e03f818b003a00c40568067016a261c8f9808b06a6262406580af256e340c04983391f520bd40d387bf0ff2371482e40b580fe02d2033d55700cd02d60189556815b02d403f80311f8600740c481a70f761ea486681451eda45149a08f4c811326ec585407f82c2007403f808905ea033c4c3898923e60d4c7d280ad20ad033e04480b585ea00c400e8fc320ea02b60d387bf0ff23712044c07f02c2054400e811f0112261c4c0898905ba08a419e887d116e02b487e8c8c815b43f48f84089803a01fc08f8031212501fe03f8089015e063408c8665015e112c2458491059e01ec0ed8812811301fc0b08151006200740448d03256e10740458093a3e6261c37380ad13760ddcb3980930c321bfc61c40ad8eaa31a2049c9bb06ee59cc275916c8117302461385491825022617a8fc3219a05140d387bf0ff20cc483a407f82b609140b08031003a01fc20d80af031a046c0998cc700ce3e946668e4e80ff0584018801d00fe022c033908f1f4a05140d387bf10960224843946b2cde42048a283e31e7a133c27f408989960f7427f40679302261c04480668117056c12290931f86433403383750116051485484bb1e36046c0b889371cbe344c666408ba8d642e42688f4d031e022c237407f82c200c400e807f211e3e940a281a70f7e212c1ba91f70f5a4204845808b93c20e0a03fc06700fe261c4c0808986a2269a03fcfc3219a05140d387bf109614048fb83eb07ba42a486a90b9037217bc86d406798962e5c1a88b4a8063121c03f80310312062c1c180e500ce065409380890d0e07cc16588c7053a27d440e82410bfe27543fd408980fe00c40c4838300ce049c0ca818b01ca0e1c14e808905b208844fa4089812621dc15695090db22754010825b0645019e0c595fd032e11ac2318088806346ac03f801d0322064c0ad815d006205c404583830652053ca8488c703ee019c4b789fc8063064c0ae91ab226e00c408f841b0269022e6d7832907065424072821908120fb416c407f80fe062c04582af0705022e0c5819708d6118c0cb92b7015901fe0c8819302b601fc9728daf016a0e0a03fc15d256e09141c182cd01160c2c13583250652264436986df05da551c2089447073a513c2f7807f2af6106c6938ccd13f1022e166815b256e099c1378261061636bca6888d28063047c8478fa5028a415c0188e4f01a606ac3df87f90666081c106901b27ce3fb2018cfa502e2022c9a695091e12033c8458ea7207200c41f38041042225a2218c76b27ad107633d876b0d56537a1f7c1d525c90fb61c1838706520fb4165869d226618ea1f6c3830d460e1a1bcc6470dca44a21bac2d11a090c06923949721b501b61a8806c823f0c0408f835523f50c065b08b2706a6293a08fca9d069e2ec2068c26707050336379871081971dac96740b98dd20b7439540599cfe032c718401d890e007405c805914de0a741c140b5843a0b0c12e826903aa234c0ff938281270b5c1804059870602e40ca801d0312062c0a480e5053a576c55c8cc1012601641568375016a021c7b5811f1ea902d602c80cd1eaa3edc7de8f9901a2051c05a879d0f3e1fe4406833306f2080414182d8819b033438f89ad028641c21bac18b055f062413392e522890ab6072869d06020b444ee429d88b60622120c221103a27f416c405980b23aea049cd5d012637ba08fc5711ed102e605c801d0335037e01a91c28173) (ReplayFast.packedGroup 6 0x294243818302f60fec2c0800f073e18c436d806108ba5654abf853e814b16042cc859b12c65a12006c0a50d9e0034062c3810e190296007839f0c621884b1e818301ba00342cd859d00161b3c3868583009612542cc859f0c2e0dac54b81e7051e02940238de51bbe35dc4c540a580c6003c1cf93f901bd018e09e814319e50036005870900c605ec00640638c521664310859b2846087c35a9684801b002c384800d0b361674031804b092a01c6089807080c31b5428680610296221a038c00f1ad237dc6c08d071a7636b4106831326f5018e006800b0e120ffc367850b0afa138c0c1800f1ad237dc7088ce7199e0f842118484801b002c38483ff0c52188435a820b1d6e003401ec04b0a1900369f9800b0b36167428184951b0a060c00780351ad237dc6838d3b199e04f450c400b801e0e7c2cc88130b9e1ec4006800b01f2024401e80710ec2018c222940b0a7605c44278a1d00fa356c6f68cc52836519a038c6dd00ea087c18b950e80c7002c0ba800c807b002c0b9800c801700342e786cf0e1e204c007839f0c42002c01e80a528161d842e883fd00c601c44d580ff111102962e7800d014a1d8403188f8814b002c0068813001e0e7c31886211abe05e422484870a4500f6005800d0b9e204c007839f0c4205ec01e940a801700342e788130dba002c92f940519de24fc47c400b801a204c0bd85cf001e0e7c310800b007b1d842e883fd00e23562005c00f073e0f8c2228319001500362e780ef001a173c367870f0b32167c1f1940b014a372c1f98113007a062c9978d5b1b4a35f402b8a06814b204c0078599001a502c1cf84450a761ec4367870f01ba00f46fd8d5b1bda1d6c0d5801d0f7e131c42585fa807b00f41b3800d281604ec0c3403d801a502c0be86b8801b1ec42e786cf0e1e003c01a86dd001a044401e876119ae10b403a82010436087c3fb8317228a046ca0787ab01da0cb43d491410f5e028c68580c51aad028e06f800e807b18cc36e8111069200342e786cf0e1e003c1cf86310b3218842cf80a51b960fcc08681e504f6112441280a32cae0c5c6a6803d1aa634946ca842306722c7a01ec00f073e18c431084491a66221401e8339049e0834a0a8a568147209400783e3048a045c6ab8d531a4a35440518081071e1e4437b881109ea518a08bc245104a1ec402b913d10c1044e3f087e91b09043631986dd02220d2400687b10b9e204c2cc859f02fe0434b2b8317090e047c3fc410d801a0444052817f0b9e1b3c38786a927de50ec08b887f0fd20dea052c3e30c661b74088800d0f62173c2cc86210b3e044c0f2827b04fa2094b2b8317041600f46a98d451b2a34fc8898d4111b6029201ec3e3007a4514086427b82fe0032089c11101ba0f8c00687b10b9e204c007839f0c661b742cc86210b3e103c0bf827d2cae0c5c105880f11da261449e8cb3225a0bec6de411183020032086cd170ae2346a006c5cf0d9e1c3c006810d085a0612086c1110b9e1b7492f940519de18cc1a48813021a121c13d8d4d03ca044c69287b706722c82089c0570e690436367870f0b9e1aa415886dd24be501467785df0f62204c12294370eca043467587b71a8a044c69f410d87c6003c01a8057284234cc44280f1021a1e943d187cd0f260834a1e4793ac8a1e023b2c5990b362d6c5ae8b4116be2d843758dc282230f8c2e786dd24be5014677881301ba082c0888765127a1eb2088cd5719d634943db81108ecb037439ad421175a34ca13dc6330dba0d2408f87c8801b173c00680ef81de1d82088c935022103be2e786dd2d050036367870f0e6a173c0c1968907021b7418d87b1001e18cc31080dd04f6082c449882501de354c3db800c81df003c1cf80ef284234cc442941508464dec6c787a50f261d92449c0dd001e0e7c318862108920f8c40985990f5a268c47689fb13da26142c2893c81df082c1f1800f284234cc44280ef0976368c140d37b225e0a02444c75b281e007209dd1450276003c6ad8ded1a6a3314211947c910b35ec2b88d788fef015c6a080d519510c6600785990a760c6407687f71bf521860079427014634ba412ccbf1951037602b8d5301ba35023d4c7a9001d204e3678926901f003c01a878119a234246a98d2528ee32a23fcc00f073e35246de8cb528fa34aa3fbd1fd1a011f260078db719ea507c69547ad8f92003c01a914119a221346ab87b723ed082e3d68d6d041635ba09dcdcd02751ec63d88db11aad1f86023804119b50f8e00783e107c637a23e4ccff2871002e0078dfb1bda34040058cc48f6f003c1cf8d62885b10f421647b1828e05146a247ad9ada362209dcd570276342a3d5c0450086343a3d4c3d907c637821edc3e907ce0f6a3cfc59b0e46104c98b479da48e55f23aad225103a1c4a3a4ccad15a50a5633a82948e63140c9154721809648aa38fc215041e3f6229ec5d51b3113ae844853d09d509d622c819e84c7098c13a863a8cfb00ac464867c89df13bc02788ce8d73003c6808d35283e37ea356c13103411aae2b58f888d471aac35190c107ca4282355c3e70d55184630889d70d591ac612182a28d5b3e5c09f81431db11aae1f083e9214d1a8e1f183eb21491a76283850500f5189e02180411ce117e62fc86268d0704c499a91668c6b282477382fb1de90bfe17f90548c33)) (q (ReplayFast.packedGroup 6 0x15f49bc434b86960612222d1e12b51110602585dc887b132c03844378f6a1d62187c30f02f110be1f9853d0baa1102216c04b12c5108e2b8907285e715bc2b6906882c70bcc0b1926e871b19345a1921e870b012c388436f86de24141aa835114b50dbe5d38a93069e2d5a1b6c64f24c65124129431b88ee18ac236426b84d646ac5c5426b84d62d04171831b18460db48b38c0906ce0e0c1588385064610b40f58c270dfe23ec686889106ee4584572889506dd0e161c285df04d62d04171916706ce4b941c1821d0a620f8418d86f5134a0c8caa891350406177428680b707e228921c2c26b16820d9c298831b18462694a5f8ca3183e17841e58c2086df07f4610431b934a09ac5a0828b86ce1dac37a870d0a62180c43b838c84d709ac18d8c270516308c2118c25102a0dbc572912306ee307c919838514ed108e1a8828b18460c6c613826b1a7252f41c58ae52466307c158837704564bcc4918a7685170c6c613826b06da268c3368487184a198c9cf8ae511660e2442e8a7705160e2c60f82b10de60c76911869286374afc135c76b04d60d442438c2484d7121c3a68c2718460c6c1bb8ae505ea0b7438e836d13463094135939f11564adc8718a7704520a2c3958c1f02a2525c61085930dfa472ca4c826f0a82144420084a30a5a304a18dc74d184e19b41b68487184a4e7c45c83c31156223c1158ae5044a19b41b690e3233a474461042d383020c6a0fbc50303ed0ae627a80aa809f5574027831c83c307849f3821d2b21086e211821b0aaa086c091821b0aae2f944bf8be10c8246ac5bc89150d7e018c1a681d915ad086e2438bdb17c60b4c59991ab16f21d345f282b917c21904a46866311562b5c871821b04722f649da8bde857346ac5bc874d17ca2f8c1698b330ed634e4a5e923315ae0ae433142d385a61d345f2442d8eb60e1a169cbe306ce2f2437382d314d2193c96a88b3242e10b456b913907062de415883530452094c0e092e4885b279c6748b7885a72f245f18367299e0b4c95b8b7917c22b5c1bb822b0cda25b4171838311660c8c15887e52765108e2438be284371d345f2855f08261c8c4bf816126aa0444acb84b7058214d456b8be30cea0ddc00a844714d22ccc1b892b517ba4cb45ef92e50cfe086c1c1441785c64b3c4b8877f08b502ae42c877d108a4ffc2ba8573015646fa207c543095246a427a931b09810b4e3b582d2860f0b743748351060e52321f1c6e906a2523416e87f2806b07d401a4237846e2a420bec437085e05f21f0c36725e10d261a483190a1614242be858307161afc16783c507b305ec0ce43c589c6080c1af43978dce1b94614438fa7060254972437b8e0e1aba1afc6d306450d6694e86c486930c64285850910ee1da41c54335ab46066a0fbc55314261b7c09893ab03ed0cb611c8c1686570d443ca41f7919207dc19543198aaa245218ac36b14210c4e97c8c0085f319bc23742f186ce1afa169c2d10a6d002e00584de8547002c35842638016098a147c00b0e050a260058cbc84f7002c690426d801609b211dc00b0ff50236005808c843f002c490421b8016579a105c00b0789079e00594a083cb002c15141ad801611520d5c00b25f505fe005937e81f7002c07d4101801604020bec00b0c7505e600586e082e31904afa416b845649520b3d165178104ee33686711931045e416848882271adcaef4111804600a420b8830821b4e040f841058da61c3a07fc7310e4103e62a4845281730d4405c40bb8cea02ea077c6ed196d03b636f816681bf0844698403180f200c206ec36507dd03163688396816b10bc05a40a5a2de124c8dd40a38dd62e62048c6430eb901ce37682f880e305141ac404d809a23ba031c76d13890186375894680af1c04421404981b234da01ad37719f500c6039823a802b193c1af400f8dd62502006c3530359002e9ae800b002a1c24030800d001e00d41cf86dd0b32167c024814d00ae018c18b932f043a452405b824527f2062c0488d5b1c0e36946708031143a050c10a894480af0124030800d02ea05fc031852510fe1fa402b93f680c74fc4024c061001a005402480710312002c15e800f073e018c18a4071802a0034030800b00920af421e88f903090126006804903120634031c0ff27ed0126007839f0c621884031844900c2508c00680490016005431486330ed621ac03882891b3a18c44b184d71259018e24380490db61b742cf859d0d9e14fc0b5855f2ac501263b6801580c21b3c3868cd7002a002c0248334802b0184367870d00160ffc58d800d00c6005470540638dba497c18b814d05a5005603086cf0e1a335c58d800d0c421ce4005800f073e18c403182f1089200549c9814b00e3029c0bc810480c70184a1280630d9e1c3466b800d0c421ce4005859b0b3e16740518507029a14fc24a816b00e1028e03086cf0e1a002c1ff88771635018e03086cf0e1a002c1ff8b1b0a1621da030c00d0705015e9c19144801b00342cd859d0016012c24a800f006a356c6f18057008e0f6403087091b4a21a470340619c1600360c0800c8097140c025400d8d9e00340308cd7018901860c187f70b361674005800d0b02012c24a80610e1215641fd800f073e16642cf86cf0c2e0dac54b81e7051e018c286814b1a2a028a030c6cf0e1a002c00685810096) (ReplayFast.packedGroup 6 0x19a45b98489240e07444178b751a12172c41a8837236222c4a76921f049e509a2e5c4a707521a7c0a084bc83a31d9c32a86ae835f06bc12381d083332d1c59d8b63033213cc35c854106e6172c2ef8b7325622dd4378875f0e15066659d8b63094e16844be83630b4e11e435885df0fd62dcc0cc8b748d732cec5a38b630b4225f41d4840309e613d45a886b90ad61facb2d8b750bbe1bc497c870b16de1d7c2f08b728d7316845b18b4709ea2d440548b3b0752143c85485cb0a7e2dcc3af90ae8d6b129c11482dd067a201c42c851c8d632d8c23e8b3a8cf3215c460917f0a3119de2a2847d0aa517ae08383e08b6b2b1433b85b5159e1ac4563867915961d3456991d703e21bf42f545b58d622b1c2da86b50d62592456346b5956a19dc33c8acb0e9a2b4c2a286b1158e1ba43d985650dfa0f4c0f846b18e9a2b4c33c8acb090e2b443588acf158a1b9c9168ac902c21ad49769277069a2b0ca6b92d5146d1ad62a386ff116222ac42090e32236472c1df8a008d6319e4565874d15a6151c2438ad10dfe19048dd88bd0ef64e5c56246798cee15543a68ad30eda0d242c58503158e2b149169571159119de2438ad08bd746142dad4e1159113a625485490839081e103869c89c306fc027447b883e20e434f43698dd6493c25e42bf857e2122179cfb5012a09fa0fbc2f31f2e3e542b58f9a83b7076c97241ab8ad259cc63b854318b903ee07d811a810b01b43a68bd680db121c5ea81ab16621ba4042806d15aa5584157965103ee086a0d5c06d15aa02143b68063259d02162438bd504d602145e886fd06d21ba43728b3103562f3a1b4c26b17aa048c46e87b304361514a7082ae8357121c5ea806d15aa048c89c93af16ee299c1a989392c92086a042c26b090e2f540368ad5024602142f78bcf0dca2374a03821a810b01b49c08ad480db048c03685df090e2f54320808516621ba43318b7706d22f3c379891904d6237410d81ab27ca138438843698246121c5ea8641010a2cc43318b77298e16d2042c47b0246121c5ea864100da177c33686f50e1a1c443b68ce916ee0ddc00a81d914ce0d341d68bcf0a620214105c20b07961432042c26b055e0214953406d824619b403684e916ee0ddc2f5836906ca2f5400a8a668bd701b42748b7706ee4b940e085eb090e2f522f5c1230cda005453394bf2c3e2f3a274cce900db13a459881230bd62ddc243806d17a917ae0918c2d14ce220445044e986ee13a22dacc2d14cd11ee23d84e9a3562dda23dc123090e2f543208bd10cda0ddc33180151662299c23d85df0bc213a223dc123090e2f545e886fd06ee56244608cbb0cda005453386410cc62cc4a5f852f29aa2f3a091c48708f6048c5e9447b97a61dac1358bd508f62f442f582af0cf22f5c2a285b48bd753845e4847b17a22f4c3b5826b17aa19e45eb85470b6b472c45e85b505162f4a2dac77b17a62cc487e923314cd13a67588bce88f72f4c23d867917ad11ee2748bd50cee09ac23d8b770bd651ac2da8bcf0dca1ac48eb821a8d634b440b482ae8cef11ec5bb876925e911ee2748bd50cee17d43b593d914ce0d4c2f5946b0b6a2f3c32381d924262b521c4c1512b850cb61a9822906d90abe1c4848723562e24157876d0659105e3b692f487131d3460e432d865a306c20b8c190c824b0459f82dd0dd20d441c48a750452583c39544179a720cb660d8ae30eda08ac33a837702463064320916911710abe60d832d15c60abc20b81d8855f306c135832d15c608ac1bb834d06a22cfcb248c0707061bfc2a382b1055e22a2196cc1b065a0d4c95b8a74865b0cb420bcc1b0c9e191c53a847b18290cb660d826b065a1ba420b8b3e865b0cb430386b4865b19c4196441784d659246038c1b082e1dac49c8c1888f71ac44559117183652fc59f8c2d171211ec95b8ae28d6b58c460346b198361ac49108c150c064b2459f46b198364c0c5e546ab8aa20f4a06ac8531f1a035471c46a987ce0fac85a46a1829602da34ec67527611a061a7824c8b07160c18c467d8906470a326c22b017112169bb848485534ddc15441f7a6ee07da145d377051508de9bb82368c774ddc4e04319a6ee0c621a4d377069104469bb81108c674ddc65845f9a6ee17e2318d3770d3918ae9bb867c88334ddc20c401da6ee0072076d37701d918a69bb8ca282db4ddc0b64063a6ee018a11fd377047d18869bb891485834ddc1604343a6ee0d0a05bd377016d01ae9bb806a80cb4ddc0324617a6ee239a174d37705d112ce9bb84b28c074ddc47045d5a6ee23622e8d37711a5173e9bb88d08b3f4ddc46342cfa6ee0b3a2ced37710f5166e9bb88708b334ddc4284581a6ee20c2015d377005501ee9bb807a8afb25cc821442392e64112179c2f3084641b22b7c1eb0525156692b847d0e29148e7c685231f0d154e3368cde8a7b18fc5da453b89e61d2a23bd0f10e850d8e324847680330d8c00c4537a3b61cba090c65d024114d60c595e5031914b61b392e48637436c18d45238ade1aaa26fcbc316e20d3c557429d85620a72169c2d3062d124e3779558890b104c0b0855f106111de253840324f911be2a2885711821a8428b445b84220854349445586ce0e3a154d1d103fa436434082a9047a0f4447488e7025e4c12049c0a7012503e620180f888a7193466e444787e2))) (q (q (ReplayFast.packedGroup 6 0x1c6c25388bb2a0e1f0c0a98155090e026c26984cd0f160d8c25e8839106e20a44589309022e035ca138a352aa9026e24381990032020403080132362541c0aa815305ba1bb42c8871b094e1f0c20185a5038e168c01982450b42026c1b184bd07d220e441b882911624c2408b80d7284e28d4054c79110221dcc3c585c5078d026e0cc801900c2168c2d28081002646c445d84870a82100c2d0850f09e6026c2128827105220dc459869f022e041c1818c5f01520c6429f836b2cdd026e00c83eb09e615040cc86ed0b4211e42b5809b0b9620dc4588117191a1db42c7409b8ad6098a009c48705ba1bb42c88bd7094e266c88b85a5038e168c01981c10b42143c6028351243e22c441b84c3097a042c08484f307d6026c30d8405080e0cf40098513104203c495d831917ed03c65f284ff0aca15a4054853f2151026e16e871b094e1f0c1a8921f116246c42ef90e900be13245f2809b11061704189409b97ca05442a084f304562b7ca69813121be030427740618102026c115806101df4adc56f406181de46c404d822d045e186c307819905ba020412286ed0b4201844dc89b503a20d4408b88b3116232ec3f785ad06120c141d0813f021e03cc078851c821f1dd4a1540618b221c6c25383a900c216e498785bd09321f0c1b48875099a20ac41d84250b96035c15f85fa813706642d0809b094e021408788ab041d043e04d84a7010a192420189b5137212b4255819905ba006437685910e36445c44181d106a21f1490f833d116205543f787570612085409f810f0f421f3c3b887890b860a340f6409b83320b7437685910e3603bc04d87c281df06642d0886d115603bc987820f83a2045e1a8838c81df08cc1a891b681370664040809b0032164438d84030c92220c2e080ef03a20ea4030930f0b7a1264007887507d61334415842501ae1a2c08b41d1890e30da077c6490e36164420188830cd206648d882dd0032177c37685a106a20e3428e88ff116622c40a9815519761fbc98785ad06120c144dc8c31074204fc08785d90f4207ac0d887708137445c16e86ed0a1e121c602864706a2487c19e88b102a21fbc184810706d6062435f853e810300640cc86ed0b42164438d91ab03d2129c04d899b132e29cc5c2864b039e0b741a7822901de083c91a95e904b2084c08a8081013e042c3c88309093e1f443f887ed02a632ec88b87c30b5a4e9c1d187730f120a1c0e8420fa42e22cc87e8232822b08a41a782dd039e192c37687850f2204540ab82590fae1fbc671830483a3171c0f641578102027a08ac229069e0b740e7864b0dda127c4848155013d03be25383eb07ca0da2040c34f0102101c35a409b8b4246ac0f484a70032066437684030c920ea40ab8569022a073c2c283c10b7a12640078875005e026c2a084f3105620ec21285cb01de11e40e840efa59a2f1c51a82dd01de21cc26689da822b16848d581e907521924201801903321bb44818907090e4b3408a8ab282af083c54f8157048e143c54589b7194d091e37885df25f22ab42f08ab127aa1d7c025870a841f121c0e786490b0a0184646415794fe2acc3f58a9e822b487c22988b3116232ec4148837261e10aca4f85cb039a02041f480d723e9006608a81570c7e066437680191156121c3948c04803304540ab819900322e14243820e803300643098487180a1acc1a88a7306d60e0c158845080332f5c00c8b85046646c435994ed14e60544637401997ae00645f291b10c7e164438d894915be1e6ca764019a362129c31f86ed0b221c6c00c8b8505ba1f0c3808c01129208e456f401990de2fdc00c820f980a1acc6168a72822b055c0cc86ed0b221c6c201820f094e24cc1d4863d06e643dc08a85a701ae21b443a847d07ce46c441d95070d3e172c0408109048e09b426584cd07221f0c16e82df2c4627fc51a801912f109b6107819902ae129c1b985a70dda100c08a847d07ce43dc43a883b0b96098e27f854b108d091e1d4863f0b0a2ef4a1380730f2213341fc420f82ae06642438c370d6629fc2018689185a4adc5c98aeb06a2532c11587a682af06640ab8c35090e30dc3598a7f035f0dac1ba4157835e055c601820f03323014359876f14e5083e39e8c02835f055c6018bf7041e13cc27a81af17c908ce2438c04835f06640d786ed0a1e121c602853f0d6629cc1198351185a2e12119c647243e22cc4558cbb236219ec2b281bf0b5243a48498e050b9e0704200826d04c608ccada420f82ae300c0d78bf7132e266c25381990dda121c60292a72c3e32e48ea88a3116207341d38863106e15cc26080db021647920d7c199090e2fdc0d78c050c8e150c5f284a70dda164438d92a72c3e22cc45888ab039e20dc88b8a7309820c0c8eb8c01185a58c45c28adf0ce608acb2a95a6835f13cc1994157894e066437685910e36100c31e837321ee169c08a886d10ea0f9c2b591b11076541c34f85cb010204240d7884d0f7213fc26693fb02ad07463b38588835f035c40f848883332cec5a384a7033206bc0e885a6835f2cec0cc8b47094e16844be83a9035e20e425e81d189e60c620d7c5df168e19241d48403197620a498784252612083c06b83e903a2020c12387cb035d07465a383a90c9220a49848403084a035c23c8cbb261e15a42d0897d129e254c2c88651083e) (ReplayFast.packedGroup 6 0x3402c801b00520d6c040801a80531d245e2401b805202743258059001a006400d835521fa22cc90b9235044a186c113805f0b6a05448bd401b890e00a404e864b00b200342d080190026106c5e38c9f163a19bc04f8c8d0036327413c950512a9006e243864b193e19bc11381cf00361f5c3f1889104aa0a942ef945103d65a0200dc5bf090e129c40d884125ee177c00d93e52aba4be408e83bf18be13d426c409f890e003420b8bc6813b00348d58a6481070dac02c800d002630b4569866f015e00642d0897d0df64a9c459885d06d601640068013185a2b4c33780af0cca18fc2d085e103e2020c34b82b104fa0c540da4083801a004c61685e103e2177c05786650b4211e43ce955c80b3121c014800d002649ac5e38bc5258e299435985df0bc20432014c00d23562cba006c019002600a40418b73090e295431f8337094e16844be841b0b221c6c9668b75243e22cc45892170fca20dc420800d113a0b6c02c8ac12c620eec5a8840f16c50166114866f056610fc9af856f064500362c8863f045216844be921f1156129c4598cbb242e02a40e281cb222e253c4a986c3001a02740a8815302aa035c202851300661ddc3fa878d101a03c4560843f065e0264170809f1f36511402c845d1f2903c6141837e81af46c438d8517129215048838ac08153462c13985df0bc22b049c08b6e810700a400c85a112fa0b740418ab1145228b4325834f0452121c64f921f0d6623c43c388b311620e9c10a92170fde57a467183088107020c00980a38a721db424692e2810700a419b80190b4225f4009841b090e4b340418c8d153e27fc03040838c7e0b740418ab3243e22cc45888ab116a32ec41b91170efa02740a880a3039a239448389030a1e2a2c4db926d26424aec880810b074e19f2051c7ef0a1e1d5c8c5865b0bbe178455692f9151626dc936910101b62f32041c2dd094e16840e782290106445c419833d02a6028c3eb921710361fbc45992f7142e25540b783092622177c13c84bb0cfe175c97c9461077e317c00d84d88147020c88b93a70452073c31f851f005a57a42e48156810708a40e7863f05ba21b43e987ed236e243497b95e9061228d42f385e902160452014c013090e020c9638b1d0456028c01487e510ba02a40ad8487193e4b1c58e866f06d618fc2d0838305621a4c2ef84e104f102a62438c9f258e2c74337836b015e06148a28383032e0ac419480b30add00a600c8487191a0dac00992c7015e199425385a112fa20e442b8029030a041c8a293210986130462f839f09e61594abe94a9296900a60df8487191a0dac0a8815b27fe146462f854107a604c43158029221a0bcc1a140a3a696004a041c01301062dcc963836b1582028c45992a6814719bc00c8013015e19942d0897d0a1e32ec9a580a3231655cc9a840a396c625b445a877d0b42177c2f08b6f0cfe4be42eb8b511302491cb219100810700643238013015e16844be82dd06a2487c45888ab106e445c04e815101060dac36381851916041c8a293212b863172041c0190c8e0b741a885a112fa487c4559117013a054445887ef106e22cc42e8013015e129c1b58185020e020a04ed51700bd020e33284c306120e7c2d281c12afa09dc23c84d080c318fc90f88b10fde22cc90b82dd039e08a435987872bd20c242f385e919c500660e880190b4207a40d78c35003216840f4801306d64b1c57594cb00c20206158838280c3168400c81e900c218e43178013015e2e4c5a383510cca1bb42d09351007e177c2f084791862112492385d680c3168400c81e900260dac05793dd26a60c7c0db832280332d1c6168013090e30dc53f8019186a01842f08c310d4a531c5754061986e29fc1aa81cf0dda16840304019890e30dc53f8355039e1bb42d080190bbe01868c5881b116209c200cc487186e0d540e787250dda205c0f382b1044a0db2009c0190102004c6168b9280330204041816306c208d424380610806129c00c85df03321684175926f02a20594a838857013a492c32c804f04f2327a041c48700c2004c5e3891100c206642538081090e004c5e3809d2a0e05441b583a90dda168426180a3104e20a440d88b301064c3a04ec3a90dda168442b885510b232ec41b88b5261e130c041c303071901860098b85185a0202019c405080e1dc2009c01903321bb403085a3002622ac0198487273a3012019c013115620d4411801900c216940cc81cd0b4600cc16e8081048a1bb42d08403022e074425393090d3e172c25e842501ae0c0c1f5809b0f023424a13809d0106202204dc4871469004e00c80610b4a06640e385a30066020412285a12362004c201809b137202a40e88351022e0bf48c488b302a6055425580f28153026c4dc8199003202040308013222e16940e385a300660b7412286ed0b42164438d80f101521f0c25584ad0a22074420182dd06a2045c19e88b3045e03ce4148773084a10ac3c880d7013902a64dc840323621b040e881170a3a22cc0a981551052109421583e901ae02a4a1340f1813626e40cc8019010201840098403236216940e385a300660b7412286ed0b42164438d84a903a21f0c08b84d30a3a22cc3c5815302aa20a43b9842508561e4406b94268137066400c808100c2004c20191b10b4a071c2d1803305ba091437685a10b22)) (q (ReplayFast.packedGroup 6 0x13b62a2854709b10f6e1b390dd0a590bf611583770cea1d120f3d18d0ef61cb208dc1870316079c08d419987b60bf40cc90c088731ba43728b288777487c91086e916510ab60bc8e6b250216ea073c0e703722e02073c0850e9a2e141dd80e704360d749168b7b2ac22df2073c0e716fa0eec373874d170a15941e981f10dfa04bca708b7a834f0194156412f8a8a1eca073c3bb0aae0c64281821b010a2e14916956116f502762cf81a70259009e1b38ce925ca070401382e30dea107c5d496490a62149415783830dce0ac41968a9524ce0374068862904d231b49ab8bed022a1664224809d0baa1c42013cce91752107c15786e706ce4b940e083e1020e06e463b8641073e0bd44f289e90e5247e445988b118da485c41b94bf0b6602fc2618a9509460d4c114827b2bd236fc0738d9a803f009c00f812f02690f462a083d2877b0f442764231829a02da05ac439290a02d411883bc890f3a0c75485711d5505662438158821f121c08744df890e137a1b7c48706dd04ee243813a84f3121c13c411f890e047a0e9c48703a5168e2438bb88b3b121c5554597890e31522cac487191d08ee243823a8b1f121c3cb458b890e4b322c4c4872ad5161e24396028b0b121ca85457d890e42422b7c487245d15b624392368ad7121c9184559890e25322a5c48713c514fe24389de8a7b121c5114539890e325a291c4871461147e24389b28a3b121c57f4519890e2bda289c4871399144624389c889ff121c64444fb890e319a277c48713f5139e24389f689c3121c5ce44dd890e2e9a26cc4871881134e2438c7089a3121c5b844cd890e2ba2265c48716c113262438c84898b121c64644ad890e2ec2255c4871895127e2438bf4893b121c5844499890e2c72247c48718ad12362438c5e8913121c5e34473890e3272235c48718b511762438c9288a7121c58c443d890e327a218c487156510ae24389008847121c47e4421890e2f0a20fc48718f1103e2438c74880f121c64c4405890e289a200c48716e90fe62438b4e87d3121c5ab43dd890e2db21e6c48715b90f1e2438bea8783121c59c43bb890e2e0a1d3c48717fd0e8e24389928743121c5384391890e29121c6c48715250dee2438a8886eb121c54e4373890e298a1b0c487155d0d66243866686af121c6354343890e2fe2199c48716cd0cc62438c50865f121c619431f890e30ba18ac487181d0c4e2438a7c861f121c5c84305890e26ba181c569094229ba17ec3e907d634b2175c2ed2a7d0b862c580b70b190b7e0638d7284ef148c13b856d0af90b5e0068b6885ab13d42a1855885a3259c5c242cb8902179c34842c58cfe07bc1e5872700f50b06023804309b90afe249889080eb01e403a86010e220e14286416f82de47120e5c6fd0395091e38e85930dfa131420e889d048d08462b088c30dfe151415c416f839e192c3768229069e0b7440288031976485c3f78a17246a57a40b7830907ca084467142ab8b2619c432840c18bc243dc9d6853c812705740608092854708a416e954306790a36158832c850f0b8ca8a427d84ce24b20f3c6f5061d05ce0b981e684ef108c7c64271ac9230fa136c285001a2a5211ed21719761644114834f142e4bdc91a851f0d1a1084af5416d818618aa096c12d0d0e05b415584e7047a173a131c04920e909562818318842f085c18b403b8dfa00ea123c8030a260cf211ac8b1117e4a4a117c835106e438c4589292845b0bb4ad9420f98ee003464a4083a91e020a0f6c3590779079e0ba801c83cb0b3c517401380262fea0e6c12b0055072e2f08d0c838f02ac46141c58dfe12a494888ab0e5e18243069278837b177c35941b98ed601941c541b78da61c320dac95f261d0456057811481a30d94068401b8dde006a0d7c2ed13d506661ee86a882cb18c43aa4163ac620b020abc705043d019616a82cb05ae055c03285f5024e0c2a0accc97001a31e20abc76b06ae1c4ca4782d5029602dc0dc82d711ea58240ca95fe822f4f9c231831e822b19942cc8d8b2535044e2ea80b70e25043e5608b1d06aa291a086c63511e5042e05782770bfa55d41fa82ce81a30344972410980961c3a079d0db21ca4d949f5945081e315b41ee843c81af348c9b540a987fa124403d409f886a0c649c540878086165c2ca8159010e560204ec3fb26e5025e01b809680330064615408385de05e2031c0630c41017e2f7891880b322cc4608113237500a62ce8318801b1684009800d0016155424e400ba3561684009800d2c26123c33d84090cae0164041805f0aca0f34239858700b6464c01494ff01860794abf80af054606f4005870506f5020e0d792cc80bf004c00685a10032584c02c848f0cf6195c4be805f16ea2d44323921f116622c44559217106e46c495d886f073e186cabf8099015e295412b82b11afd017e009800d0b420064b09805912fa017c5e38b9f0c8e487c45988b11156485c41b91b1257621bc1cf861b2afe0264057851f14c9017e009800d0b420064b09897d00be06bc55982290ed60cc202fc2dd091e017c057836b05a20b1202fc647243e22c4247867b0cae1c6c3b584310d5e177c3598a8b09262ab202ccb63191a2ecc235876b1b922a7c11483308053123c20486570b0e491cb1e84ea8037042c27d84c0801b121c00d800d185a2f140418bc68037) (ReplayFast.packedGroup 6 0xd940d78571092a40a2036ca65165e2eeca6685b48017019400540118abe08e420784e9080d002e1c0800b009604148b3400b870201c4005801106d60d9c04585410562157c03685df02121834322837b0a4e0e32036c071069a0e04005801106d60d6c1b3808b0abe19b42a08713036e04a42798743118222fc90b884100da106c09c8173071a191407c41398a220fe428984e106f60a5ca5d833081f30e040db82b1069a13741c6822929ce094c191832526be0fa41018aa127d101b63368743117e210427982b10b2a154c0368375095a13ec255849f045246fc07c88af08fe510c6b3406d8cda1d0c460885d056257dc10d83c7042201b2094c6c30dfe15bc27080bb0b11042633688fb1122223440d90e30e861bfc2b783f906f616bc97b833081171504158834d01160424b2c86b7237622f48c6855f0a821b9c39682ae821319043368541056222cc455885d21c623ec34b91cb0a9e177c23c8713036e258c88e82d90212086c23e8239188d042688e89630812031ca59877f11e9022e320834d0096042438986e30bbe59648b988fa8023002c038854101160e0497a84210a7a101438c834d06d60d9c1b084d105ba02ec22982c90022101c8e588bf052e1174379810908d6044e249832e81170e0400592f5011601c42a0834d06d60d9c6768113165a294c32789e7157e0b240088b6b0dfa19c4969928682274bd4158811314c243f445988ab1976485c87191cb272a16bc5db81cf1fc63dfc128865b1a79044e37482b102260b2400893952646472a089c5a506ee2c1c52190fd01fe22ac58790e30b5e146a008d3811a861cdc8e685f88017022c0388381069a002c645835b0aca0dac6268a9f06ce2d8c5d982dd098a1c5c15880ff17fa320445885af190e124c135400b870204a42d7814f06ce05941b5808b00e215041c082b1069a4574005809b0a4614e421884010452073c00885e3246a3dfc2ef85e90bce1f6c0a187130efa4b0c27985728017022c09c807105620d340898863005e22cc45592172362002a017d22117fa2da2005c54104f208a412b800b04a600bc5078b69038615942af86e90172314c6368153247621bc019959f0f1a5192005c0ff0abe002c5ac42798abe09b207fc6e501fd05961b3808b029e04e41c081290b5e0ac41a6836b06b645745328489165e25e45dd94c7039e044c1dd84391fee3f8c7bf836d111e22cc1be81430c2a485c40586970596116c7a28250829f022c1c081290b5e0ac41b3843d192a1b941b5835b156228a41968bc48253022c03881290e660d9c5b9836b06b62ac45e282dd029e157c63b414f887a1ba487e85650b723172094c08b025204e6320864506d610c2094c08b00e20d340948139022620fc0a785650abe0dac13c86130cd631cc6488c5902ca488213cc2b1011601c42a08381069a1a4c13c8aad18e6324462c85c124421f7445591b110de186c91a836716dd09e62ef871309e606dc2f08c5318da1c040b9d3a3237d053e038855f07021bcc084836b0272022c1a6814f0c2619ac5568c7318b24ca40b2d14d10dd053e1c086f302520ac418e4139856204a40458071070211cc33585650d2e1a4cafb836b08f2177c13c82330e2604842048963223a436c26b82d88253022c448888f112e206c420918d0faa1df40898473025211cc29c836b086225541b384008253022c038854107020ac41a686f3021212341b58701086207448d484a509ea157c20f93ff0a2e15d430d876304ad044e3bd808b069a2ff49768367168d03fe0e7832c81170e0495f407f89922d744788c7a80e30e043a7806501160e041b580ff00e2080c1af832300fe138a07fc36b0272067a045c08b029601940cf836b018e01ba045c1b906d601bc883808b01fe05cc0a7408b8116044c094819a8227012c045819d01c20e049c381648117022c07fc18f00e1022e1c080fe80e306741c0836b099e01c4032897700de143403789770e1e1c4c6c3835f044210bc4754071833a0b24163817702f60e04093863b00fe044c191962f0e1e1c4c038808b0885133e0c781911ad50ffe1bd8a5906a2292a1f3c4e106f60d3c1fc431986a62312079c7190dfe49cc2b040f1836617bc2ff85b1232e167c1c1407f820a0ffc0db40718da20c6403895d514f101c618c807f04d61bd47e390c921ae434406d80f107ce01c485d84c7099e03cc7a791452159170642d88b70e5914ee53c8534872b02144b68b3682cf059c4b6436593fe246c1bb896484e3132c55d8b2716c6279c527424f849e1e3a105c48b2a95008e011923e816f191c37285a10a5a07041f0810706ce14c417181b904164e5cb0f88b11156177c41b90e32aa24c8427984c109461b04253827b0e4609c48dd85410646016c10b9135016e0d92105c5a10b7e082c03683670a4a14b40ea853a841706e437285a119d214b40e083670a620b8c9ab961f0b82177c5c7955104160ddc1918ae7256e44d2105c5690e820e548a582af04164e522e0c66d06ce149429682e3064606cc89a85c100da14ee2cc8665015e191c372852d03821ca48fc961f116a0e7c2ef877d263e1124aa882af08f214ea2e0c8cb1166217404095f68b7f54cc296436586ca0e0a2dec549038908be373822f098116e638081a88a07140c31045b38d2a49322d2c3c3117a0d449a191d321f5)))) (q (q (q (ReplayFast.packedGroup 6 0x414b2491ab00ae00a400880550ad21b9c089835116aa129c2a288a3007622f49ca869d002d044e0828029002201542b486e7174a129c01d849b2729041602b8029002201542b486e7020a59cc61f84a7114600ec45e939502262d341a891ab1735044e674828717361a7457a410580ae00440828b4d06a205a45cd410580ae0154014801105ca0b8c5cd8353150e02dc9e78c4e80af015c0898055002200a497688ab21c615a40a79673187e0d6c082414f80aa004497688ab2362057c17e896b026201540a7802882bf04c48d5801100524bb445591b1174a053e2a2838925b1044e02b811322ce0e0c36f8b2b22ce1b7c4ce821903d604c401480550e6626548ef82c90c61044e02a801100524bb445590e30ad259cc61f91ab020b472c3308b9b272a0ddc082405780aa004497688ab29c205a40b08b9b05fa56f457a405580aa46ac5e2405580aa2dcc00880290ad21b9c38b82dd022622c441b805706d6053c62e849325764e541cf854d041e32540b094d724c2300a0a7d4e100aa015c10781dd256e052624d899480af01545b982dd00221b9c558831902a2015c4728c5c80af004401486e700aa2dcc16e8ab10632054408988b10ad21c5c249939500ae04ee2af84130222067406181af0831015e00886e7022622c441b802925764c8426382290c9e22d43be88b3242e01545b98351035631dc95491012b3e015c2fb4113802201545b9835125d901560898055002200a437383e1297e041c64a932124fe54da02ac0550227592462e405580aa33a45e2405580222ac4373873b116200443738029106e17ac99040178022005c9c88054820b08e457a402982261db41a4838b00521b4c082850b00d64b8a014c76d07160bc43bf8323064a08648a282e100520644072818682731c946748345185a49ac0af92f506b61b4c1a3858307060d0403780fa82271d34645811316be04e4583852d002246ac5d789e7153619d411583770e2e07040ef8c7d0b22191c953935723f222cc4558bf3073e217c8d890e3222e4c7c34e91a718ca1b048e3413982262d7c1b391ab175e0044373852d0382004495b8383051a2a6a089d1ab175e0044373835105ba4b2445888ab05fa2c1c0898a9b118a054409c8c83292e4e040de8c7c8273004438b859309261bf43e38c4921fe3192089c01123562ebc1a892c911560bf495b8b0681ef1bcc2f7936f29ea187c2eb408b8dfe0e6a00bcd7106a20d4c529401180221d3421e91ab002e58c40e9401780221d3421e91ab0842022c27f80f7002e103c20a88590226012c2838505065e0e0c25392d90cc20ac42cf851702a22304229861309ca1f94059933282270044084c5650d05022e0088551011503de00b81090b0e03da084c5410117140c0084017a9c2004600b84ff08d61d3421e86ff021207ac0088453011646ac21081d30be6562c45e82b11002044c0a8816b096a1342089c46b002e13fc3a6843d0dfe022c0088453021207ac8d58421113202cc8bb4017802e13443a6843d08d6151c37f810903d6004422991ab08421a04ac5836105622c5200bc01108a61d3421e867508d61bfc00b410981ee11ac0848547011613fa084d38309a20424008845308d6044c8d5842082271bfc38c85f305ba044c45f410988d61bfc0088453080e4e0c26891ab084217cc12688bf09be0c8c36980f90212117434284a5065d04262f885db28a639aa07cc329024e18a2008c46b00220a1c2038701224a10f409d8017a26e047423582f1065e13fc00b84a509ea151c8d14011a356108426882dd0e9a10f407c8239080e031c23584e90022442420740f989a21bbc19740f78e9a10f2045c5492ac2103a038c4dd0a3a0dbc12f83e880af46644668c1080ab4b7c2da4051a28a24ea021c689125900d610e827c800f0e1c005838a800b031c02280051f06011400280f7203a407c023902100ae3d7c0388043000e022c05e80c30e9a049c0988367006a014407c837700a900d6a2883cf006a207207bc045000a407c02b8f5f06720422002c007018e02f406180f70e9a001207bc095024e04ac02640058a5a030c05e80c700e2015c0218053008e001407b90951ec6371c82f8ff51f5611a4230813920fe093c17d8e530ab20e0c14488db06a624ba09cc181213503de003814901ee04c4026805101f201541bb895d0952258202ac9170952244a028c56d008a011c04d89e912a6274c4bc8929143e1ba416e84a90ce61c0443c4005800e04c406180bd000e015c02381270256013409c845921b600141f888f514820e2c3b68962800b00140288055137e3b345d18f5680ab015400280511f363bf40fb907320c612ec0d2405580aa0a048058ffb1ef640142b8941e80ab014402a8bcd1db904e67b290671e260a047ff404d83ea07ec027807b0b360ff40264129808a011c0f88f9112f104260458f8280e30d6c038408b80a2014c21b913a80e3015c8854043808643fc02bc18f000d010e20980070086011402380710642157411f818f018e030c9aa95970b02128c0d781b305a6451404580f913a6287c494867300ad03e60218045008e03e448f89130ce2015a07cc043008a011c1bb867503e2015c4ae408b800a0154787905f12b64ab2038c23f008a011c8108459204e11a43a9901f0826001c0c780c7018655840888f830b02) (ReplayFast.packedGroup 6 0x1b9c4b688b1106e592410d9321020e4bc2010d1ab01ce004c02f808716760d4437482dd291a22cc90b87e510ba00841b58a730632054401681670026021c02f91ab1676039c1a88bf7291a22cc90b87e510ba00841b58a73005a0b74374831902a256f45f681a90e0208e4600402d81ce021c1b58a730452002c56f866f056600b413982a5087e2fec0e085df26be1bcc1c2936f08ea0a4c388861f0c4a07ac22094fb065234a40ca823a804346ac07380871676017c3208081028e008432680ee804305440c292b7002646ac073835100be1ba40438bf713362b7c337838300420ac401a9351007e1c7c2408483195e2f3418341478102004c8d580e7010e2cec1a8805f070e2fdc4cb899b020e0f8c183820d256e0e0c56f82b10cde00fc2408483228625a40a38d4b02ae3e8a040d1ab01ce021c59d835100be5234459885d242e0b74374864114e608a418c815102da0a0c0c781c1039202040c28107060e0e0c15894e709e2031c5268cf11799020604c808104ad063e114948d1166485c1a8864107c654b412c417387061c4415881572a56539a0b6c387010e2cec56f802d04e60a9421f8bfb0382177c04c86f30e224dbc0c2862302ad059eafc821a80bf063c00380138372021c2ab91ab01ce55845f68255043612a404382f116760b743748717291a22c4a888c0105e2021c02f80128023063c008413982e6069a043d1ab02720bc409c816701ce021c0dc831d010a190452486e703b2487c55b8a391156445c1519561043648b456c4167842e04e6043808501ce04e41bb81b902ce086c916835d17ce56fc56d41678262007cb19856502c705b40cf4139827202140438167037104e62a081390436058c2a2808504060f4ca708be88407021c37383270371058e09c821b01ce021c1e88bf1233a22f41e19649166904e607380870dfe04e42a085490a8e2f9c0b095d5010a044425184b70dce058c3058adb05ba279c8d38b3514d6230465d82028273021c37f8747117a1dec4608cbb01ce169409c820304a206e2101c085010e0b8c0dc8371279e0d7429892e517de07048c585df133e0c6caa84139810e021407386ff0e8e22f44f8813914d50046008817304060dac1078234810f06e40438287063b0dac35f428784aa086cab083c70a9246ac07386ff0742085c1e6868105e20f0210bc55500c503ce0bd858c810f127c10b83c101e60f1c042832b063a086c37f856109ea0a1c45f83a71082454c8d483bf010d0c76079831c8657151ca70821a81e746ac10b83c1093e0214108821b094e1bbc2a280e705ba107424d83a6810f127c2b088bf078e129437f85470dde0e8c0b490d901ce0f3416e808b040e03cc1a180870bde546444c431da9c20f1a143c6ef093e151c10884a5078e107416e816901cd085e37a836705e2149414385df05c614c4388831d064608b410b86872c92447447a81f5018e18ca18ec6f5050e177c38883670a620bc422a831b87964be42864287810a0bc418d94bf0686161424f8ce90a5e039c0e082870b520f34436837721c62f048ce85610a820e9c1e9821a86370bc424f83a10b2a33a40738287079a0acc1bb8d0d11421bfc37e81eb0436466c1d3428785c60a1c1d3832303d622548b088bf22ce158410d430384262a1217dc5ed07050b961ba849d0996573c3ec42d984d611f404242d3a9720e0a168cec5070505060e78378825f10e409740d78282035a165c70502f10ae6373832c804b0ab4012946c85170f742f08332851313145b18a9f11e23202118c21d04610a0621882b3093109f62f792f884f30e7c40c42538dce25b493f932082730d740dc40658d1204e201ac68900690046032801084a31a241ca424f8d120b42126c689060506e60dc8010813f1a2404f423f8516004211dc6890635069e0d38010846b4f64008422f8d12361a107c6a70021080ea6e801081c71a2407141f58d122a92018c6890061074e34483aa83971a2411d406f8d1201ba0e2c68912ed06f6344820283571a24b3a41a58d124e2a0c7c76b002105ce33d801082d71a2416c41658d1212820afc68906b1053e588800d1601048e53c88e2822748d4578410b96021474157835d15d901d6379807481eb18fc0e540839b5e020a043c0f5010d04161b5810a813f0fd404f40618c8619da02bc6eb06c5015625883bc807701941e240298d6e018200bc5430571004600884170075004601d825500ae00ec3b682f100aa00a400b80110aaa585461a8c0d168a048c374832a80af005c5c740558aae00ee02a85630075015601d801704d630d402a91ab171d015600b801100aa0d44b248b4480ab00a42a280170022079c45e96310d3a2b9a01dc74d002e30d400b8029002200ecb288c0c807700ec014850f0356004400b86e900ae01546748c0d072e2e3c09181c506a6180c53d40578d6e00a400886e922de472c3a193950cea015c11c8abe80af1adc3a18675002e0a1c5734055802e2d12014c02929c2005c1574029802e00a4157403b802e09aa014c01700760b94ab0826b171e30343a68c350dfe151c0b0836707060ac49c181eb2b1600a201dc16102d2005c008874d168a2e3c6068c3506a21bfc12f8029ab7a2b9a00bc74d002200a43738055002e129427a85470b6e1bfc1179295046a440442080db088a136a00bc10529c2)) (q (ReplayFast.packedGroup 6 0x1d3405c8c69190246ac5d981b901b21ba41a8948d116622c490b883704d6129c0738b0b01de321c07b8261038213cc13984bd07da2a7a077c74d01b246ac5d981b90c82039c585864d02a209aca4688b105ba1c5c24988e51899039e3a691ab176603641358c810372523445882dd0e2e525c64384932c62313205cc74d04d646ac5d980ef16c60b7406c86e90372039c05c8d1f16162a7c64086410e2e1934a46832d02a222c40e090ff01ee3134aac8c8681df1d340dc80e70172347c54f91ab17660364296826b03820ae205cc74d01ce2a7c8d58bb301b202e45b183670a5a09ac0e083830dce0a3205cc74d03723204a4b8c8701b246ac5d980e7153e08a4320871705ba523405c88b102a209ac249889a81cf1d3464084630c52599caea40d98fb203640dc826b0a5a0d9c29882e30dea592419180f1004a1c4206cc74d01b2132c8d584ad05ba131409c866d0de6525c003822d09921bf40738743118222f490b875110ba200495b8375023e1914114833d02a203bc2ef80fb0c4605cc005897481f71bcc388936f05a610b467240ef8e9a131437e866d0b9a0a7434940e781b2036e3a68541045a13149d59631090a163c25540d9893a1d3426280d90dfe1bf4255827d099103663a691ab095a13141bb84cb027219b48b6825f11820d3408f87e508c60e0c2b380f881af436cb1e40cf88fa035a065c4290345029e1f383ff06aa0d4c591402580460c7401186bf00461554285876d0a120e2c053822119860092053c0230aaa142c3b6838b006a06dc1914035843206f4012c3d905c1008e4b1911d004a02540118035016a001c384816b07060d9c05380c10193557418540c18812052c28683f707f6125c30f83a5032a59ea053d11d12c61c2447a8a050efe3394194830b05de4dc4a23804f248e06840ae80a70186115c04b40b58812258c88e80390a8202c4afe80b5077e0fc4003870912c61d34279913719ca096c194937103d605647c8866d0ade1d0c269848f038e132205ac74d0812258c88e8039016257f40a8854101261a1c01280070e12135c94183fb0a1a44dc3bf9667065236bc09a80cf05b6102c0f580b502fa10d40ac82250a6a19b42b78743069a230445e875110020cf42cb40b1a23a258c502857f09ad00e6b058a052b0d00d64b1911d004a008c33280af162a102400387090e0a06fc01a803908921a84067845704e900e64b1911d004a008c057836b08120fdc2ee92470a1a063449d814b086a032401c846d032611c201ac0af26e204840eb85dd07620302012d26b06b60e0c616816a804744740fa809514f2001c384870512c6008c1fb8aa32ada51ac2ee80db0a1a135c0a58025162a434c01a8cc8804b227c18680f70615008e004911d03ea025453c8013000e1c243828963004a008c36f80b1019611d414f82ad06220c3444f40b1875241848558faf214608542f3814308fa139c2779488804b188c6e991110752032a011c0d90012025453c8013000e1c24382911d12c61d342b584f30596128c01180e70162054407780cb08ea0a7c012816b096903be219898d0dfe1362058c0ef01620dac58a826703120c5c0ab40ef8316061c1b3815681cf128c06c8009223a07d404a8013000e1c24382874d0ad613cc07384d7250618942b791110866032a073d11d12c6281498581032bf90366004911d03ea025453c8013000e1c24382896309e61b2416d80d90382003c06580db053e44443118625059600941b3852507064c2c26b816a81b70fdc2868dc103d9036616d80d926de11d431183f703d9036652886c9223a07d400984f32ada032c1d4800f0ca6418485180db05ee11f48e0409589e655840dc80070e12157c39f95d502c205a408880130012128c36f819b2b7a0ed438c814b06360c8c22a80950ade11d406585a70866168c16e828a81970cc44e387d8818306fc132802b02b6061204dc4dd0ffe1382043c56f2741021658980128103242c4da405fa35616d202bc6410e5e22d43be88b1106e22cc3f2854325764aa488083e513de1a3c9618209052500b61ae82ae80131d34016800900ae123402f801308fa0584aea855f0da20744b33819d017a030c242910d035e01ec23980c10a7217fc388405f80be004a02bc109001300b43a6808129c215a428285070012004c23e964903a213cc009841f00ae14e43798a79080214ec0e98def01f6032a040c74d005a02042b487050e121234009847d0a46026c0e88963223a0b540fa841f0e4602141b3836b0702100410f8ce518fe329464d830301b23284140938108e617948e140858ad2258c042850d0a6205340a58401171a0baca36929d2ba90216391856912c60fdc0428401043e2e34a36811705da0c8a042c3f107ee0744279801307c214b408381c1036a14e4934802108a902060168569000d017e20f82d503a100b63a684c500be19bc016849880bf004c3a684c500be0204a8f81d1091212641159561083e190c0a884bf0b261aac23940818e9a123402f84890026126411584c52ac2107c201871d0c860bc420082dd0eda07440ac85af08e6164c249861c80bf1d34262802da9ca1d340e89561083e004c0a895070e9a0bc442d887d0912100418e84310b164aba009c08700261d34119402182c2157c11c839880271d34009808717ee017c0108367010a) (ReplayFast.packedGroup 6 0x2e5c459885d25f2177c0b88479096501563a6801123562ecc33680b9095a1b940f885e1123a00448d581f100aa2c5452e40558172178400891ab095a01541588073096a2c9a039d0fd240a255202ac74d002246ac5d9866d017212b43729350801f003cae280118e9a09ac19b8055002201cc062922d01162d2c07381310aca007c13881bf2c6618aa045c0b90b42022a062c74d0172168416b808b86ce0b8c296853127060e0c2df81b303ca0b0c1e582d080e71d3400880b9001e16846348b5306ce14b40e09357002601cc57d89e7151a01fe06e81db270607fc1b38531079618a2008c74d017206e431f800f05ea0044331800d18d100463a681b9291a22cc65d88b105ba003c05c807f002231a457d808b235a30e2008c74d05ba0d440dc8007291a22c44598cbb00fe02e447f82f5001a48b437c801109362bba008d2b7002101fe3a682f5017206e42c8807f001a48b43e386fd188e58c4582407f801e02e457d8c63256e255454640738a5a4b1ca9940558e9a003c27d84c50172168402a84cb06ce59249c18383095616fc0f582b10dfe1524161958b093901563a6826b001e13ec25384c509ce13bc0dc80b90dd60b7402a849d01b64adc20e837509920a5c8d695d3095501563a682f504d606e4262866d001e13ec05c85a106ee08ac039836b162a0ac450d80f5021a1324083914508f60c946d7948f0652004c177821f03d621ac11b915f00aa1f8c04584aa80e71d3411584c506ee0b7417a8337023e040419d4011ac622a0a007c1b9162602e42d080110b7e01cc27995d504d602e400983a90dd600442518117001e0dd40e784ca80e7004406c8337017216842df811f00e6002c135807f02c20c8c19486df2a8e03b40ca852b0bbe0a9c00983a901dd01fe05c807f0752021203fc74d0172168400885bf01b20cdc08f807f098a2a7c0a08b6280ff02e40f580e50b4200442df80d9066e047c03f81fd01de177c06240ef8172168407740e58bc224c441e889480ff02e42d0807f153101ce3a694e1003a09ac05c853300260ea400887230b420a24336816107060ac4a9885df0e22523c1af834b043203940e582a10085004639180b906d60044039863f04d61bac09c827b25ca0f8425181c1020e16b443a883b098501ce11f8011802202e413586eb1626004c05c863f04d604e403981172ba901ce3a680b90272538406c84c50956132c03986ff256e097c24e4139873e0ea498f801280e71d34a7080d90e3a02e42c884c50956132c37f84a505ba01cc3654117894658dc93b85df1162263caa74101817213bc0b7837481df235c17240d9a35612b405c816121fe2c4c1358b97002658dc8ff85df01a313cc062d54f2ba902e606c91ab0372190405c80d105ea1ba4077811f243e22ac87181170e46051c379813914ba03141169497020209240f891cb0a8205849d58580818b1bcc0dc86410dd2487c459885d242e46ac2da82a504e6177c0e087110b760314aea4139828e045c06c81b90c82034437480b905ea46ac077811f243e22ac88b90e311621c5c16e8663027228fc957815121fe09ac57784930a9e2c142a085ef04c2066c0a5831a8273051c37981170e4603640dc864101a21ba405c82f5235603bc08f921f1156438c11694970202092409c8a990b261bf48e5826f0a82128ca644139822e034406c81b90c821ba417a91ab01de047c90f88ab222e04e49574147822e03640dc864101a21ba405c82f5235603bc08f921f1156445c5d582850cc64abc581813982a256f208bc0d90372190406886e901720bd48d580ef023e487c455911721c622cc42e866d022e2eac1428c6105ba198c11492af2ba62c0c28a8c450552091c63d4117a356045c5d091ab017203640dc864101a21ba417a80ef023e487c45590e32ba62e5c8b3899d05b64f9c0a380f703e1045e06c81b90c82034437480b905ea46ac077811f243e22ac88b90e30cc6045cae98139147e2bbc47b92ae8273525cb188138828f03640dc864101a21ba405c82f5235603bc08f921f1162164c37e87c704d504e605c80d90372190406886e905ea46ac077811f243e22ac87195d305ba445c459866d1506311c11492af0a2a091a08bc0b901b206e432080d10cc61ba417a91ab01de047c90f88ab222e438c57d8a8d292e4abc63181512b1e472a077c0ef02074adc32f846303ba0dac1c186290efe049c36c82ef05da0c2cb3f825d0ba103be06880d9037202e432091ab1756198c95b8b0281a303bc0dc81030dea0d9c1f0852d05c6592489b93830a620e0c17d80d1226a06f407887110bba08c488e8a05144903469c1836705c60bec29694bf01a20b0c134825d18c21e7c179410381de02e48d58b5b164e2d4c0b090ff16961bfc0818463162a03e431492b7056207ac3bf8abb2b16150407641038e9a03bc5a98161235656f413840ef84d6036405c91ab245a03bc5939649172d03be3a680d9037202e432093971166485c91686e7235603bc081811704e22d6c5a581dd0291045eb248455188a0eb454141038e9a03640dc864123560914114835307b609c2077c0d9256e039c1b3852d2c920e0c0e0828d1505039eb188b4a81731d3406c81b90c8246ac6408bb30de602e463480e716c60d9ca5f83e10a5a14c41358a9f020e129c1a9888b09e65544078938281cf))) (q (q (ReplayFast.packedGroup 6 0x560578b15059a0dac1c7830b03220142002c67f0bae115c3ce40038062003c2a291ab0a1e19b4002856500060e0c158801500be00d401d885d2bee004c02084e101361bfc4618017061d01060fe80310706003c2a291ab081a054402081ef043a0e3c0f8937100871bf40974041838a010c4d48185032e14344fa403b8a8a143c33688c1007500d62b2866d0bbe00d4446885d21c600ee02c809a806b1a4c152864106e50056018800307060ac40028565001e15148d5866d002a0ddc115869d082a024446088bd108a1f94400829505224d7c0f5832327060d7c19482db023a02ec19f80a702aa1bfc25484db09e613e43888cf70442010c71940158062000c1c182b1000a15940078545007a190405280590026485c42e88fb0bbe005451e835d1475005632082b1235619b41a9801504520f6c49c8ced036e4dc40894003800600c4005834d000a15940078545235600d402f803b0c8216f40f385c114b2218c44787dd0566089cacf88fb1f163554818403b8a8a143c336837309c2026c32282b30dfe230c7c585530ae202aa01ac0310016000c01a800f000a15941bb803b007b146410884cc807700c40058003006a0ddc8d5800f000a15941b3834d0a8a19b42de81e7036e244c51e88bd114e472c579802903de339407b8af0806b3ea481e804920b9000e0018181030605ec018800b000a15942878a79006a549c01e803b00f61244075403b82f600140018565006a0604a93803d032e04ac0c1803100161a6c308850f14f2106c1a6800f0a8a46ac336820103de443403a85291996018c02383bf08ae0f541c9804100b61a442ef86a30075016e34d84812586450c0338f848083011402040478d36106c336804700b6177c34995f50902019e9618785228638c40508e7e80c71514447888d03ce021a02dc69b008e553c02d84350b5600ac03e8063128633dc7d640638ef2470c8a187991c62517c73f405b833200ea023c619179a019a01ec0bd032a022201ac031000e1c2401e8963024e599c3bf830b0106065c06480c30375000e1b380050aca00c400785450a1e01dc03c83cb061633940ca806f006a000c22380c0800710241d981830062002c34d83cb0a520f5c0c0817b06ce003c8d586110006113c04b8471077e0f241f9861702660c8c01d81eb008301040948f91090e0ddc48f400387661a6c1eb91ab075e51c492381330076011c02080030252092c70d84871d320ddc3f3403ba386450c53640358a1e29e2002c031001e1514287803b033a066c00280c3026204ac093806b06ce002c01a81830302018c294805b00df122c53c405b81aa00c400380df0c2e29e4007805b076612e414782cb015a01ba06fc411079229e423683af089d018e018800b030603540c080bd01860014003800f235601ec100910d0a5200ac121859b00c601bc38484d5179a33f2037c61104ee07dc024914309023ee2031c45902ca10d421d839d0dae06b201ac03100160d9c0cd81270256067405e80c3000e003c01a80df00de1c2403140df87f6037a01accf90069037e0188063001d01be00791ab00f64434121803d14de0934aa786cd08be05fc08d406b8076066c0938131033a00c41c181c5037a330c191850d2a8d00ee018800f0a8a46ac336815100760e0c0fe82b1038a01ac0ba840d0cf20f8442e8ced2bee004c162806f01be1bcc9b8951d04421ab4a3788ea81bf332c34985a30b3a0a2c1a7820480df0ac423c8435294a1a5c0908cca80d700c401d8383038a0ac40fe815d02b6003c2a28007235601ac27987090e0a013c1c78ced00de11e415e80e929022904665899d0aa61bfc2b780a70d7501be0188383071e33b4003800f00d61c242a28fc3218a41d45288483179901ae1178a6e807705740ad8031001e15140038367001605ec0bb80d5006a11e401d80638ba6098c7e1403b869a151433684f300961c2435d804f0ade11da01aca6f0e12135467e80df179900c618e86bf0eda15541c58063006201bc01a803b06be067403580f283fb01bc1c141f5ab7e58c426c41ed81de0acc0c541e981fa0acc0b941e583a205b20bcc0af199104561b883ef0a4a0454a5f8665015e166422683b90dea046408282cf062246d431b817883bb1d346a740818e9a02020d5c74d0355076e3a6824e83af1d34140410b8e9a042a0a7c74d029d04a63a68128805f1d34017406d8e9a01b20e9c74d2c81009e3a6802683a31d3416b41cf8e9a09b200cc74d0031043e3a6810e801b1d3400641cb8e9a1ac20e3c74d0e9100763a6801c836f1d3450141b58e9a07a20d9c74d0b1506be3a6961083531d344a941a78e9a29920d0c74d0a71064e3a68b16831f1d345cf418d8e9a31620c5c74d15f106263a68b5082fb1d344e741738e9a2b020b8c74d175105be3a6897882db1d345ac41678e9a2c020acc74d1885055e3a68c72829b1d340e8414b8e9a12620a3c74d091905063a6848882731d34239411f8e9a10c208bc74d083d04363a6840082031d345b740fd8e9a295207ac74d152903be3a68a8a81cf1d3455640e58e9a241a06ec74d18a5036e3a68c6c81b31d3464840d38e9a2d1a062c74d14fd02e63a68b9281171d3461840738e9a2baa02ac0d301fa1ef4684947914f100461a68382801f06e43a6800f002202e48d584ad17660154135922d254e) (ReplayFast.packedGroup 6 0x495b818a803f04540bc400386d6000400f82f1001e0f842968531020e070412980032c3e177c2f095510636022a00fd2b7003e0dac320800123560c740078729116622c445a885d106e1df41c182b1004202e4039866f2bee004c58980af0cca005408180d30cde1904326835102a211442ef8005066900861b5838305620c7400784c7000213d495d839f004215cc34b86990a8619bc33585df0216064caea81bf096e013a010c36b07060c74007847908fa004c0578665020600dc50d827e803f1b9400086e703ba000e00094bf16fd0006001804100020084016803d008200040148021003e000c5a494bf016e30ea01ec041000200a41b58021003e190400186e911ba46ac5ca8663076e2bb2014c02100020104001802d0052008400f800323562e52014c021003e00043208041000600a4157939706ba22cc540921706a608a41ed4029866e008400f80010c820104001866d06de076401e86e905ba2ff430388ab15da26f454090e306320544ac79287239600a461e9497187500f60108003003e0004020802d169100865898013008219b4000864100424e5c459885d2bee0ac41ae88b50efa1b9c2d985df07060d9c0b0803d0a82066c8a2836b033a4d34088801f0ad2084c4148427116220dc23e95d5017a1b44251871109e6258c1da80e3140a12f42bd8ce514422a3c1d48475138632aa01ec001008200843209397116a1df433686e70b66177c23e80d10ae500868d580010082007c320866d02c200f41c182b12bee223c446885d0ef6438c02c88cb0ac2150401082e9033a0c5c17d8c0b018e02f40ef816a807b46ac020847d0002007c320834d06ce24e498188b3116a20a442e877d277600842bb8573028a0fac27e91e3019500860b08541033a031c59e8ae10cc62e1a00fc0010c82000ca7082af272e22cc42e866d0212012c28285070c520e0c158869708f235d40de899c802353a40964001803e058400090ff0021000600f8001256e2c4c0098643007a010433686ff0a8e271c2a9851f060a133415a8501125611da008c001185a138400f92b70a320ddc589801306d60584020866d07060ac4afb888d21c61f7c5e0915f0a8207ac07683228003007c5898001003e05840208013008605a427095d52b2e0c5436880950e22177c9dd888d0042004417e85188023058439180a7002209ec9c181bd0a420672021d4e1003d000600f80470cda010401e801f0ac222fc42088c30efa230442e86910a8e1bfc2a9821300920aec000804302c256f426640018a8e1bfc27a84a5235215e4160813705ce01443dd80011f61012602183912b7e007a021c0410ac2230c3be88bf1082230442e85470dfe00f4336804305660adc15a842b08460124348831300a313d48d4911b0af20f7cb2f4049803e011e5898594808701042b088c110ba007c33695f70109007e0208003003e13642b088c110ba1bfc276854b0a7e00f42b4866d23561374021838d0c8a1a442a985df05620acc1c1851d06ce08b41f4829706ae25d407d40438082000c00f84d90ac2230442e803d0cda040c58a8357056218fc34b401f800619b48d5801f0262459c4ce84dd2c660b6c0f580430a3a011c2a08162808f08ac1bb869d040e23040a887e50532065a021c003098e07d201ec0430006010423c803d0966134c37e847d0026001c8d59649002a01c201ec003008600f401282ae8087010423e8084807b010423e801316260424020800309b21584461877d117e210441b88c10fca1bfc276847d0026102429f8479055e15f427a911b077e135c28e8043071a30b4057866509ba55f42ba822b06ee0e7c01e92bb0d7a0902021c0030a3a010426c85611182217437f8245054a177caa891ab00e10106018800e807b120c240857109b604dca2b89ef056a526a01dc1a30f8232bca3f80be802f056c092819b08ce065a003c0c70d0e15943fe819f0e4e082c04e807a800719b4018800f0a8a000c95b96310472001c1588957044a005c0098595080602943c1846f0556123a00bc03107060d344ba80c7047258c495b800f0a1e00ac00b812708f201a4a9384f30d7602d2003c003045a08e406396310062003c2a2850f0cda001c2b791bb00c22304009885d012600d401d803d0082167c0154041877e003c2a2856f237622f48c681272bfa0ca40a881eb25b23e4418f403d818e08b40498035007610240f99631256e00c426b8479092202d434b807b2a4e332c08c84648077122c1e489fc806b073409a402b818e07cc11c9631256e0e0cac8897506ce4f9c00b8491091602a411140178812035c4fe40078006031c0f9822d0062003c2a2866d0c82029402c840d002621740a880930d2e57f423c812b024e27f401583c900f6167ca9240038062003c2a280070a1e19b4001836b020606fc58a82b1059a052400b8035079618a407c8531024e599c0f581fb1436020c09a859b009e0f3c1ce85df0e12007404f8a79134221ac0598225007600f455e935080771a748a38292806b2c541668149056200c400785450a1e005400980a50ade018200acb15059a0c2c0938629025600c4081836b071e286c057801510d6041424580df046d005e1b591ab0cda00ec42e95f7002602bc332801711f61a5c2ef84792afa491caae838f03e2010c2d140178cda1834320927909c1)) (q (ReplayFast.packedGroup 6 0x460018001002212d40864011800a000400191ab00124b1c17a81e0800b000400181a107060d9c1b5838b0eda001403a8ce4800b000c00091ab0282052c1b3810d06d6047c0eb864505ba19bc38e81a1001219749b7814d01ee01d42ef8139132a1a4c15f81468007000400b801d002200640088005000201cc00d800300ca003a001c0030002007400880d306aa077415982270cde4d44b2c836d0bbe22cc0e088290025000e00880030002031200dc011000600040628011000a0004039801b003a000c00081b3002219bc15981dd0062008416c82f880431bcc9a8844b0659006e00080b90023010400e80030002006c8d5801080271bcc00b948108ea09e4009401b800225b400e8017000a000c01088b1106e15a425386e70a1e006c013814e803700044b688ab222e007400b8003066e06cc01482290042129c4588837116621743f2921701020034373866f054a0be4139843f056611f40e0935f00260a4c9b8804503d607444ce801b255e015c06e4029800225b400e80170006008445888370ad2129c373850f039e009e379871109e612f41cf85bb27ce33944ce896280430074001800100420d6c00885df002e129c4b688b1106e22cc42e800101020074287800500061904013866f054a1a4c34880e501fa073c15a8481003618040a492c324da03ba013c5df002e25b4459885d116200742878005000619040008173029e0b742f78601032619acaad8693029207b2010c3870e1200841c140118022069a010c5df12da22ac8d880170dce0074002800300020ac4a5293510c2619bc874810f0a8213aa00ed64906ce0bc437a80050006007200bc0310002005c013816d0dd246ac00181b301ea00140b382b30cde05c40079351005a0cb417c85df0de6070423e94810025005e00280032ac2538400b86f506ce0076171852d0a624e0c2df838305f603c4066911d02d5005e00295612356000c320800103ba06ccb2c88b310ba005c0f481730cde1a5c58981ca802f0014ab0800f2356005c00882dd000600040d981dd2cb222c4a7081610e2e2c4caea855f00261b7c25b9667033a11f419180bd01860be402680730316124c0c94017a356000c00081b303ba596445894e102c21c5c0d380fd018a03bc16e84930276039a008c003000206cc0ee96591166217490b8005038e16d403682f904e60a94379844b03b500160028255000a005c00580c70aca00440cf4005842e003c9358003000200140d986410e5e22ac8d891172b7e00840a8801d27fe05b40b892af01e90086adf800f24d6000c00080050366190439788b50efa22ac88b88b3242e005c00582832b1e255c11280212b3e00dc014805302de06a40d193a70f76202c1bf4029806e49ac0018001000a06cc320800f0e5e22cc90b88b50efa005c0058957044a56fcac780212b3e56440f595fd1156445c8d888b10fde00ac0be818f0312056400e82dd02a600a4017808f2b5243a401987ba805f001400081890dd249ac0c782dd000606cc3208605061208345e6402ba4d6000c000800503661904007872f1166485c45a877d002e002c4ab82252b3e564419088ab236200ac0b693fd175a094c069402b802e002c4ab8225001e49ac0018001000a06cc320872f1156438c8d8802f0356004c3bf802a805f1904007872f1166485c45a877d2b3e22c43f7890f05ba00bc0e4803909ee14da01cc641090232bc96181430c0900de00b800b12ae18e44ba958f001e49ac0018001000a06cc32088ad08f211f426b8013060258f2017c00f0c821cbc4559117255e22d43be88b10fde22cc90b82590eae0f8c04c813f020e061c02a88ad0aea4aa40674029838606c2010c8b10e2e03f40d380ef01ea1ba416e84a92a2208e4073401d836603bc0c792af0311005e10b802124d6000c0008005036619040078387002e177c3848383003a0ac43978451116622ac309866b10ba46c44a580130a6608e40c6886f02ad005e9358003000200140d9800f0c8200a4009847d0e5e22cc4148383056200fc30986690cd610941cf81e108ea057c00b810101b207c411e80e6802f003c009847d0bae0f2ca2881a50b3e0a6c0fc8db5002e1742014c383000a000c0f09371162649ac00081b3001e00841588029036a073c0f2802d001a037427a8253020e0bfa016c17101fe036a014d26b0006000400281b3001e0b1c16481e126e200bc45a877d116220dc2048b13018e008432084f3007207740da8541016206bc29b85752bfa189c2608483090204f401d8151020e1c7c5df805d02d900860108255001d008601082c9070500861c18021000a000c16386310aca15a4935800103662bf40038a788043000c0028723095e0e0c295816122f2156c16486250c5a023419a4005a4d6000c3208001000a03140e980b904521cbc459921707b5001600284b5058e0ac4178800f06ce49ac001800112da1b9c4588837004200a42cf95bf035e00b40838253098203bc0c784f3065a0704586402d83c60ecc091402986ce14c2010c3670a6212d4001859f0bfe16fa002c4b5058e0b2437a86310e22578c40e85d505bd000e1b583b700520c7400791ab00060dac320800107060ac41668149031e00840c581890c9a1ba41a8815126a200fc2ef847d002602bc3328b13066a040c002801480530dac03f40218cde) (q (ReplayFast.packedGroup 3 0x2e000800d0009001e00280030002001c08b96490019001e00180012b72564c0044005800a000c00091ab00120684379800b000e5204388821d0c6203840748d74800f000c00091ab0012002c0038011034218044ca400b800a000400191ab00122c4c08b80a3001e0684008814d094e04e4335800b028e00942a184f50026177c30088a5077e005c22a80150616043467681b3228a0bfa00bc0010006045c00781470a86102496384d7023e11e432288668027000c00081a1029a00940664011800600048d58009014606842f792f9029a008c1304005800a000c00091ab0012024c0d080110de64f7c06394e90069) (ReplayFast.packedGroup 2 0x372000400180050b4218fc003814700160bc41b38525029a003c25286eb09ea003400483e125ca16fc08381c103aa007c057866506d216649908533073e20dc08b844910ca150ca53400d99d2002e8d580030002002c08b8b130011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31207 : (runProg 6 (evenMask 217) (s31207,get4 s31207 0) p31207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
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
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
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
  intro h15 h46 h64 h78 h79 h91 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7551 u64 64),(R u1 Z5 1)⟩,⟨Z970,Z4674,Z970,Z970⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u124 Z2707 124),Z6680,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3800,(R Z7744 u46 46),(R u1 Z180 1)⟩,⟨Z1128,Z5157,Z1128,Z1128⟩,⟨Z2047,Z5842,Z2047,Z2047⟩,⟨(R u117 Z2845 117),(R Z6936 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4183,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1304,Z5291,Z1304,Z1304⟩,⟨(R Z2268 u60 60),(R Z6154 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3013 57),(R (R Z7127 u64 64) u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4482,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1647 96),Z5528,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2491,(R Z6398 u64 64),Z2491,Z2491⟩,⟨Z3351,(R (R Z7419 u46 46) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7615,(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z4708,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,(R Z5769 u106 106),Z1931,Z1931⟩,⟨(R u117 Z2738 117),Z6734,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,Z3840,Z7803,Z251⟩,⟨Z1162,Z5178,Z1162,Z1162⟩,⟨Z2082,Z5954,Z2082,Z2082⟩,⟨Z2898,(R (R Z6988 u46 46) u92 92),Z2898,Z2898⟩⟩,⟨⟨(R Z515 u15 15),Z4238,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1381 91),(R Z5330 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2322,Z6222,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7191 u80 80) u92 92),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4562 u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1718,Z5559,Z1718,Z1718⟩,⟨Z2560,(R Z6512 u92 92),Z2560,Z2560⟩,⟨Z3412,(R Z7447 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,(R Z7666 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z5067,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z5794,Z1968,Z1968⟩,⟨(R u53 Z2755 53),(R Z6805 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3884,Z7835,(R u79 Z321 79)⟩,⟨(R Z1208 u32 32),Z5207,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2159 u46 46),Z6008,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2921 57),(R Z7032 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4290,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1490,(R Z5375 u106 106),Z1490,Z1490⟩,⟨Z2401,(R Z6302 u80 80),Z2401,Z2401⟩,⟨Z3211,(R Z7262 u95 95),Z3211,Z3211⟩⟩,⟨⟨Z864,Z4598,Z864,Z864⟩,⟨(R Z1787 u39 39),Z5580,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2618,(R Z6568 u64 64),Z2618,Z2618⟩,⟨Z3472,(R (R Z7482 u64 64) u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3758,(R (R Z7708 u46 46) u92 92),(R u68 Z161 68)⟩,⟨Z1105,Z5111,Z1105,Z1105⟩,⟨(R u103 Z2016 103),Z5817,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2787 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4142,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1245 57),(R Z5268 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,(R Z6086 u46 46),Z2219,Z2219⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7081 u64 64) u80 80),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4391,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u78 Z1534 78),Z5401,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u79 Z2443 79),(R Z6340 u80 80),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u124 Z3302 124),(R Z7350 u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z911,Z4642,Z911,Z911⟩,⟨(R u4 Z1831 4),Z5676,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,Z6634,Z2667,Z2667⟩,⟨Z3538,(R Z7520 u92 92),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R Z7557 u46 46),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),Z4686,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5754 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2721 53),(R Z6696 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3806,Z7754,(R u65 Z202 65)⟩,⟨Z1135,Z5163,Z1135,Z1135⟩,⟨(R Z2055 u39 39),Z5848,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2859,(R (R Z6942 u46 46) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z450,Z4190,Z450,Z450⟩,⟨Z1313,Z5296,Z1313,Z1313⟩,⟨(R u124 Z2285 124),(R Z6168 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3095 124),(R Z7133 u46 46),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4490,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),(R Z5543 u106 106),(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨Z2501,(R Z6450 u92 92),Z2501,Z2501⟩,⟨Z3357,(R Z7429 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7624,(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),Z4717,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),(R Z5775 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2742 117),(R Z6760 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z264,Z3868,(R Z7812 u46 46),Z264⟩,⟨(R Z1177 u95 95),Z5183,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u57 Z2095 57),(R Z5970 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2903,(R Z7003 u95 95),Z2903,Z2903⟩⟩,⟨⟨(R u79 Z526 79),Z4251,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z5334,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,⟨Z2345,Z6246,Z2345,Z2345⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7204 u92 92),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4570 u106 106),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1729,Z5565,Z1729,Z1729⟩,⟨Z2582,(R Z6524 u92 92),Z2582,Z2582⟩,⟨Z3422,(R (R (R Z7457 u46 46) u80 80) u95 95),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,Z7679,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,Z5076,Z1087,Z1087⟩,⟨Z1973,Z5798,Z1973,Z1973⟩,⟨(R u53 Z2759 53),(R Z6828 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z334,Z3911,(R (R Z7839 u46 46) u64 64),Z334⟩,⟨(R u96 Z1216 96),Z5227,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2190,Z6018,Z2190,Z2190⟩,⟨(R u57 Z2928 57),(R Z7042 u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4305,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,Z5382,Z1498,Z1498⟩,⟨Z2413,(R Z6310 u80 80),Z2413,Z2413⟩,⟨(R Z3235 u64 64),Z7280,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z875,Z4613,Z875,Z875⟩,⟨(R u103 Z1792 103),(R Z5663 u106 106),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2623,(R Z6594 u95 95),Z2623,Z2623⟩,⟨Z3489,(R Z7486 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3762,(R Z7718 u92 92),(R u68 Z165 68)⟩,⟨Z1115,Z5129,Z1115,Z1115⟩,⟨(R u103 Z2022 103),Z5822,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2806,(R Z6897 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z379 68),Z4158,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),(R Z5275 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2236 u123 123),(R Z6100 u64 64),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2953 57),Z7087,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4400,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1539 96),Z5407,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2454,(R (R Z6346 u64 64) u80 80),Z2454,Z2454⟩,⟨(R u124 Z3307 124),(R Z7384 u46 46),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z916,Z4647,Z916,Z916⟩,⟨(R u4 Z1837 4),Z5682,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2679,Z6654,Z2679,Z2679⟩,⟨Z3548,Z7525,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R (R Z7563 u46 46) u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),Z4692,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5760 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2726 53),(R Z6706 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3828,Z7760,(R u65 Z212 65)⟩,⟨Z1151,Z5168,Z1151,Z1151⟩,⟨(R u103 Z2060 103),Z5856,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2880 u64 64),(R Z6955 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z464,Z4218,Z464,Z464⟩,⟨Z1322,Z5302,Z1322,Z1322⟩,⟨Z2308,Z6186,Z2308,Z2308⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R Z7151 u64 64),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u79 Z744 79),Z4499,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1680,(R Z5549 u106 106),Z1680,Z1680⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6474,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,(R (R Z7433 u64 64) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R (R Z7639 u46 46) u92 92),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),Z4729,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R Z5782 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2747 117),(R (R Z6782 u80 80) u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z277,Z3876,(R Z7817 u64 64),Z277⟩,⟨Z1182,Z5189,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z5982,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2907,(R Z7015 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4266,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R (R Z1417 u27 27) u32 32) u60 60),(R Z5353 u106 106),(R (R (R Z1417 u27 27) u32 32) u60 60),(R (R (R Z1417 u27 27) u32 32) u60 60)⟩,⟨(R u78 Z2378 78),Z6272,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3183 u46 46),Z7235,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z833,(R Z4582 u106 106),Z833,Z833⟩,⟨Z1744,Z5570,Z1744,Z1744⟩,⟨Z2599,Z6538,Z2599,Z2599⟩,⟨Z3428,(R Z7466 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3733,(R (R Z7688 u92 92) u95 95),(R u4 Z144 4)⟩,⟨Z1097,Z5082,Z1097,Z1097⟩,⟨(R u103 Z2004 103),Z5805,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2763 53),(R Z6847 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3967,(R (R Z7845 u46 46) u64 64),(R u4 Z341 4)⟩,⟨(R u96 Z1223 96),Z5233,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,(R Z6028 u64 64),Z2198,Z2198⟩,⟨(R u121 Z2933 121),(R Z7070 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z599,Z4310,Z599,Z599⟩,⟨Z1507,Z5389,Z1507,Z1507⟩,⟨(R u103 Z2432 103),(R Z6322 u80 80),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3261 u95 95),Z7290,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z885,Z4618,Z885,Z885⟩,⟨Z1805,(R Z5667 u106 106),Z1805,Z1805⟩,⟨Z2639,(R Z6614 u46 46),Z2639,Z2639⟩,⟨Z3501,(R Z7503 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3778,(R (R Z7723 u46 46) u92 92),(R u68 Z169 68)⟩,⟨Z1119,Z5136,Z1119,Z1119⟩,⟨(R u103 Z2026 103),Z5830,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2817 53),Z6907,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4167,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5279,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u123 123),Z6122,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7112,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4407,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1543 78),Z5413,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2472,Z6362,Z2472,Z2472⟩,⟨Z3317,(R Z7399 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z945 91),Z4654,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1853 68),Z5688,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2695,Z6662,Z2695,Z2695⟩,⟨Z3568,Z7529,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R Z7586 u92 92),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),Z4702,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z5764 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z6721,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z3833,(R (R Z7787 u46 46) u95 95),Z228⟩,⟨Z1155,Z5173,Z1155,Z1155⟩,⟨(R u103 Z2065 103),Z5864,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2884 u64 64),Z6975,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4226,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1337 u92 92),Z5308,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2318 u46 46),Z6212,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7163 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4510,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u65 Z1700 65),Z5554,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6494 u92 92),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,(R (R (R Z7440 u46 46) u80 80) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3712,(R Z7648 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),Z5061,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z5789,Z1963,Z1963⟩,⟨(R u117 Z2751 117),(R Z6790 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3880,(R Z7827 u46 46),(R (R Z306 u15 15) u39 39)⟩,⟨Z1195,Z5199,Z1195,Z1195⟩,⟨(R Z2131 u106 106),Z5998,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2916 57),(R Z7023 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4282,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,Z5361,Z1450,Z1450⟩,⟨(R u78 Z2389 78),Z6286,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3206,(R Z7245 u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z849 65),(R Z4587 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),Z5575,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2609,(R Z6553 u46 46),Z2609,Z2609⟩,⟨Z3446,(R Z7476 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3739,(R Z7694 u92 92),(R u4 Z153 4)⟩,⟨Z1101,Z5106,Z1101,Z1101⟩,⟨(R u103 Z2010 103),Z5810,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2783 117),(R Z6868 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4126,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1231,Z5250,Z1231,Z1231⟩,⟨Z2211,Z6070,Z2211,Z2211⟩,⟨(R u121 Z2941 121),(R Z7077 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4382 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1528 96),Z5396,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u103 Z2438 103),(R Z6332 u80 80),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u124 Z3295 124),(R Z7305 u80 80),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z899,Z4630,Z899,Z899⟩,⟨(R u4 Z1822 4),Z5672,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2661 u123 123),Z6622,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3531,(R Z7512 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3786,(R (R (R Z7729 u46 46) u64 64) u92 92),(R u68 Z173 68)⟩,⟨Z1124,(R Z5151 u106 106),Z1124,Z1124⟩,⟨Z2030,Z5837,Z2030,Z2030⟩,⟨(R u117 Z2834 117),(R Z6916 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4174,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1294,Z5284,Z1294,Z1294⟩,⟨Z2249,Z6140,Z2249,Z2249⟩,⟨(R u121 Z2979 121),(R Z7123 u92 92),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4419,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5523,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R Z2479 u64 64),Z6378,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3327,(R (R Z7407 u46 46) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z956,Z4666,Z956,Z956⟩,⟨(R u68 Z1860 68),Z5696,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2700 124),(R Z6672 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3583,Z7540,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R Z7553 u46 46),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),Z4678,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z5704,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2709 124),(R Z6690 u46 46),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3801,Z7746,(R u1 Z181 1)⟩,⟨Z1129,Z5158,Z1129,Z1129⟩,⟨Z2050,Z5843,Z2050,Z2050⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6937 u80 80) u95 95),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4185,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,Z5292,Z1305,Z1305⟩,⟨(R u124 Z2274 124),Z6160,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3089 124),(R Z7128 u95 95),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4486,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96),Z5530,(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96)⟩,⟨Z2492,Z6418,Z2492,Z2492⟩,⟨Z3352,(R Z7420 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R Z7617 u64 64),(R u65 Z30 65)⟩,⟨(R Z1018 u92 92),Z4713,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1937,(R Z5770 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2739 117),Z6736,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3854,(R Z7804 u46 46),(R Z254 u14 14)⟩,⟨Z1165,Z5179,Z1165,Z1165⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨Z2900,(R (R Z6991 u64 64) u92 92),Z2900,Z2900⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4239,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z5331,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,⟨Z2325,Z6224,Z2325,Z2325⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7198 u46 46) u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4563 u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1720,Z5561,Z1720,Z1720⟩,⟨Z2573,(R Z6514 u92 92),Z2573,Z2573⟩,⟨Z3413,(R Z7448 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3721,Z7673,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,Z5069,Z1070,Z1070⟩,⟨Z1970,Z5795,Z1970,Z1970⟩,⟨(R u53 Z2756 53),Z6823,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3885,(R Z7836 u64 64),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u96 Z1210 96),Z5223,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2161 u46 46),Z6010,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2922 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4291,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1495 u95 95),(R Z5376 u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2402,(R Z6304 u80 80),Z2402,Z2402⟩,⟨(R Z3232 u64 64),Z7269,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z869,Z4599,Z869,Z869⟩,⟨(R Z1788 u39 39),Z5582,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2620,(R Z6578 u95 95),Z2620,Z2620⟩,⟨Z3477,(R (R Z7483 u46 46) u80 80),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3759,(R Z7709 u92 92),(R u68 Z162 68)⟩,⟨Z1110,Z5113,Z1110,Z1110⟩,⟨(R u103 Z2018 103),Z5818,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2788 117),(R Z6883 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4143,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5269 u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2220,Z6090,Z2220,Z2220⟩,⟨Z2946,Z7083,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z631 78),Z4394,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1536 78),Z5402,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u103 Z2444 103),(R Z6342 u80 80),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z7367 u95 95),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨Z913,Z4643,Z913,Z913⟩,⟨(R u4 Z1833 4),Z5678,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,(R Z6638 u46 46),Z2669,Z2669⟩,⟨Z3539,(R (R Z7521 u64 64) u92 92),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3606,Z7558,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z4688,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z5755 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R Z7755 u46 46),(R u65 Z206 65)⟩,⟨Z1146,Z5164,Z1146,Z1146⟩,⟨(R u103 Z2057 103),Z5849,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2865,Z6947,Z2865,Z2865⟩⟩,⟨⟨Z456,Z4198,Z456,Z456⟩,⟨Z1314,Z5297,Z1314,Z1314⟩,⟨(R u124 Z2287 124),(R Z6174 u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7134,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4491,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96),(R Z5544 u106 106),(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96)⟩,⟨(R Z2503 u80 80),Z6454,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3359,(R (R Z7430 u46 46) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R Z7627 u46 46),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),Z4718,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z5778 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2743 117),Z6761,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3873,(R Z7813 u46 46),(R u78 Z268 78)⟩,⟨(R Z1179 u95 95),Z5185,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u57 Z2100 57),(R Z5972 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2904,(R Z7004 u95 95),Z2904,Z2904⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4257,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z5335,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨Z2346,Z6254,Z2346,Z2346⟩,⟨(R Z3180 u64 64),Z7205,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4574 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1734,Z5566,Z1734,Z1734⟩,⟨Z2583,(R Z6526 u92 92),Z2583,Z2583⟩,⟨Z3424,(R (R Z7458 u80 80) u95 95),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,(R Z7682 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,Z5079,Z1088,Z1088⟩,⟨Z1974,Z5800,Z1974,Z1974⟩,⟨(R u53 Z2760 53),(R (R Z6835 u46 46) u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3919,(R Z7841 u64 64),(R u4 Z335 4)⟩,⟨(R u96 Z1217 96),Z5228,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2194,Z6020,Z2194,Z2194⟩,⟨(R u57 Z2929 57),Z7050,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4306,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1499 u95 95),Z5383,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6312 u80 80),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3237,(R Z7283 u46 46),Z3237,Z3237⟩⟩,⟨⟨Z877,Z4614,Z877,Z877⟩,⟨(R u103 Z1797 103),(R Z5664 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2634,Z6602,Z2634,Z2634⟩,⟨Z3491,(R (R Z7487 u64 64) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3763,(R (R Z7719 u46 46) u92 92),(R u68 Z166 68)⟩,⟨Z1116,Z5131,Z1116,Z1116⟩,⟨(R u103 Z2023 103),Z5826,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2807 53),(R Z6900 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z384 u80 80),Z4162,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5276 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2238 u123 123),(R Z6110 u80 80),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2954 57),Z7089,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4402,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5408,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2459,(R (R Z6348 u64 64) u80 80),Z2459,Z2459⟩,⟨(R u124 (R u96 Z3308 96) 124),(R Z7388 u46 46),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨Z917,Z4650,Z917,Z917⟩,⟨(R u4 Z1838 4),Z5685,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2691 u60 60),Z6656,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3550,Z7526,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3621,(R Z7565 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),Z4694,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5761 u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2728 53),(R Z6708 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R Z7763 u46 46),(R u65 Z213 65)⟩,⟨Z1152,Z5170,Z1152,Z1152⟩,⟨(R u103 Z2061 103),Z5858,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2881 u64 64),(R Z6958 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z466 u14 14),Z4219,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1331,Z5303,Z1331,Z1331⟩,⟨Z2310,Z6202,Z2310,Z2310⟩,⟨(R u124 (R (R Z3103 u92 92) u123 123) 124),Z7155,(R u124 (R (R Z3103 u92 92) u123 123) 124),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u79 Z746 79),Z4505,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1689 65),(R Z5550 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6478 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R (R Z7434 u80 80) u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3692,(R Z7640 u92 92),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z4730,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,(R Z5784 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2748 117),(R (R Z6784 u80 80) u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z3877,Z7818,Z281⟩,⟨Z1186,Z5192,Z1186,Z1186⟩,⟨(R u121 Z2125 121),(R Z5986 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,(R Z7018 u46 46),Z2908,Z2908⟩⟩,⟨⟨Z546,(R Z4274 u106 106),Z546,Z546⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z5354,(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨(R u78 Z2383 78),Z6274,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3198,Z7236,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z840 65),(R Z4583 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,Z5571,Z1750,Z1750⟩,⟨Z2602,Z6546,Z2602,Z2602⟩,⟨Z3430,(R Z7471 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3735,(R Z7691 u92 92),(R u4 Z145 4)⟩,⟨Z1098,Z5084,Z1098,Z1098⟩,⟨(R u103 Z2005 103),Z5806,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2780 117),(R Z6853 u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3971,(R Z7847 u64 64),(R u4 Z345 4)⟩,⟨Z1224,Z5234,Z1224,Z1224⟩,⟨Z2206,Z6030,Z2206,Z2206⟩,⟨(R u121 Z2934 121),(R (R Z7071 u80 80) u92 92),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z618,Z4311,Z618,Z618⟩,⟨Z1509,Z5390,Z1509,Z1509⟩,⟨(R u79 Z2434 79),(R Z6326 u80 80),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R Z3263 u95 95) u123 123),(R Z7301 u80 80),(R (R Z3263 u95 95) u123 123),(R (R Z3263 u95 95) u123 123)⟩⟩,⟨⟨Z888,Z4619,Z888,Z888⟩,⟨(R u103 Z1808 103),(R Z5668 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2646,(R Z6616 u46 46),Z2646,Z2646⟩,⟨Z3527,Z7506,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3780,(R Z7724 u92 92),(R u68 Z170 68)⟩,⟨Z1121,Z5137,Z1121,Z1121⟩,⟨(R u103 Z2027 103),Z5831,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2819 53),Z6910,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4168,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),Z5280,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z6126 u92 92),Z2242,Z2242⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7117 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4413,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1545 78),Z5414,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6370,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3321,(R (R Z7400 u80 80) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u91 Z948 91),Z4655,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1854 68),Z5689,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2696,Z6664,Z2696,Z2696⟩,⟨Z3570,(R Z7530 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7593 u46 46),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),Z4705,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R Z5766 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2735 53),Z6724,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z244,Z3835,(R (R Z7791 u46 46) u95 95),Z244⟩,⟨Z1156,Z5174,Z1156,Z1156⟩,⟨(R u103 Z2066 103),Z5865,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2885 u64 64),Z6976,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4227,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1338 u92 92),Z5309,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2319 u46 46),Z6214,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7167 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),Z4511,(R (R (R u79 Z754 79) u80 80) u95 95),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨(R u65 Z1703 65),Z5555,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6496 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3384,(R (R Z7441 u80 80) u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3713,(R Z7651 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5063 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1964,Z5790,Z1964,Z1964⟩,⟨(R u117 Z2752 117),(R (R Z6792 u64 64) u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3881,(R (R Z7829 u46 46) u64 64),(R u79 Z315 79)⟩,⟨Z1198,Z5201,Z1198,Z1198⟩,⟨Z2151,Z6000,Z2151,Z2151⟩,⟨(R u57 Z2917 57),(R Z7027 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4286,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,Z5362,Z1469,Z1469⟩,⟨(R u78 Z2390 78),(R Z6290 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3207,(R Z7246 u92 92),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z851 65),Z4590,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u106 106),Z5576,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2610,Z6560,Z2610,Z2610⟩,⟨Z3469,(R (R Z7478 u64 64) u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3741,(R Z7695 u92 92),(R u4 Z154 4)⟩,⟨Z1102,Z5107,Z1102,Z1102⟩,⟨(R u103 Z2011 103),Z5812,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2784 117),(R Z6870 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4127,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1235,Z5251,Z1235,Z1235⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨(R u121 Z2942 121),(R (R Z7078 u46 46) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4386,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5397,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u79 Z2440 79),(R (R Z6334 u46 46) u80 80),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R (R Z7306 u64 64) u80 80),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z901,Z4634,Z901,Z901⟩,⟨(R u4 Z1825 4),Z5673,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2663 u123 123),(R Z6626 u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3533,(R (R Z7513 u92 92) u95 95),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3787,(R Z7730 u92 92),(R u68 Z174 68)⟩,⟨Z1125,(R Z5153 u106 106),Z1125,Z1125⟩,⟨Z2042,Z5838,Z2042,Z2042⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6932 u80 80),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4175,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,Z5285,Z1299,Z1299⟩,⟨Z2255,Z6146,Z2255,Z2255⟩,⟨(R u121 Z2981 121),(R (R Z7124 u46 46) u92 92),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4474 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z5524,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6382,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3331,(R Z7408 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z958 91),Z4667,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1862 68),Z5697,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2701 124),(R Z6674 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3585,Z7543,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,Z7554,(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z4679,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),Z5707,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u124 Z2710 124),(R Z6692 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u1 Z182 1),Z3803,(R Z7747 u64 64),(R u1 Z182 1)⟩,⟨Z1131,Z5159,Z1131,Z1131⟩,⟨(R Z2052 u39 39),Z5845,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2847 117),(R Z6939 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z436,Z4186,Z436,Z436⟩,⟨Z1310,Z5293,Z1310,Z1310⟩,⟨(R u124 Z2276 124),Z6162,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3090 124),Z7131,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4487,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 (R (R Z1654 u92 92) u95 95) 96),Z5531,(R u96 (R (R Z1654 u92 92) u95 95) 96),(R u96 (R (R Z1654 u92 92) u95 95) 96)⟩,⟨Z2494,Z6422,Z2494,Z2494⟩,⟨Z3353,(R (R Z7423 u80 80) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R Z7619 u46 46),(R u65 Z31 65)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨(R Z1945 u46 46),(R Z5772 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2740 117),Z6740,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3861,Z7806,(R u78 Z262 78)⟩,⟨Z1167,Z5181,Z1167,Z1167⟩,⟨(R u57 Z2086 57),Z5962,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2901,Z6995,Z2901,Z2901⟩⟩,⟨⟨(R u79 Z520 79),Z4246,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z5332,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,⟨Z2342,(R Z6234 u80 80),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7199 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4564 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1724,Z5562,Z1724,Z1724⟩,⟨Z2576,(R (R Z6518 u46 46) u92 92),Z2576,Z2576⟩,⟨Z3417,(R (R Z7449 u46 46) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3722,Z7675,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z5071,Z1076,Z1076⟩,⟨Z1971,Z5796,Z1971,Z1971⟩,⟨(R u53 Z2757 53),(R Z6825 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3886,(R Z7837 u46 46),(R u103 Z323 103)⟩,⟨Z1212,(R Z5225 u106 106),Z1212,Z1212⟩,⟨(R Z2162 u46 46),(R Z6014 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2926 57),(R Z7036 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4292,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1496 u95 95),(R Z5378 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2404,(R (R Z6306 u80 80) u92 92),Z2404,Z2404⟩,⟨(R Z3233 u64 64),Z7275,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z871,Z4602,Z871,Z871⟩,⟨Z1789,Z5583,Z1789,Z1789⟩,⟨Z2621,(R Z6582 u95 95),Z2621,Z2621⟩,⟨Z3483,(R (R Z7484 u46 46) u80 80),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3760,(R (R Z7711 u64 64) u92 92),(R u68 Z163 68)⟩,⟨Z1113,Z5114,Z1113,Z1113⟩,⟨(R u103 Z2020 103),Z5819,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2789 117),Z6889,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4150 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R Z5270 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z6094,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z7085,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4395,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1537 96),Z5403,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6344 u80 80),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨(R u96 Z3305 96),Z7380,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z914,Z4645,Z914,Z914⟩,⟨(R u4 Z1834 4),Z5679,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2672,Z6646,Z2672,Z2672⟩,⟨Z3540,(R Z7522 u95 95),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,(R Z7561 u46 46),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z4690,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),(R Z5757 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2724 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3826,Z7756,(R u65 Z207 65)⟩,⟨Z1147,Z5165,Z1147,Z1147⟩,⟨(R u103 Z2058 103),Z5852,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2866,Z6952,Z2866,Z2866⟩⟩,⟨⟨(R Z461 u14 14),Z4206,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1319,Z5298,Z1319,Z1319⟩,⟨(R Z2290 u106 106),(R Z6176 u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),Z7135,(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4494,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z5546 u106 106),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,⟨(R Z2504 u80 80),Z6462,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3372,(R Z7431 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3689,(R (R Z7629 u46 46) u64 64),Z35⟩,⟨(R u53 Z1041 53),Z4719,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1950 u46 46),(R Z5779 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2744 117),(R Z6778 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3874,(R (R Z7814 u46 46) u64 64),(R u78 Z269 78)⟩,⟨(R Z1180 u95 95),Z5186,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u57 Z2102 57),Z5974,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2905,Z7009,Z2905,Z2905⟩⟩,⟨⟨(R u79 Z532 79),Z4258,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5336,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2347,Z6262,Z2347,Z2347⟩,⟨(R (R Z3181 u46 46) u64 64),Z7212,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4576 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,Z5567,Z1735,Z1735⟩,⟨Z2585,(R (R Z6530 u64 64) u92 92),Z2585,Z2585⟩,⟨Z3425,(R Z7461 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R (R Z7684 u46 46) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,Z5080,Z1090,Z1090⟩,⟨Z1975,Z5801,Z1975,Z1975⟩,⟨(R u53 Z2761 53),(R (R Z6838 u64 64) u92 92),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3955,(R Z7843 u46 46),(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),Z5230,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2195,Z6022,Z2195,Z2195⟩,⟨(R u121 Z2931 121),Z7065,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4307,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1500,Z5386,Z1500,Z1500⟩,⟨(R u103 Z2429 103),(R (R Z6314 u80 80) u95 95),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R Z3259 u95 95) u123 123),(R Z7287 u46 46),(R (R Z3259 u95 95) u123 123),(R (R Z3259 u95 95) u123 123)⟩⟩,⟨⟨Z879,Z4615,Z879,Z879⟩,⟨(R u103 Z1802 103),(R Z5665 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2635,Z6606,Z2635,Z2635⟩,⟨Z3493,(R Z7501 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3775,(R Z7720 u92 92),(R u68 Z167 68)⟩,⟨Z1117,Z5132,Z1117,Z1117⟩,⟨(R u103 Z2024 103),Z5827,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2808 53),(R Z6902 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,Z4163,Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5277,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2239 u123 123),(R Z6112 u80 80),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2955 57),(R Z7091 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4404,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1541 96),Z5410,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2461,Z6354,Z2461,Z2461⟩,⟨(R u124 (R u96 Z3309 96) 124),(R Z7392 u46 46),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨(R Z942 u27 27),Z4651,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1848 68),Z5686,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,(R Z6658 u46 46),Z2693,Z2693⟩,⟨Z3563,(R Z7527 u46 46),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3629,(R Z7567 u92 92),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z4695,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5762 u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2729 53),(R Z6716 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3830,(R Z7779 u95 95),(R u65 Z219 65)⟩,⟨Z1153,Z5171,Z1153,Z1153⟩,⟨(R u103 Z2062 103),Z5859,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2882,(R Z6970 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z467 78),Z4222,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1335 u92 92),Z5305,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2313,Z6206,Z2313,Z2313⟩,⟨Z3105,(R Z7159 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z749 79),Z4506,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1692 65),Z5551,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6486,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3378,(R (R Z7438 u80 80) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3707,(R Z7641 u92 92),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),Z4731,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,(R Z5785 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2749 117),(R Z6787 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3878,Z7821,(R (R Z303 u15 15) u39 39)⟩,⟨Z1189,Z5194,Z1189,Z1189⟩,⟨(R u121 Z2126 121),Z5990,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2909,Z7020,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z548 4),(R Z4275 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5356,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u78 Z2384 78),(R Z6278 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3200,(R Z7241 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z843 65),(R Z4585 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),Z5572,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,Z6548,Z2607,Z2607⟩,⟨Z3443,(R Z7472 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3737,(R Z7692 u92 92),(R u4 Z146 4)⟩,⟨Z1099,Z5087,Z1099,Z1099⟩,⟨(R u103 Z2007 103),Z5807,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2781 117),(R (R Z6855 u64 64) u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4122,(R Z7849 u46 46),(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),(R Z5248 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨(R u121 Z2939 121),(R Z7072 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z619,Z4374,Z619,Z619⟩,⟨Z1518,Z5393,Z1518,Z1518⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z6328 u80 80),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨(R u124 Z3291 124),(R (R Z7303 u46 46) u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z895,Z4622,Z895,Z895⟩,⟨Z1815,(R Z5670 u106 106),Z1815,Z1815⟩,⟨Z2649,Z6618,Z2649,Z2649⟩,⟨Z3528,Z7510,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3782,(R (R Z7727 u46 46) u92 92),(R u68 Z171 68)⟩,⟨Z1122,(R Z5149 u106 106),Z1122,Z1122⟩,⟨(R u103 Z2028 103),Z5833,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2821 53),Z6911,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4170,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z5281,Z1288,Z1288⟩,⟨Z2243,Z6130,Z2243,Z2243⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7119 u92 92) u95 95),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4414,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1546 78),Z5417,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6372,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3323,(R Z7401 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u91 Z952 91),Z4660,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1857 68),Z5691,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2697 124),Z6666,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3581,(R Z7536 u95 95),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,Z7594,(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z4706,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1925,(R Z5767 u106 106),Z1925,Z1925⟩,⟨(R u53 Z2736 53),Z6725,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3837,Z7797,(R Z249 u14 14)⟩,⟨Z1158,Z5176,Z1158,Z1158⟩,⟨Z2070,Z5868,Z2070,Z2070⟩,⟨Z2894,(R Z6985 u92 92),Z2894,Z2894⟩⟩,⟨⟨Z493,Z4230,Z493,Z493⟩,⟨Z1339,Z5312,Z1339,Z1339⟩,⟨(R Z2320 u46 46),(R Z6218 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7169 u46 46) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),(R Z4554 u106 106),(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨Z1706,Z5557,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6502 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3385,(R (R Z7442 u80 80) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3716,(R (R Z7656 u46 46) u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),Z5064,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1965,Z5791,Z1965,Z1965⟩,⟨Z2753,Z6794,Z2753,Z2753⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3882,(R Z7832 u64 64),(R u103 (R u79 Z316 79) 103)⟩,⟨(R Z1203 u32 32),Z5202,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2157 u46 46),Z6002,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2918 57),(R Z7030 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4287,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1472,(R Z5373 u106 106),Z1472,Z1472⟩,⟨(R u78 Z2394 78),(R Z6292 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3208,(R Z7253 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z854 65),Z4591,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1764 u106 106),Z5577,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2611,Z6562,Z2611,Z2611⟩,⟨Z3470,(R (R Z7479 u46 46) u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3750,(R (R (R Z7701 u46 46) u92 92) u95 95),(R u4 Z158 4)⟩,⟨Z1103,Z5108,Z1103,Z1103⟩,⟨(R u103 Z2012 103),Z5813,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2785 117),(R Z6874 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4133,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),Z5256,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨(R u121 Z2943 121),(R Z7079 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4387,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 Z1530 96),Z5398,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u103 Z2441 103),(R (R Z6336 u46 46) u80 80),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u96 Z3300 96),Z7317,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z903,Z4636,Z903,Z903⟩,⟨(R u4 Z1827 4),Z5674,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2665 u123 123),(R Z6628 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3534,(R Z7516 u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z175,Z3789,(R (R Z7737 u46 46) u95 95),Z175⟩,⟨Z1126,(R Z5155 u106 106),Z1126,Z1126⟩,⟨Z2044,Z5839,Z2044,Z2044⟩,⟨(R u117 Z2836 117),(R Z6934 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4181,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,Z5288,Z1300,Z1300⟩,⟨(R Z2266 u60 60),Z6148,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3010 57),(R Z7125 u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4478,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5525,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2481,(R Z6386 u46 46),Z2481,Z2481⟩,⟨Z3337,(R Z7409 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z961 91),Z4670,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1863 68),Z5698,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2703 124),(R Z6676 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3586,(R Z7545 u64 64),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3595,Z7555,(R u1 Z10 1)⟩,⟨(R u4 Z978 4),Z4685,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),(R Z5753 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2715,(R Z6694 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z186 1),Z3805,(R Z7750 u46 46),(R u1 Z186 1)⟩,⟨Z1134,Z5161,Z1134,Z1134⟩,⟨(R Z2053 u39 39),Z5846,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6940 u80 80),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z440,Z4187,Z440,Z440⟩,⟨Z1311,Z5294,Z1311,Z1311⟩,⟨(R u124 Z2278 124),(R Z6166 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3092 124),Z7132,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4488,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),(R Z5542 u106 106),(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96)⟩,⟨Z2497,Z6426,Z2497,Z2497⟩,⟨Z3355,(R Z7428 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z7620,(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),Z4715,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1946 u46 46),(R Z5773 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2741 117),(R Z6747 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3866,Z7810,(R u78 Z263 78)⟩,⟨(R Z1176 u95 95),Z5182,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 Z2089 57),Z5966,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2902,(R Z6997 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4250,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5333,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨Z2344,(R Z6236 u80 80),Z2344,Z2344⟩,⟨Z3158,(R Z7200 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4566 u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1726,Z5564,Z1726,Z1726⟩,⟨Z2581,(R (R Z6520 u46 46) u92 92),Z2581,Z2581⟩,⟨Z3418,(R Z7450 u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3725,(R Z7678 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,Z5072,Z1082,Z1082⟩,⟨Z1972,Z5797,Z1972,Z1972⟩,⟨(R u53 Z2758 53),Z6826,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3907,(R Z7838 u46 46),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u96 Z1213 96),Z5226,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2189,(R Z6016 u46 46),Z2189,Z2189⟩,⟨(R u57 Z2927 57),(R Z7038 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4298,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1497 u95 95),(R Z5381 u106 106),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2407,(R (R Z6308 u80 80) u92 92),Z2407,Z2407⟩,⟨(R Z3234 u64 64),(R Z7279 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z873,Z4606,Z873,Z873⟩,⟨(R Z1790 u39 39),Z5586,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2622,(R Z6592 u95 95),Z2622,Z2622⟩,⟨Z3488,(R (R (R Z7485 u46 46) u64 64) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3761,(R Z7715 u92 92),(R u68 Z164 68)⟩,⟨Z1114,(R Z5128 u106 106),Z1114,Z1114⟩,⟨(R u103 Z2021 103),Z5821,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2805,Z6895,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z373 68),Z4154,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R Z5273 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R Z6098 u64 64),Z2224,Z2224⟩,⟨(R u57 Z2952 57),(R Z7086 u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4398,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5406,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u103 (R u79 Z2447 79) 103),(R (R Z6345 u64 64) u80 80),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨(R u96 Z3306 96),(R Z7382 u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z915,Z4646,Z915,Z915⟩,⟨(R u4 Z1836 4),Z5680,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2678,(R Z6652 u64 64),Z2678,Z2678⟩,⟨Z3546,Z7523,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7562 u46 46),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),Z4691,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R Z5759 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),Z6704,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R Z7759 u46 46),(R u65 Z208 65)⟩,⟨Z1150,Z5166,Z1150,Z1150⟩,⟨(R u103 Z2059 103),Z5853,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2878,Z6953,Z2878,Z2878⟩⟩,⟨⟨(R Z462 u14 14),(R Z4214 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1320,Z5299,Z1320,Z1320⟩,⟨Z2295,Z6182,Z2295,Z2295⟩,⟨(R u124 (R (R Z3101 u92 92) u123 123) 124),(R Z7142 u95 95),(R u124 (R (R Z3101 u92 92) u123 123) 124),(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u79 Z742 79),Z4498,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u1 Z1663 1),(R Z5547 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u80 80),Z6470,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3373,(R Z7432 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,(R Z7637 u92 92),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),Z4720,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,(R Z5781 u106 106),Z1951,Z1951⟩,⟨(R u117 Z2745 117),(R Z6781 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3875,(R Z7816 u64 64),(R u78 Z274 78)⟩,⟨(R Z1181 u95 95),Z5188,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2906,Z7014,Z2906,Z2906⟩⟩,⟨⟨(R u91 Z535 91),Z4259,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),Z5339,(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,⟨Z2376,Z6270,Z2376,Z2376⟩,⟨(R (R Z3182 u46 46) u64 64),Z7224,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4581 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1739,Z5568,Z1739,Z1739⟩,⟨Z2598,(R (R Z6532 u64 64) u92 92),Z2598,Z2598⟩,⟨Z3427,(R (R Z7464 u46 46) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3732,Z7685,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,Z5081,Z1093,Z1093⟩,⟨Z1976,Z5803,Z1976,Z1976⟩,⟨(R u53 Z2762 53),(R Z6844 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3959,(R Z7844 u46 46),(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),Z5231,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2196,(R Z6026 u64 64),Z2196,Z2196⟩,⟨(R u121 Z2932 121),(R Z7068 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4309,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1505,Z5388,Z1505,Z1505⟩,⟨(R u79 Z2431 79),(R Z6318 u80 80),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3260 u95 95) u123 123),(R (R Z7289 u46 46) u64 64),(R (R Z3260 u95 95) u123 123),(R (R Z3260 u95 95) u123 123)⟩⟩,⟨⟨Z882,Z4617,Z882,Z882⟩,⟨(R u103 Z1803 103),(R Z5666 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2636,Z6610,Z2636,Z2636⟩,⟨Z3498,Z7502,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3776,(R Z7721 u92 92),(R u68 Z168 68)⟩,⟨Z1118,Z5134,Z1118,Z1118⟩,⟨(R u103 Z2025 103),Z5828,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2810 53),Z6904,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4166,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5278,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2240 u123 123),Z6114,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z2956 57),(R Z7094 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4406,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5411,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2463,(R Z6358 u92 92),Z2463,Z2463⟩,⟨(R u96 Z3310 96),(R (R Z7394 u46 46) u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z944,Z4652,Z944,Z944⟩,⟨(R u68 Z1851 68),Z5687,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2694 124),(R Z6660 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3566,Z7528,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7576,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z4696,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R Z5763 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),Z6719,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,Z3831,(R (R Z7783 u46 46) u95 95),Z225⟩,⟨Z1154,Z5172,Z1154,Z1154⟩,⟨(R u103 Z2064 103),Z5862,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2883 u64 64),(R Z6971 u92 92),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4223,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1336 u92 92),Z5306,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2316 u46 46),Z6210,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7161,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),Z4509,(R (R (R u79 Z752 79) u80 80) u95 95),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨(R u65 Z1694 65),Z5552,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6489 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3380,(R (R Z7439 u80 80) u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3710,(R (R Z7642 u64 64) u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),Z5059,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1962,(R Z5788 u106 106),Z1962,Z1962⟩,⟨(R u117 Z2750 117),(R (R Z6789 u46 46) u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3879,Z7825,(R Z304 u39 39)⟩,⟨Z1192,Z5196,Z1192,Z1192⟩,⟨(R u121 Z2128 121),(R Z5994 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2914 57),(R Z7021 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4278,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5359,Z1447,Z1447⟩,⟨Z2388,Z6284,Z2388,Z2388⟩,⟨Z3205,(R (R Z7244 u46 46) u92 92),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z845 65),(R Z4586 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5573,Z1761,Z1761⟩,⟨Z2608,Z6550,Z2608,Z2608⟩,⟨Z3445,(R (R Z7475 u46 46) u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3738,(R (R Z7693 u46 46) u92 92),(R u4 Z152 4)⟩,⟨Z1100,Z5103,Z1100,Z1100⟩,⟨(R u103 Z2008 103),Z5809,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2782 117),(R Z6862 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4125,(R (R Z7850 u46 46) u64 64),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),Z5249,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,Z6054,Z2210,Z2210⟩,⟨(R u121 Z2940 121),(R Z7076 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4381 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1527 96),Z5395,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u79 Z2437 79),(R Z6330 u80 80),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u96 Z3294 96),(R Z7304 u80 80),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z897,Z4626,Z897,Z897⟩,⟨Z1818,(R Z5671 u106 106),Z1818,Z1818⟩,⟨(R Z2660 u123 123),Z6620,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3530,(R Z7511 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3783,(R (R Z7728 u46 46) u92 92),(R u68 Z172 68)⟩,⟨Z1123,(R Z5150 u106 106),Z1123,Z1123⟩,⟨(R u103 Z2029 103),Z5834,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2833 117),Z6914,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4171,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1290,Z5283,Z1290,Z1290⟩,⟨Z2247,Z6138,Z2247,Z2247⟩,⟨(R u121 Z2977 121),(R Z7122 u92 92),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4418,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1568,(R Z5522 u106 106),Z1568,Z1568⟩,⟨(R (R Z2478 u46 46) u64 64),Z6374,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3325,(R Z7405 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u91 Z954 91),Z4665,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1859 68),Z5692,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2699,(R Z6670 u64 64),Z2699,Z2699⟩,⟨Z3582,(R (R Z7538 u64 64) u95 95),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7602 u95 95),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z4707,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,(R Z5768 u106 106),Z1928,Z1928⟩,⟨(R u117 Z2737 117),(R Z6727 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3839,(R Z7802 u64 64),(R Z250 u14 14)⟩,⟨Z1161,Z5177,Z1161,Z1161⟩,⟨Z2076,Z5871,Z2076,Z2076⟩,⟨Z2897,(R Z6986 u92 92),Z2897,Z2897⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4235,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1340 u92 92),Z5328,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2321,(R Z6220 u46 46),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7190 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),(R Z4558 u106 106),(R (R (R u79 Z756 79) u80 80) u95 95),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨Z1712,Z5558,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6510 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3388,(R (R (R Z7443 u64 64) u80 80) u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7662,Z88⟩,⟨(R u117 Z1067 117),Z5066,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z5792,Z1966,Z1966⟩,⟨(R u53 Z2754 53),(R Z6802 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3883,(R Z7833 u46 46),(R u103 Z317 103)⟩,⟨Z1205,Z5204,Z1205,Z1205⟩,⟨(R Z2158 u46 46),Z6006,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2920 57),(R Z7031 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4288,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,(R Z5374 u106 106),Z1473,Z1473⟩,⟨(R Z2395 u106 106),(R Z6294 u80 80),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3209,Z7254,Z3209,Z3209⟩⟩,⟨⟨Z859,Z4594,Z859,Z859⟩,⟨Z1765,Z5579,Z1765,Z1765⟩,⟨Z2613,Z6564,Z2613,Z2613⟩,⟨Z3471,(R Z7480 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3756,(R (R Z7702 u92 92) u95 95),(R u68 Z159 68)⟩,⟨Z1104,Z5109,Z1104,Z1104⟩,⟨(R u103 Z2013 103),Z5816,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2786 117),(R Z6878 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4134,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1244 57),Z5257,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,Z6082,Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R Z7080 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4390,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u78 Z1532 78),Z5399,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6338 u80 80),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨(R u124 Z3301 124),Z7329,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z908,Z4641,Z908,Z908⟩,⟨(R u4 Z1828 4),Z5675,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z6630,Z2666,Z2666⟩,⟨Z3536,(R (R Z7518 u46 46) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3793,(R Z7738 u95 95),(R u1 Z176 1)⟩,⟨Z1127,(R Z5156 u106 106),Z1127,Z1127⟩,⟨Z2046,Z5841,Z2046,Z2046⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6935 u80 80) u92 92),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4182,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5290,Z1302,Z1302⟩,⟨(R Z2267 u60 60),Z6150,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3011 57),(R Z7126 u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4480,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5527,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2485,Z6394,Z2485,Z2485⟩,⟨Z3341,(R (R Z7410 u64 64) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z966,Z4671,Z966,Z966⟩,⟨(R u68 Z1864 68),Z5700,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2706 124),Z6678,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3589,Z7549,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31207 ok31207)
