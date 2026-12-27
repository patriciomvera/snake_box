import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s35587 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195197) (lf 8560081971703559094304) (lf 90117)) (node (lf 8412526037914533249156) (lf 1080990361923141637) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 125358956970084) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 8191075021639542636556) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1384581) (lf 3449251) (lf 8191210143922015158310) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 1144034163663290412) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 9371981942711529554020) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 7674638246268285353998) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 1144009971790233646) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849705) (lf 123157382348852) (lf 132503030849705) (lf 132503030849705)) (node (lf 680005) (lf 1022421579084578838) (lf 680005) (lf 680005)) (node (lf 7986667575) (lf 7674674278363839266836) (lf 7986667575) (lf 7986667575))) (node (node (lf 87971266199692) (lf 1144016568389681159) (lf 87971266199692) (lf 87971266199692)) (node (lf 12416622761) (lf 1144031961552699446) (lf 12416622761) (lf 12416622761)) (node (lf 15101321435) (lf 1022435874480783408) (lf 15101321435) (lf 15101321435)) (node (lf 3293449) (lf 936831191234347030) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138823) (lf 3178833) (lf 8560145022098342395936) (lf 1138823)) (node (lf 783718705347707014) (lf 981880387821486124) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12027736542807803314182) (lf 1117024662674407536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136905372803301) (lf 855760899175579660) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624254603) (lf 3539327) (lf 8191210149419573297200) (lf 13624254603)) (node (lf 1433647) (lf 6862999539014284247086) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 124803965485068) (lf 16040730767) (lf 16040730767)) (node (lf 62129454063665) (lf 8560145012202737745934) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147925139) (lf 1035926879268028468) (lf 12147925139) (lf 12147925139)) (node (lf 12550824099) (lf 1144026467618766900) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1022421579353014298) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 5903651740395191353366) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1812127759) (lf 136353133158520) (lf 1812127759) (lf 1812127759)) (node (lf 105015911276699) (lf 1117019159478976566) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101206689) (lf 124807723647036) (lf 15101206689) (lf 15101206689)) (node (lf 3211543) (lf 8560289131788860375062) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3391845) (lf 792723698397610020) (lf 1155205)) (node (lf 11342766245) (lf 963864884029079596) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 9371972927815693402198) (lf 5436416069) (lf 5436416069)) (node (lf 13355938164704931299370) (lf 5903633721598635327502) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13758734477) (lf 119858310512645) (lf 8560262128882793775160) (lf 13758734477)) (node (lf 105015240155279) (lf 8412553062806469427246) (lf 105015240155279) (lf 105015240155279)) (node (lf 184723389874192) (lf 78071969841166) (lf 184723389874192) (lf 184723389874192)) (node (lf 974947) (lf 8559964871516177481748) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 14630821942) (lf 3825410071) (lf 3825410071)) (node (lf 101716973625493) (lf 8855464075059188760628) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 1130507970812559392) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 7969714098252183502870) (lf 2056379) (lf 2056379))) (node (node (lf 15100813465) (lf 125358956404836) (lf 15100813465) (lf 15100813465)) (node (lf 69823216705591) (lf 8486466146488078221370) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307766132933) (lf 1044959920871243838) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227943) (lf 855768595756974106) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335879) (lf 3375473) (lf 8560289139485441769508) (lf 335879)) (node (lf 11611234467) (lf 119860459044908) (lf 11611234467) (lf 11611234467)) (node (lf 8560262142083443769540) (lf 1117019166055792742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 8191048001141289992206) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 1144008872412823596) (lf 7969930293024530235454) (lf 3288604689)) (node (lf 26941189365777) (lf 1144034163797508142) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085556881) (lf 1022424877485293588) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 6494001592850987663380) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 963872580610506757) (lf 14563942553) (lf 14563942553)) (node (lf 34638307581975) (lf 1116994970222805046) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 1022413883576811558) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089201) (lf 7010555464011580047382) (lf 2089201) (lf 2089201))) (node (node (lf 29140078370853) (lf 131956428824688) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819243169) (lf 8855464078357723643962) (lf 12819243169) (lf 12819243169)) (node (lf 108203214782563297027211302) (lf 5534662810227242549260) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522869) (lf 8191093047033168429088) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286727) (lf 3178821) (lf 7969822190140798730272) (lf 286727)) (node (lf 30239724216359) (lf 1117019160485757030) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342723) (lf 139652608131198) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454227529) (lf 7010501415318493364236) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1646737) (lf 3375485) (lf 7010591507102250238000) (lf 1646737)) (node (lf 97318390292621) (lf 1117015864433901612) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 9372063008604333998182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735087) (lf 7010591488410552565774) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 837768495663366196) (lf 10134659219) (lf 10134659219)) (node (lf 11879686313) (lf 1144013269854765108) (lf 11879686313) (lf 11879686313)) (node (lf 5973254165) (lf 972859989528608790) (lf 5973254165) (lf 5973254165)) (node (lf 17114783975) (lf 855765297222090772) (lf 17114783975) (lf 17114783975))) (node (node (lf 10335977612) (lf 14631403653) (lf 10335977612) (lf 10335977612)) (node (lf 136901614280857) (lf 131956025983030) (lf 136901614280857) (lf 136901614280857)) (node (lf 17114587355) (lf 101161714024504) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 7231979443291280621590) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3424597) (lf 8560172043696106668064) (lf 1204363)) (node (lf 1035923583015338118) (lf 810742494550982700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512067) (lf 1026940576170016854) (lf 13490512067) (lf 13490512067)) (node (lf 9150666052579048063176) (lf 7674728317161321299980) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 126452897726469) (lf 8191291214212866113584) (lf 11476885643)) (node (lf 26941189316623) (lf 837765192095285294) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845511) (lf 1022425976460066828) (lf 16040845511) (lf 16040845511)) (node (lf 13577312604388730732592) (lf 8191327224318187470862) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3691192343) (lf 1080962875676033076) (lf 3691192343) (lf 3691192343)) (node (lf 33538930286643) (lf 9150548929844295155764) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441748119) (lf 1022435873004388378) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114393) (lf 7010456384819777716246) (lf 16712114393) (lf 16712114393))) (node (node (lf 6375563279) (lf 119861129830486) (lf 6375563279) (lf 6375563279)) (node (lf 1126004372998078618) (lf 1144050653250650166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843875) (lf 124808529051708) (lf 843875) (lf 843875)) (node (lf 3490079) (lf 7010483408616565243930) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3408231) (lf 8560081973902582349860) (lf 1105927)) (node (lf 11879653541) (lf 1035922479140749356) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 9372026971011221946454) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 675618013457858574) (lf 1941707) (lf 1941707))) (node (node (lf 9961448974183116652550) (lf 123156846141484) (lf 1044939574134423612) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 119860459061294) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 1022431474152505358) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 720657308266528788) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 125353251864630) (lf 5972893717) (lf 5972893717)) (node (lf 828761849185206420) (lf 9150620987438333214772) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973401673) (lf 1022435873407041568) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884563640414) (lf 738672806287671318) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1335331) (lf 131956026171504) (lf 1335331) (lf 1335331)) (node (lf 4228309039) (lf 123159933567034) (lf 4228309039) (lf 4228309039)) (node (lf 128108474179749) (lf 1022439174357893188) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 7674701303260138422298) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335889) (lf 3482023) (lf 8560081975002093977638) (lf 335889)) (node (lf 12550791339) (lf 1144026467081895980) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1144050659424714872) (lf 13758980291) (lf 13758980291)) (node (lf 893029) (lf 720654009731645454) (lf 893029) (lf 893029))) (node (node (lf 10805715087) (lf 112161864065070) (lf 8560289153779092930622) (lf 10805715087)) (node (lf 62125695672361) (lf 1144037462332391470) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609772716176) (lf 1022439171136667668) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712114357) (lf 8560036929110215540756) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550627475) (lf 119859250765882) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 15034056758) (lf 1515577) (lf 1515577)) (node (lf 1117015867454455960) (lf 1022421580158320678) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1974497) (lf 7969786155846221561878) (lf 1974497) (lf 1974497))) (node (node (lf 88255274414891845003001860) (lf 139653010202750) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1515697) (lf 9371981919621785370682) (lf 1515697) (lf 1515697)) (node (lf 135805324288167) (lf 7674485122781442850828) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522871) (lf 7010510433512864399392) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 936836688792485920) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1117024657909678192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 918844288368394372) (lf 136354475901048) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642281) (lf 7010510422517748121612) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793767374980) (lf 3473789) (lf 855780690384879664) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 9150611975841031946284) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 1022398488668962828) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194287) (lf 855761998687207438) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403111059) (lf 119858848112692) (lf 10403111059) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 8412553066105004310580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106587207) (lf 1044959918186889238) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 999880487445430292) (lf 2039929) (lf 2039929))) (node (node (lf 4228128795) (lf 15034056839) (lf 4228128795) (lf 4228128795)) (node (lf 1531963) (lf 126458870415414) (lf 1531963) (lf 1531963)) (node (lf 15101321433) (lf 1022424879901212728) (lf 15101321433) (lf 15101321433)) (node (lf 3162383) (lf 8560145016600784257046) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3490135) (lf 8560226086891635212320) (lf 1597587)) (node (lf 3825541159) (lf 981883686356418604) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 1144034166481862742) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579047833768) (lf 5534689832924518449166) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9887652990688889487364) (lf 94566925910060) (lf 972878680487854136) (lf 9887652990688889487364)) (node (lf 91277957943850287122137102) (lf 123156979695662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065159878) (lf 1022398488803180558) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507057856721) (lf 6493929535256949604372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546404981246148614) (lf 1144013270325116980) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 1117012566435889204) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 1022408385615937568) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 6125039690877872898070) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375858199) (lf 1080981567239487574) (lf 6375858199) (lf 6375858199)) (node (lf 33539064504365) (lf 1026932877709574202) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 127550328954940) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 6789194537325686030362) (lf 3178789) (lf 3178789)))) (node (node (node (lf 581639) (lf 3211625) (lf 8560118002699601379364) (lf 581639)) (node (lf 15637815465) (lf 7896044227642150830124) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 131956429504624) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 7674521152677973508110) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 1035922479140667399) (lf 936857579513495612) (lf 1187857)) (node (lf 131404458745999) (lf 981902378188587054) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206729) (lf 1022399588717477908) (lf 15101206729) (lf 15101206729)) (node (lf 2007219) (lf 7969714097152671875092) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 131950321729590) (lf 10268893333) (lf 10268893333)) (node (lf 1098977826827436180) (lf 9372062981116543303732) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901657) (lf 1022408385884373028) (lf 8120901657) (lf 8120901657)) (node (lf 14093884494345342271550) (lf 6494001593950499291158) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 11476967587) (lf 139652607549566) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 1117012566838542394) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 1130525565549002822) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457327) (lf 8560172040397571784730) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598057) (lf 3424627) (lf 8560118003799113007142) (lf 598057)) (node (lf 6862972516324592599178) (lf 8855401020266358947884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794251) (lf 1144039664711090276) (lf 1794251) (lf 1794251)) (node (lf 16175177933) (lf 7969714093854136991758) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 119858445459502) (lf 7969930297422576746566) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 8855473078959908634670) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 1022405086409916438) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 7231916391796985692180) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698373275) (lf 123157785665594) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136281) (lf 136353133035574) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331868874) (lf 1130525563401519142) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293443) (lf 7010591492808599076886) (lf 3293443) (lf 3293443))) (node (node (lf 125905692565667) (lf 1035953267547095140) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 119861130395734) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 6051207673089068548108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277113) (lf 6789194540624220913696) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 7305766425083811184672) (lf 1138821)) (node (lf 96218610196643) (lf 1144046255808168048) (lf 96218610196643) (lf 96218610196643)) (node (lf 1026932878649892996) (lf 1117018065604640868) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835916005) (lf 7231916387398939181068) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812062219) (lf 3408255) (lf 972874282441343024) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 9150666019036560490540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730823) (lf 1022407284762116108) (lf 16040730823) (lf 16040730823)) (node (lf 2089199) (lf 7231979438893234110478) (lf 2089199) (lf 2089199))) (node (node (lf 14161240211) (lf 123157383012404) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 963882482523619380) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 1022413882771505178) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988264353848) (lf 8191210134026410508308) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 6375612439) (lf 126457528238085) (lf 6375612439) (lf 6375612439)) (node (lf 11584834534455804051482) (lf 1035953265466703926) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101321377) (lf 1044959920468590648) (lf 15101321377) (lf 15101321377)) (node (lf 3227925) (lf 8560172038198548529174) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3342681) (lf 6789149506826970382372) (lf 106501)) (node (lf 7046766629) (lf 9150395803058917769260) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 1144037465016746070) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 7674512145478718750734) (lf 892971) (lf 892971))) (node (node (lf 11610988683) (lf 837764092583575559) (lf 8191210153817619808312) (lf 11610988683)) (node (lf 97318524510351) (lf 918836590242381870) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065127054) (lf 1022407284896333838) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175145137) (lf 7231799298206673846292) (lf 16175145137) (lf 16175145137))) (node (node (lf 117657878806662) (lf 102263641554998) (lf 117657878806662) (lf 117657878806662)) (node (lf 11363464594523139899412) (lf 1080987067951743028) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804653068439) (lf 87967574491168) (lf 135804653068439) (lf 135804653068439)) (node (lf 136904835801273) (lf 7010483406417541988374) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960982613441822734) (lf 1144031962157006934) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1423171021246464044) (lf 1144026468021420090) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 57731139018789) (lf 972881979761164350) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 8191147086930162090010) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3391851) (lf 1044925280483246116) (lf 1630343)) (node (lf 3154485291) (lf 8855274919476792344620) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 1080989269525135460) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 5903651735997144842254) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 1116987274514333740) (lf 999917870841004092) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 1026940573485662254) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948497) (lf 1022418280415428628) (lf 16174948497) (lf 16174948497)) (node (lf 2056419) (lf 7010501419716539875348) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 136348502523958) (lf 10805780629) (lf 10805780629)) (node (lf 31339772796951) (lf 123157785034806) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622509721) (lf 1022421580024102948) (lf 123709622509721) (lf 123709622509721)) (node (lf 140203773386943) (lf 8191102048734865047574) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013887651) (lf 125359359058020) (lf 12013887651) (lf 12013887651)) (node (lf 139650796044462) (lf 1080987068354396218) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 1044959922079203408) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 6789140497428692369440) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384583) (lf 3252619) (lf 972868784883204134) (lf 1384583)) (node (lf 26941055082509) (lf 1026940573351444524) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1117024664016584816) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 7305658328797149446158) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027202705) (lf 1035923578652311557) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 837768490630168628) (lf 11879702701) (lf 11879702701)) (node (lf 981902380672499858) (lf 1022418280549646358) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800663) (lf 8560081965106489327636) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797013) (lf 1080966174210916410) (lf 10805797013) (lf 10805797013)) (node (lf 11511308765289750364184) (lf 1026938369496236086) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9224371956382669815962) (lf 138000520937520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 8560117995003019984918) (lf 3178761) (lf 3178761))) (node (node (lf 125906229469349) (lf 1117018060839911524) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624713411) (lf 1080981572004216918) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 8191029985643268849676) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 7305703374689027883040) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3244349) (lf 828750296393383968) (lf 548869)) (node (lf 8412526040113556504708) (lf 1080990363332509798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530236715075) (lf 126458468597862) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129454243913) (lf 8560009903114404757516) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1646725) (lf 3473785) (lf 8560145025396877279270) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 1026943871886327852) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 9372026978707803340900) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 7969786151448175050766) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 1144009971924451374) (lf 3422724115) (lf 3422724115)) (node (lf 11879702673) (lf 1035926877187260468) (lf 11879702673) (lf 11879702673)) (node (lf 5570600981) (lf 1022424877619511318) (lf 5570600981) (lf 5570600981)) (node (lf 17114800375) (lf 7969822183543728963604) (lf 17114800375) (lf 17114800375))) (node (node (lf 87971266199692) (lf 1144016568994218042) (lf 87971266199692) (lf 87971266199692)) (node (lf 12416622745) (lf 15034171446) (lf 12416622745) (lf 12416622745)) (node (lf 15101321431) (lf 1022439173015715888) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 972859988790181910) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3244369) (lf 7674728328156437577760) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1008901985585709100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 1144046260438679664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 999876089398919180) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403045515) (lf 8925921287) (lf 7674737344151785357360) (lf 10403045515)) (node (lf 26941189349415) (lf 981883686490636334) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966939847) (lf 855760901658624012) (lf 14966939847) (lf 14966939847)) (node (lf 13577312605488510992464) (lf 7969876223440722624526) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147957909) (lf 1035926877187244039) (lf 12147957909) (lf 12147957909)) (node (lf 12550824083) (lf 1008923976355463220) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 1022424877887946778) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775456441) (lf 6493947550754970746902) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228079639) (lf 139651668025470) (lf 4228079639) (lf 4228079639)) (node (lf 105015911211163) (lf 1144040757645852726) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976446263456) (lf 108858295500860) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277079) (lf 6493974574551758274586) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3424613) (lf 7010555471708161441828) (lf 1220741)) (node (lf 11879653543) (lf 119858310594604) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 8855473100950141190230) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 6124994650483552600078) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 119858311241772) (lf 936853181466918972) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 8855274920576303972398) (lf 131404458762415) (lf 131404458762415)) (node (lf 184725470322704) (lf 124804099702798) (lf 184725470322704) (lf 184725470322704)) (node (lf 974899) (lf 6051252713483388846100) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 14630838326) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025317) (lf 9150611980239078457396) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 1022424878290599968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 892989) (lf 8191075027137100775446) (lf 892989) (lf 892989))) (node (node (lf 1319057) (lf 126458467762181) (lf 1319057) (lf 1319057)) (node (lf 4228341807) (lf 8855401027962940342330) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132901) (lf 1022425980218163268) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260711) (lf 936833390257602586) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598023) (lf 3408241) (lf 6789194543922755797030) (lf 598023)) (node (lf 12550774955) (lf 123158993928236) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 1144040763820064870) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 8559982882616152113166) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 810743599364210734) (lf 8191291221909447508030) (lf 5436088337)) (node (lf 62125695688749) (lf 1026943872020545582) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579089) (lf 1022425976996937748) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 6789149498030877360148) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 963872583764852794) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855654) (lf 1144016568389681206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454570648) (lf 1022418281623388198) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2089185) (lf 7231916392896497319958) (lf 2089185) (lf 2089185))) (node (node (lf 55528894341157) (lf 136354475319416) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564849) (lf 9150611983537613340730) (lf 1564849) (lf 1564849)) (node (lf 131407277777095) (lf 5903597691702104670220) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359031) (lf 8560027928508030550048) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 8191183119025716002848) (lf 155659)) (node (lf 56628003282983) (lf 1144040757645852677) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907571876035) (lf 125359359623268) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454227497) (lf 7305649320498383061004) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1384601) (lf 3391869) (lf 7674674293757002055728) (lf 1384601)) (node (lf 95119232770189) (lf 1144037462198173740) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 9372063014101892137072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 7674674275065304383502) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 112162266718260) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 7896044232040197341236) (lf 11879686289) (lf 11879686289)) (node (lf 565269) (lf 1022435872735952918) (lf 565269) (lf 565269)) (node (lf 17114783959) (lf 882786895388966932) (lf 17114783959) (lf 17114783959))) (node (node (lf 10738630796) (lf 14631403527) (lf 10738630796) (lf 10738630796)) (node (lf 16711622825) (lf 136354072559670) (lf 16711622825) (lf 16711622825)) (node (lf 17114587351) (lf 124806918275128) (lf 17114587351) (lf 17114587351)) (node (lf 3260685) (lf 7674701301061115166742) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3359063) (lf 7674737335355692335136) (lf 1335435)) (node (lf 1384489) (lf 6862999537914772619308) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 1035947775424774230) (lf 15503794375) (lf 15503794375)) (node (lf 9150666052579048063144) (lf 8191237151226128269324) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624369291) (lf 783720902088310828) (lf 855785088431390776) (lf 13624369291)) (node (lf 34637770711055) (lf 112161863417902) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966907023) (lf 1022431474018287628) (lf 14966907023) (lf 14966907023)) (node (lf 132507192074449) (lf 8560289127390813863950) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5838659603) (lf 1116991672560844852) (lf 5838659603) (lf 5838659603)) (node (lf 33538930286629) (lf 9371909858729212428340) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 1022439171539320858) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114361) (lf 7674539171474529533974) (lf 16712114361) (lf 16712114361))) (node (node (lf 6375858203) (lf 123159664697430) (lf 6375858203) (lf 6375858203)) (node (lf 1126004372998013082) (lf 963882482926272570) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 811075) (lf 118753900298300) (lf 811075) (lf 811075)) (node (lf 3211553) (lf 7674566195271317061658) (lf 3211553) (lf 3211553)))) (node (node (node (lf 122887) (lf 3424615) (lf 828752495416639524) (lf 122887)) (node (lf 12416524453) (lf 1080958476085542956) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 9372062999808240975958) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 7010438366023221690382) (lf 1941675) (lf 1941675))) (node (node (lf 11745239183) (lf 1026915279751708679) (lf 936856480001851452) (lf 11745239183)) (node (lf 105015105904783) (lf 123158993944622) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101206733) (lf 1022435872199081998) (lf 15101206733) (lf 15101206733)) (node (lf 2056437) (lf 7010483405318030360596) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 125353386082358) (lf 3825475609) (lf 3825475609)) (node (lf 1098979476296319140) (lf 9371981916323250487348) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120901719) (lf 1022439171941974048) (lf 8120901719) (lf 8120901719)) (node (lf 1720444884563640382) (lf 7010501420816051503126) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2617548835) (lf 136354072666232) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672815) (lf 1026940574290968634) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307497435301) (lf 1044959921273897028) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 8191210137324945391642) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598033) (lf 3539313) (lf 828753594928267302) (lf 598033)) (node (lf 11745452171) (lf 981902378054369324) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 1035953273654001764) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 7010483402019495477262) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456911) (lf 112161864081454) (lf 7674737355146901635140) (lf 11879456911)) (node (lf 62125695672337) (lf 8855464071760653877294) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 1130525562193559572) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 6789194534027151147028) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698111123) (lf 119859250782266) (lf 14698111123) (lf 14698111123)) (node (lf 31339772813353) (lf 125358016593974) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066955) (lf 1022424878693253158) (lf 122610245066955) (lf 122610245066955)) (node (lf 139654621692128) (lf 8191147084731138834454) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 88255274414894044227608580) (lf 139653010145287) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1515681) (lf 9150666026733141884986) (lf 1515681) (lf 1515681)) (node (lf 128108608413863) (lf 8190993956846249820172) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178809) (lf 7674593220167616217120) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 999887084515196960) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1117024658043895920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 139653010784382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 6789194529629104635916) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1138699) (lf 3539325) (lf 882802288551755824) (lf 1138699)) (node (lf 130303739076749) (lf 9371972904725949218860) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415751) (lf 1022399588180606988) (lf 14027415751) (lf 14027415751)) (node (lf 17114718439) (lf 936826793187835918) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 119858848129076) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8855274923874838855732) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1022405086678351898) (lf 52232775721031) (lf 52232775721031)) (node (lf 66527500640313) (lf 1044916484390223892) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612443) (lf 125358016864356) (lf 6375612443) (lf 6375612443)) (node (lf 34638710399003) (lf 131956428636214) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025179297) (lf 1022425979412856888) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211535) (lf 7674728322658879438870) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3178841) (lf 8191327234213792120864) (lf 1597603)) (node (lf 7046766631) (lf 1008905284120641580) (lf 7046766631) (lf 7046766631)) (node (lf 15503909063) (lf 1026943874704900182) (lf 15503909063) (lf 15503909063)) (node (lf 9150666052578913616040) (lf 5903624714399380570126) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1206973497100812292) (lf 94567060127788) (lf 999900278654730296) (lf 1206973497100812292)) (node (lf 91277957943849737030778894) (lf 1035923578652377134) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 999913480043151502) (lf 1022399588314824718) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057856689) (lf 6789077440436839301140) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83573018345606) (lf 1144013269854748679) (lf 83573018345606) (lf 83573018345606)) (node (lf 11363464596172608782372) (lf 1144034164200161332) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 119311441649815) (lf 1022413883174158368) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712016089) (lf 6493974572352735019030) (lf 16712016089) (lf 16712016089))) (node (node (lf 6375858191) (lf 1080981567373705302) (lf 6375858191) (lf 6375858191)) (node (lf 4094124085) (lf 1035940076964331578) (lf 4094124085) (lf 4094124085)) (node (lf 1859779) (lf 127558583386172) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 792718200839471130) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171591) (lf 3260777) (lf 855774093315112996) (lf 1171591)) (node (lf 15637881001) (lf 981886984891351084) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 136354476015736) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 7969669057857863204878) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 1035922481355735084) (lf 972886377069330492) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1008923975952810030) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948553) (lf 1022405086275698708) (lf 16174948553) (lf 16174948553)) (node (lf 2023651) (lf 8191075026037589147668) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 131948911968263) (lf 10805780631) (lf 10805780631)) (node (lf 1098979476296204436) (lf 112162668757046) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12691900403601495359512) (lf 1022418281489170468) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783967) (lf 747680005542428694) (lf 17114783967) (lf 17114783967))) (node (node (lf 12013838499) (lf 139652607565950) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 1144034164602814522) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 1044959921408114758) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522863) (lf 8191291202118238208026) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79791760605869320014184452) (lf 3473779) (lf 855775192826740774) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 9150548925446248644652) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 1080990369439416422) (lf 1663115) (lf 1663115)) (node (lf 16175177901) (lf 8191075022739054264334) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 119858445475886) (lf 8560226107782356140102) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 9371981913024715604014) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 1022407285433204758) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 7674638249566820237332) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 1026922978548154426) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279119913) (lf 139651667968054) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126021967331868826) (lf 1044959919260631078) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3416479) (lf 7674674279463350894614) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436579) (lf 1035953267681312868) (lf 125906229436579) (lf 125906229436579)) (node (lf 4765294659) (lf 123159665279062) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 6789077436038792790028) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309881) (lf 792721499374354464) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 7674701306558673305632) (lf 1204357)) (node (lf 127004935774371) (lf 1144050653720461432) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 1144039663368912996) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 7674638245168773726220) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9597722763) (lf 3441023) (lf 999895880608219184) (lf 9597722763)) (node (lf 1062946280693907596) (lf 9372026947921477763116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027382927) (lf 1022408384273760268) (lf 14027382927) (lf 14027382927)) (node (lf 17114718383) (lf 7674701296663068655630) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 1026919680013271092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 119860459110452) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1022418280818081818) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130793) (lf 7305793440084505690132) (lf 16712130793) (lf 16712130793))) (node (node (lf 4228128783) (lf 126457528508518) (lf 4228128783) (lf 4228128783)) (node (lf 11584834534455803985946) (lf 1080989262411497526) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101272273) (lf 104460248924220) (lf 15101272273) (lf 15101272273)) (node (lf 3277077) (lf 8191246163922941165590) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3318163) (lf 747687702123823140) (lf 172037)) (node (lf 3825606697) (lf 9371756731943835041836) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 8486529212276024311894) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 8191020979543525720078) (lf 909411) (lf 909411))) (node (node (lf 13758472331) (lf 112161729118215) (lf 8560145035292481929272) (lf 13758472331)) (node (lf 105015240155303) (lf 7896044228741662457902) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978770662473870) (lf 1022408384407977998) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132506789224625) (lf 7674521155976508391444) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 13691297846) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 1117015864970772532) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 124805307662368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9187586568371679461560) (lf 7231844335302459260950) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1318945) (lf 15034171525) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 981902378993893434) (lf 1564735) (lf 1564735)) (node (lf 13134568226422340206660) (lf 1022435875420307518) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3326245) (lf 7010591495007622332442) (lf 3326245) (lf 3326245)))) (node (node (node (lf 57349) (lf 3457387) (lf 7674701308757696561188) (lf 57349)) (node (lf 3959791659) (lf 9150422824656682041388) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 1117018066544164964) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 6493947546356924235790) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 1116987273641295879) (lf 1044953867785797692) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 1035947772740419630) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085556937) (lf 81370504724500) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056403) (lf 7231862348601457147924) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 139646903238710) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930791) (lf 1026922976333217846) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043081) (lf 1022424878559035428) (lf 136903762043081) (lf 136903762043081)) (node (lf 9408965512754617893054) (lf 8560036930209727168534) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8338730055520019054755) (lf 126458870415365) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819308721) (lf 1117015865373425722) (lf 12819308721) (lf 12819308721)) (node (lf 57731273252903) (lf 1022439175700070488) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 738678303845810208) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646727) (lf 3375481) (lf 1044926379994873894) (lf 1646727)) (node (lf 33538393350157) (lf 1035947772606201900) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 1144046261780856944) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994217999302828) (lf 6789194530728616263694) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7674638256168252850316) (lf 1080959577006932014) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524526737) (lf 112162266071092) (lf 97318524526737) (lf 97318524526737)) (node (lf 729171) (lf 82470016352278) (lf 729171) (lf 729171)) (node (lf 8523800631) (lf 828743699323617300) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797005) (lf 1116994971095728186) (lf 10805797005) (lf 10805797005)) (node (lf 94300641405253634983526424) (lf 1035945568885194806) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1826911) (lf 1022424879364341808) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 855766396733718550) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 1117018060974129252) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 1117010369023246422) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 6493974566855176880140) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440955) (lf 7674638256163890004000) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 7010591498306157215776) (lf 90119)) (node (lf 8412526040113757855876) (lf 1080990363466727526) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6778593349) (lf 131956026736752) (lf 6778593349) (lf 6778593349)) (node (lf 62129454243881) (lf 6789140486433576091660) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1253521) (lf 3187075) (lf 8560289140584953397286) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 1035951071141085228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 9372063007504822370404) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 8191147080333092323342) (lf 8523735143) (lf 8523735143))) (node (node (lf 5570207763) (lf 98964972421172) (lf 5570207763) (lf 5570207763)) (node (lf 16174686383) (lf 1080962874132054068) (lf 16174686383) (lf 16174686383)) (node (lf 729157) (lf 1022425977131155478) (lf 729157) (lf 729157)) (node (lf 16712130791) (lf 8191183112428646236180) (lf 16712130791) (lf 16712130791))) (node (node (lf 10738679956) (lf 117661435486294) (lf 10738679956) (lf 10738679956)) (node (lf 16711622837) (lf 125358956118070) (lf 16711622837) (lf 16711622837)) (node (lf 14967070935) (lf 1130525564072607792) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 999881586957058070) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3260753) (lf 7969876233336327274528) (lf 1335431)) (node (lf 1035920284480454790) (lf 9150368781461153497132) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12027736550504451858438) (lf 1144050658485190776) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 136904835899593) (lf 8191210129628363997196) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 117656804573189) (lf 7969885249331675054128) (lf 11476787339)) (node (lf 26941189349391) (lf 1008905284254859310) (lf 26941189349391) (lf 26941189349391)) (node (lf 13624729743) (lf 1022421578413490188) (lf 13624729743) (lf 13624729743)) (node (lf 13577312605488510992432) (lf 8191237152325639897102) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 1035926879402246196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 837768498751226002) (lf 8412679166894570913844) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110882003) (lf 1022425977399590938) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905775325369) (lf 6789095455934860443670) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375563287) (lf 139651668041854) (lf 6375563287) (lf 6375563287)) (node (lf 102816351084699) (lf 1117024657037197366) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 124807857881148) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 6789122479731647971354) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3457381) (lf 7969786163542802956324) (lf 1351813)) (node (lf 12416524455) (lf 123156845477932) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 9150621006130030886998) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 6493929531958414721038) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 119858310512647) (lf 972881979022753852) (lf 1171471)) (node (lf 131403519221903) (lf 9150422825756193669166) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513271052884049936) (lf 1022424877082640398) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 15033475126) (lf 2214797333) (lf 2214797333)) (node (lf 134702591025301) (lf 9371972909123995729972) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 1022425977802244128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25502253116) (lf 8560009908611962896406) (lf 25502253116) (lf 25502253116))) (node (node (lf 15100813457) (lf 126458468032614) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705583) (lf 9150548933142830039098) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644037) (lf 1022431477776384068) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309863) (lf 999883785980313626) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598021) (lf 3441009) (lf 792724797909237798) (lf 598021)) (node (lf 11611234443) (lf 1080976072298594348) (lf 11611234443) (lf 11611234443)) (node (lf 181424452288522) (lf 1117024663613931632) (lf 181424452288522) (lf 181424452288522)) (node (lf 925805) (lf 6493974567954688507918) (lf 925805) (lf 925805))) (node (node (lf 5436219409) (lf 95666437537838) (lf 8560226103384309628990) (lf 5436219409)) (node (lf 62125695688745) (lf 1080987067549089838) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353737) (lf 1022431474555158548) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224480056518695862450) (lf 747678906030800916) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7969822190145161576596) (lf 963872580610506759) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93696104730989123407855638) (lf 117661435084854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117012018962432152) (lf 91266109374502) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2040049) (lf 7305703369191469744150) (lf 2040049) (lf 2040049))) (node (node (lf 88253503491431971867082756) (lf 136354475335800) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564833) (lf 9371972912422530613306) (lf 1564833) (lf 1564833)) (node (lf 131407277777063) (lf 6493893502061884063756) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408183) (lf 6494001599448057430048) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3227973) (lf 8560118000500578123808) (lf 286731)) (node (lf 30239724199971) (lf 1144040758115811430) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907840311491) (lf 126458871251046) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738633) (lf 7969732107153134878732) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1646745) (lf 3416479) (lf 8191183127821809025072) (lf 1646745)) (node (lf 97318390243469) (lf 8486529189186280128556) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 16845135932) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114734831) (lf 8191183109130111352846) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 963869282075574277) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 981886985428222004) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257321074708) (lf 1022439171270885398) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16577781975) (lf 936830091722719252) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214813719) (lf 14631403655) (lf 2214813719) (lf 2214813719)) (node (lf 16711622809) (lf 139652607492150) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 1022421581366280248) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293453) (lf 7969849206241004863510) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3408215) (lf 8191246169420499304480) (lf 1597579)) (node (lf 2751782949) (lf 918833291573231660) (lf 2751782949) (lf 2751782949)) (node (lf 14430036163) (lf 1080983771698561110) (lf 14430036163) (lf 14430036163)) (node (lf 8855486620552901755048) (lf 8560172032700990390284) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 810742499852582956) (lf 882806686598266936) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 963865983540707374) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040648847) (lf 1022439170599796748) (lf 16040648847) (lf 16040648847)) (node (lf 16175194321) (lf 5903633724897170210836) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832446984211) (lf 1116991672695062580) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538930286613) (lf 123159933517876) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 1044959918455324698) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905641238745) (lf 8191048005539336503318) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 4228046863) (lf 123159664713814) (lf 4228046863) (lf 4228046863)) (node (lf 1126002723126591642) (lf 119860459159610) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 811043) (lf 122052435230780) (lf 811043) (lf 811043)) (node (lf 3244321) (lf 8191075029336124031002) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3457383) (lf 7010591500505180471332) (lf 188423)) (node (lf 15637749925) (lf 1116987273641377836) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 125359359737956) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 7231799294908138962958) (lf 1958115) (lf 1958115))) (node (node (lf 11745222795) (lf 1026915282100977708) (lf 972885277557686332) (lf 11745222795)) (node (lf 105015105872015) (lf 1026932876904267822) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 1022439170734014478) (lf 16174948557) (lf 16174948557)) (node (lf 2007267) (lf 7231844334202947633172) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 126450682740741) (lf 5972959257) (lf 5972959257)) (node (lf 1098979476296319124) (lf 9150666023434607001652) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973401625) (lf 1130525562998865952) (lf 5973401625) (lf 5973401625)) (node (lf 1720444884563509310) (lf 8191093041535610290198) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2886000675) (lf 136354072559623) (lf 2886000675) (lf 2886000675)) (node (lf 8523341879) (lf 1035947773545726010) (lf 8523341879) (lf 8523341879)) (node (lf 134705543946405) (lf 1022435875957178438) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359023) (lf 8560145018799807512602) (lf 3359023) (lf 3359023)))) (node (node (node (lf 335897) (lf 3359091) (lf 7010591501604692099110) (lf 335897)) (node (lf 12550758563) (lf 1008923975818592300) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 1080989269927788644) (lf 13758980235) (lf 13758980235)) (node (lf 892973) (lf 7231844330904412749838) (lf 892973) (lf 892973))) (node (node (lf 14026940559) (lf 963865986695086126) (lf 8560181070686570725444) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 9150611976940543574062) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 712787) (lf 1044959918052671508) (lf 712787) (lf 712787)) (node (lf 2023543) (lf 792714902304587796) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 123157785034757) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136309) (lf 126457528238134) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 1022431475763118118) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 8560081966206000955414) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063587) (lf 139653010219134) (lf 99517145063587) (lf 99517145063587)) (node (lf 1450145) (lf 9372026955618059157562) (lf 1450145) (lf 1450145)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211577) (lf 8191102054232423186464) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 1044923081459990560) (lf 548899)) (node (lf 88859811120682653817520134) (lf 1144046255673950320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026930679425286276) (lf 1035953272311824484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751456828358694338600) (lf 792710504258076684) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1006739467) (lf 3359103) (lf 891809487940714544) (lf 1006739467)) (node (lf 792728653582860428) (lf 8855473077860397006892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027415695) (lf 1022401787203895308) (lf 14027415695) (lf 14027415695)) (node (lf 1958119) (lf 999877188910546958) (lf 1958119) (lf 1958119))) (node (node (lf 14161207443) (lf 123157382996020) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 9150422829054728552500) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1022407285701640218) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264484952) (lf 7231979442191768993812) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214780943) (lf 125358016593927) (lf 2214780943) (lf 2214780943)) (node (lf 33539064487963) (lf 136354475212854) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101321425) (lf 1022431476971077688) (lf 15101321425) (lf 15101321425)) (node (lf 3178773) (lf 7969876227838769135638) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 8560262115688654241824) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 8412526040109193527340) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1080987070233444438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 7010429358823966933006) (lf 909421) (lf 909421))) (node (node (lf 1206988890464952324) (lf 837764092583575557) (lf 1044936275599523896) (lf 1206988890464952324)) (node (lf 97318524510375) (lf 1116988373153005614) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074081079438) (lf 1022401787338113038) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057660081) (lf 675621311992741908) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963853893275631750) (lf 1144013270459334708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11363464596172608782356) (lf 1026943872423198772) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 135804250415255) (lf 1022418281220735008) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712016057) (lf 6789122477532624715798) (lf 16712016057) (lf 16712016057))) (node (node (lf 10551960982613844508694) (lf 1117010363385823237) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4094124077) (lf 1080976073238118458) (lf 4094124077) (lf 4094124077)) (node (lf 1859747) (lf 1022424880303865918) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 7010555466210603302938) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3309929) (lf 936838887815741476) (lf 1237127)) (node (lf 8560118009301034123428) (lf 1008908582655574060) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399365) (lf 139653010899070) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 8191029986742780477454) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 1080958476085460999) (lf 999907975236206652) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 8855401021365870575662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16175079633) (lf 1022407285298987028) (lf 16175079633) (lf 16175079633)) (node (lf 2023635) (lf 8560009907512451268628) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 131950455947318) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930803) (lf 963872580610506806) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709622509769) (lf 90166597746724) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114718431) (lf 7305658333195195957270) (lf 17114718431) (lf 17114718431))) (node (node (lf 11476983971) (lf 125359358771205) (lf 11476983971) (lf 11476983971)) (node (lf 17114325167) (lf 1026943872825851962) (lf 17114325167) (lf 17114325167)) (node (lf 9003056068993060733092) (lf 1022435876628267088) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211569) (lf 8560289133987883630618) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187975) (lf 3506547) (lf 882796790993616934) (lf 1187975)) (node (lf 33538393350187) (lf 9371909854331165917228) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698504387) (lf 1117019166458445926) (lf 14698504387) (lf 14698504387)) (node (lf 15906676941) (lf 8560009904213916385294) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 123156980342830) (lf 8560262136579375169606) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 9372026949020989390894) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569923) (lf 1022408384944848918) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 7969786154746709934100) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868939) (lf 1035930177937129530) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279119897) (lf 119861129429046) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126021967331803290) (lf 96763667513392) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3547567) (lf 7969822184643240591382) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 1080989263820882020) (lf 99517413531813) (lf 99517413531813)) (node (lf 5033746499) (lf 1026938376475672662) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 675616913946230796) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326265) (lf 7010555469509138186272) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7969849211738563002400) (lf 1335429)) (node (lf 127005338443943) (lf 1144050653854679160) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687899719) (lf 1080990368097239142) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 7969786150348663422988) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3473791) (lf 1044931877553012784) (lf 10403029131)) (node (lf 1062944631225090188) (lf 9372062976718496792620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845521) (lf 1022413881831981068) (lf 16040845521) (lf 16040845521)) (node (lf 1958063) (lf 7969849201842958352398) (lf 1958063) (lf 1958063))) (node (node (lf 1220629) (lf 1026919680147488820) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 123158993993780) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 84669039607834) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130777) (lf 8560226080294565445652) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375612431) (lf 131955086458887) (lf 6375612431) (lf 6375612431)) (node (lf 11584825526706189451290) (lf 1117018059967332406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622460577) (lf 124807320944700) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293461) (lf 8191291199919214952470) (lf 3293461) (lf 3293461)))) (node (node (node (lf 303109) (lf 3514795) (lf 8560036937906308562980) (lf 303109)) (node (lf 7046832169) (lf 837764092583657516) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 8855464093750886432854) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 8559955861018387841038) (lf 909355) (lf 909355))) (node (node (lf 11611021453) (lf 963864884028997637) (lf 7969876246530466807864) (lf 11611021453)) (node (lf 97318524477583) (lf 981886985025568814) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 1022413881966198798) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 7969669061156398088212) (lf 16174948529) (lf 16174948529))) (node (node (lf 1677910037) (lf 13691314230) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 1144037462735044660) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 855771896774901792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 7305631311597431685142) (lf 2089211) (lf 2089211))) (node (node (lf 158331889188880) (lf 15034171527) (lf 158331889188880) (lf 158331889188880)) (node (lf 34638576148527) (lf 1008923976758116410) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134568226422340206628) (lf 1022439173955239998) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162407) (lf 7674674281662374150170) (lf 3162407) (lf 3162407)))) (node (node (node (lf 139271) (lf 3539307) (lf 8191210142822503530532) (lf 139271)) (node (lf 3959808043) (lf 9371783753541599313964) (lf 3959808043) (lf 3959808043)) (node (lf 15638077641) (lf 1144039664308437092) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 7010456380421731205134) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 1144008872278605868) (lf 1044957166320730172) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 1080983769014206510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579145) (lf 124804502355988) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056371) (lf 7674584206371291693076) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 139647037456438) (lf 14563877013) (lf 14563877013)) (node (lf 34638441930775) (lf 1035930175722176566) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043033) (lf 1022431475628900388) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089209) (lf 6789194535126662774806) (lf 2089209) (lf 2089209))) (node (node (lf 1351717) (lf 126458870685798) (lf 1351717) (lf 1351717)) (node (lf 12819308705) (lf 1144037463137697850) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563847118798918) (lf 1044959922616074328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 7010501426313609642016) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187973) (lf 3408249) (lf 7674701309857208188966) (lf 1187973)) (node (lf 33538124849165) (lf 1080983768879988780) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 1144050659827368056) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 792711603769704462) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 1080959577141149742) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 963869282075590708) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973368901) (lf 124804636573718) (lf 5973368901) (lf 5973368901)) (node (lf 7986798679) (lf 7010591491709087449108) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094669) (lf 1144016568389681157) (lf 10403094669) (lf 10403094669)) (node (lf 11511308765289750265880) (lf 1080981565829988406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523604055) (lf 1022431476434206768) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 882787994900594710) (lf 3227913) (lf 3227913))) (node (node (lf 6641602578041397330052) (lf 1144039658604183652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 1144031966787518550) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 7010483400919983849484) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 7969786161343779700768) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 7674674284960909033504) (lf 155655)) (node (lf 1368103) (lf 1117019160351539302) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 136354073247864) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642341) (lf 738667308729532428) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1384593) (lf 3219847) (lf 828759092486406192) (lf 1384593)) (node (lf 97318390292645) (lf 1080987067414872108) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 9372026979807314968678) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927727) (lf 8560081961807954444302) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 98965106638900) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849681) (lf 1116991671687888948) (lf 132503030849681) (lf 132503030849681)) (node (lf 729109) (lf 1022431474689376278) (lf 729109) (lf 729109)) (node (lf 16712130775) (lf 8560117993903508357140) (lf 16712130775) (lf 16712130775))) (node (node (lf 10738679948) (lf 14631403525) (lf 10738679948) (lf 10738679948)) (node (lf 136901614280873) (lf 126458467762230) (lf 136901614280873) (lf 136901614280873)) (node (lf 140202699612375) (lf 1044959919931719728) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195149) (lf 1044917583901851670) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3342673) (lf 8191237162221244547104) (lf 1597575)) (node (lf 1035923583082487942) (lf 9371729710346070769708) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12027736550504384708614) (lf 123159933796438) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 8560145011103226118156) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 14630838277) (lf 7969930285327948841008) (lf 13624270987)) (node (lf 34637904994343) (lf 9371756733043346669614) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966939791) (lf 1022424876948422668) (lf 14966939791) (lf 14966939791)) (node (lf 13577312605488510795824) (lf 8191291195521168441358) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 1080962875541815348) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8855401024664405458996) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 1022431474957811738) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114409) (lf 693636810013884438) (lf 16712114409) (lf 16712114409))) (node (node (lf 4228079631) (lf 119861129814102) (lf 4228079631) (lf 4228079631)) (node (lf 1126004372998078634) (lf 1144046255204073526) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 827491) (lf 114355853721660) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 720660606801412122) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3359079) (lf 8191147092427720228900) (lf 1613957)) (node (lf 15637749927) (lf 1026915279751790636) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 9150666042126304673878) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 6789077437138304417806) (lf 2056429) (lf 2056429))) (node (node (lf 3154255887) (lf 123156846125100) (lf 999903577189630012) (lf 3154255887)) (node (lf 105015105904807) (lf 9371783754641110941742) (lf 105015105904807) (lf 105015105904807)) (node (lf 1513271052884049936) (lf 1022425976594284558) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1666396739890462770) (lf 6789122476433113088020) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3825410069) (lf 15033491510) (lf 3825410069) (lf 3825410069)) (node (lf 134702322458773) (lf 8855473082258443518004) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 1022431475360464928) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 6789140491931134230550) (lf 2089087) (lf 2089087))) (node (node (lf 1843361) (lf 131956026155120) (lf 1843361) (lf 1843361)) (node (lf 8523341883) (lf 9371909862027747311674) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 1022435875822960708) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326247) (lf 7231979445490303877146) (lf 3326247) (lf 3326247)))) (node (node (node (lf 204817) (lf 3457393) (lf 8191147093527231856678) (lf 204817)) (node (lf 11745452195) (lf 1117004869317623852) (lf 11745452195) (lf 11745452195)) (node (lf 1679563) (lf 1144046261378203760) (lf 1679563) (lf 1679563)) (node (lf 7584194605) (lf 6789122473134578204686) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 837765197128482862) (lf 8191327250706466537534) (lf 9731956877)) (node (lf 62125695688721) (lf 1117015864568119342) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353681) (lf 1022435872601735188) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712114405) (lf 7010510426915794632724) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 963872583899070522) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 14631403574) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9150593986187843141784) (lf 124805710315558) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2040033) (lf 7674638250666331865110) (lf 2040033) (lf 2040033))) (node (node (lf 88255274378863047984037892) (lf 139653010145285) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12416589985) (lf 9150620990736868098106) (lf 12416589985) (lf 12416589985)) (node (lf 135805324288199) (lf 7010402336126691033100) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424567) (lf 6789149504627947126816) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 855771894291857440) (lf 548875)) (node (lf 56628540203047) (lf 1144040758250029158) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 131956429389936) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642313) (lf 8191093036038052151308) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646761) (lf 3441021) (lf 8560118009296671146032) (lf 1646761)) (node (lf 130304007577765) (lf 8855464070661142249516) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 1022395190134030348) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974511) (lf 8560117990604973473806) (lf 1974511) (lf 1974511))) (node (node (lf 14161191059) (lf 963869285229969460) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 1008908583192444980) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1130525562327777302) (lf 1761367) (lf 1761367)) (node (lf 1144050661371723990) (lf 972858889278554132) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 2214813711) (lf 15034056837) (lf 2214813711) (lf 2214813711)) (node (lf 1116994424494424216) (lf 125359358771254) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025179345) (lf 882806688678707256) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326221) (lf 8191210135125922136086) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3424599) (lf 8191291205416773091360) (lf 1335443)) (node (lf 3288670247) (lf 7896017206044386557996) (lf 3288670247) (lf 3288670247)) (node (lf 15503777987) (lf 1117012568717590614) (lf 15503777987) (lf 15503777987)) (node (lf 9150634525732254580904) (lf 8560262104693537964044) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 810742499986800684) (lf 936849882932019256) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 119858444812334) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845455) (lf 1044959917515800588) (lf 16040845455) (lf 16040845455)) (node (lf 132507191877809) (lf 6124994653782087483412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838921751) (lf 1144013269854748677) (lf 5838921751) (lf 5838921751)) (node (lf 31339638464533) (lf 1080983769416859700) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 1022407286104293408) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641238713) (lf 8559982887014198624278) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6375530511) (lf 1035945570965700694) (lf 6375530511) (lf 6375530511)) (node (lf 9224227823600260169882) (lf 123158994042938) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 138003608223804) (lf 1876195) (lf 1876195)) (node (lf 3277089) (lf 8560009910810986151962) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3178857) (lf 7674674287159932289060) (lf 319495)) (node (lf 12416589993) (lf 1144008871808253996) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 126458871365734) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 7305586271203111387150) (lf 2056431) (lf 2056431))) (node (node (lf 783705509597364358) (lf 1035922479140667397) (lf 999906875724562492) (lf 783705509597364358)) (node (lf 131403384938639) (lf 1144026467216113710) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 1044959917650018318) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 7674566191972782178324) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 126452763508790) (lf 5973155865) (lf 5973155865)) (node (lf 9002839869819446395028) (lf 9372026952319524274228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901705) (lf 1044959918857977888) (lf 8120901705) (lf 8120901705)) (node (lf 1720444884026638398) (lf 8560027923010472411158) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 11208532131) (lf 136354072682616) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 1080983769819512890) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 1022439174492110918) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440943) (lf 7674728324857902694426) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598041) (lf 3391859) (lf 7674674288259443916838) (lf 598041)) (node (lf 12550758539) (lf 8412679162496524402732) (lf 12550758539) (lf 12550758539)) (node (lf 1663171) (lf 1117018066946818148) (lf 1663171) (lf 1663171)) (node (lf 16175177957) (lf 7674566188674247294990) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715085) (lf 963865986829303854) (lf 8560226106682844512324) (lf 10805715085)) (node (lf 11216124826914795126824) (lf 9371972905825460846638) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698602707) (lf 1022401787874983958) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 7010555462912068419604) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698111115) (lf 123157785649210) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136297) (lf 131955086458934) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610245001371) (lf 1022435873809694758) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 828744798835245078) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499043) (lf 1035953265466703877) (lf 99517413499043) (lf 99517413499043)) (node (lf 104465954111648) (lf 9372062984415078187066) (lf 104465954111648) (lf 104465954111648)) (node (lf 9076870068535266394310) (lf 5903633720499123699724) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227961) (lf 8560036935707285307424) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7231979448788838760480) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1144046255204073479) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026932878448541828) (lf 1080989268585611364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404901) (lf 7010555458514021908492) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812045835) (lf 3383707) (lf 936845484885508144) (lf 1812045835)) (node (lf 1062946280693907620) (lf 9371981911925203976236) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966988999) (lf 1022405085738827788) (lf 14966988999) (lf 14966988999)) (node (lf 16040911023) (lf 1044913185855340558) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 123157382332423) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 9371783757939645825076) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1022408385213284378) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264484920) (lf 7969849205141493235732) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 4228128791) (lf 125358016880740) (lf 4228128791) (lf 4228128791)) (node (lf 11584834534455804051498) (lf 139653010145334) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025113761) (lf 1130525564609478712) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195157) (lf 8191237156723686408214) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3277145) (lf 8560289137286418513952) (lf 1089541)) (node (lf 3825541157) (lf 8486313016404165951532) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1117015867252473942) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 7231790287708884205582) (lf 893027) (lf 893027))) (node (node (lf 112709673787531) (lf 837764097616855084) (lf 7674701319752812838968) (lf 112709673787531)) (node (lf 105015240155307) (lf 1144009971319881774) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071978771065159822) (lf 1022405085873045518) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175145169) (lf 7010438369321756573716) (lf 16175145169) (lf 16175145169))) (node (node (lf 117657945956486) (lf 102263507337270) (lf 117657945956486) (lf 117657945956486)) (node (lf 11363446580124630417428) (lf 1035951071677956148) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976533143) (lf 1130504672277626912) (lf 122609976533143) (lf 122609976533143)) (node (lf 16711884985) (lf 720658407778156566) (lf 16711884985) (lf 16711884985))) (node (node (lf 10551960982613844508686) (lf 1144031962022789206) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4094074925) (lf 1117004870257147962) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1022431477373730878) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 7674638252865355120666) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1368199) (lf 3342697) (lf 999889283538452516) (lf 1368199)) (node (lf 1400875) (lf 8412553061706957799468) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1035953273251348580) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 8559964868217642598414) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 1080958477629521964) (lf 1044949469739221052) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 123159933468718) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206673) (lf 1022408384810631188) (lf 15101206673) (lf 15101206673)) (node (lf 2023603) (lf 6493992585651732906004) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 136348368306230) (lf 14563877015) (lf 14563877015)) (node (lf 31339772796967) (lf 119859250151478) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930391) (lf 124805576097828) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114587327) (lf 7674593214670058078230) (lf 17114587327) (lf 17114587327))) (node (node (lf 12013854883) (lf 125359359041636) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866543) (lf 1035951072080609338) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 1022439175163199568) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244337) (lf 6493992592248802672672) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253511) (lf 3539315) (lf 936839987327369254) (lf 1253511)) (node (lf 33538393350181) (lf 123159933452332) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 1144040764222718054) (lf 14698504331) (lf 14698504331)) (node (lf 15906676909) (lf 7010501416418004992014) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 123156980359214) (lf 8560262142076933308496) (lf 14027071633)) (node (lf 97318524526761) (lf 9372062977818008420398) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569875) (lf 1022413882503069718) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 8191147083631627206676) (lf 8523800679) (lf 8523800679))) (node (node (lf 981886983751221386) (lf 1080966174076698682) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511025036863824265240) (lf 123159664312374) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 124806381404208) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3383707) (lf 8191183113528157863958) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 1080989263955099748) (lf 125905692598437) (lf 125905692598437)) (node (lf 13356277955) (lf 1035945575730430038) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 7010438364923710062604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 7231916398394055458848) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 8191210140623480274976) (lf 1597573)) (node (lf 127005338427555) (lf 6862972516317008347180) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027664485213765386246) (lf 1117019165116268646) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835915945) (lf 8191147079233580695564) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 3506559) (lf 7969849220534656024624) (lf 11476770955)) (node (lf 1062946280693858444) (lf 810743594062610478) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966988943) (lf 76972458213388) (lf 14966988943) (lf 14966988943)) (node (lf 1974385) (lf 8191210130727875624974) (lf 1974385) (lf 1974385))) (node (node (lf 10182836929063844724740) (lf 1035926877187244037) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 1117004869854494772) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 124804905009178) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130745) (lf 8560289130689348747284) (lf 16712130745) (lf 16712130745))) (node (node (lf 6375858209) (lf 136353133142136) (lf 6375858209) (lf 6375858209)) (node (lf 11584834533905444192282) (lf 1144039658134208566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101272225) (lf 107758783856700) (lf 15101272225) (lf 15101272225)) (node (lf 3162391) (lf 8191327228716233981974) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3375461) (lf 6789194542823244169252) (lf 565253)) (node (lf 7046897705) (lf 112161729200172) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 9150611998930776129622) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 5682272792713718054926) (lf 811051) (lf 811051))) (node (node (lf 13758505101) (lf 963864887317676076) (lf 8560181064089500958776) (lf 13758505101)) (node (lf 131403519221927) (lf 1008908582789791790) (lf 131403519221927) (lf 131403519221927)) (node (lf 184725470322760) (lf 1022418280012775438) (lf 184725470322760) (lf 184725470322760)) (node (lf 8892402629997261095088) (lf 8191029990041315360788) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797335) (lf 117656670355510) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 8486529193584326639668) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 1022421579755667488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056411) (lf 7674566193072293806102) (lf 2056411) (lf 2056411))) (node (node (lf 1319065) (lf 125358956388452) (lf 1319065) (lf 1319065)) (node (lf 4228341815) (lf 8412679170193105797178) (lf 4228341815) (lf 4228341815)) (node (lf 13134568224772871192612) (lf 1130525565012131902) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211559) (lf 8560117997202043240474) (lf 3211559) (lf 3211559)))) (node (node (node (lf 204807) (lf 3285391) (lf 8560145024297365651492) (lf 204807)) (node (lf 11745468587) (lf 963882481986748460) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 1080990369036763238) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 7674539167076483022862) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 1144008871808172039) (lf 7969876249829001691198) (lf 5435957261)) (node (lf 1450033) (lf 1117012566033236014) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 1022421578950361108) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859795) (lf 8560027921910960783380) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 112162669371450) (lf 12416458905) (lf 12416458905)) (node (lf 31339772698647) (lf 1080966172666970166) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570696) (lf 1044959919126413348) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114734817) (lf 792716001816215574) (lf 17114734817) (lf 17114734817))) (node (node (lf 29140078338083) (lf 131956428808304) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564857) (lf 8486529196882861523002) (lf 1564857) (lf 1564857)) (node (lf 108203214782563847118798886) (lf 1044959923018727518) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 7674584212968361459744) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253509) (lf 3424633) (lf 7969849215037097885734) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 1117012565899018284) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 9150621013826612281444) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211047) (lf 7010555459613533536270) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 1116988374025961518) (lf 1543675923) (lf 1543675923)) (node (lf 11879702697) (lf 119858847465524) (lf 11879702697) (lf 11879702697)) (node (lf 5973368853) (lf 137998776107030) (lf 5973368853) (lf 5973368853)) (node (lf 7986798647) (lf 7231952420594004721684) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805747853) (lf 1144016568860000314) (lf 10805747853) (lf 10805747853)) (node (lf 11511308765289616048152) (lf 1117010363385823286) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025195735) (lf 972874283179769904) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260681) (lf 891795194289553430) (lf 3260681) (lf 3260681))) (node (node (lf 8412490009117514285188) (lf 1144039658738401380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8338874188302428700867) (lf 15034171596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 7674566187574735667212) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522875) (lf 8191147090228696973344) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p35587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a43a25257861a098c14c47e7825e22043f38364a077412c7a4835f20751f2643487c8a4ab010402384df09214666021804519ba355c1978d8aa22b097488a48958e8a466444a47f7808601040c547778eee1fda929c5270dc9494619286e4a49f09741de8396a49b0c3414f524b8086011492252498086011489652478082011417e825f053149161c28348a4871f443fe513ba2761b1a920c1e31aad48fe1168d72a46301cc91880b4a47b1a2c2f8484590d2211291dc6850bb91df643c877d00e5486e262921b00e548e64218881111d48de0aa80908f3f22143cf486f911a21bc363497592ea0ecc4924797910e1e5a91ac3b314a948ce51d83b314b948c63c3877aa45f1eb40de522d82ae04ca273c4e7012148ae44d922991021f9a438c88110e21b1a41ac87910691e4644287908f0f221c3c35227860a4512912c35f2321488e0b080f50121488602980590969487e1da83b31159487607b809093b327044df809093af275c4ec8090a4371df443c8822861f0c3c04847b590f21ed24ffc9fd13fe024290cc0ed0121485e0b18090a42b096c1da839aa4271a4416c5211846a0792907c73f0d3211c43ad86d50ae148368fc85770cbe482e27b84f504ca48261308034a40f0c8c19091bca40b0f048eb51f58e0247d2417c881105d480e07c80908fff201c3ff484d90d221328cfc3c1233d480618c83bf072d150e2a18b30912b22543fb874b160f1b0c1cb46478df248022a1cb0716a2150c58a86610c8e13bc59486f9163e19e43388a39169a0ed434087451112225c44a92018afa1d22323c6490c8e15c42c08b3a960f2cc42c48543162a2cc458383b5147219e458f4b07960e1984324864706320efc3a28889112e15d43fb8167073147fe89a8888a3fb05c48f151fb8dee1a143a451f98caa1b7c2bb51f788e2197a8fac12f06cd47b634e865e8a87150c8f651f3899a12d28f6d1ed166147c62338486a3df116404851ed925a24ac8e0c74121f60eb487e8321064647023bfc77f00e543ee3a0865d04da09bc87d51eb8f5a1fbe43c87ee8fe720ec3f951e98d021d2242dc85b0c81473e3398471239d46fe3a086e306420c8c8df8578a3cf141c873512b8e8215cc37183ae91171d0489547738ee6222a3bbc77723cb22243a251e38e8209a41e883aaa3c309a432f51df8ec62d428eec4cb0b4547368e6882ea3b319e48ec51db84c64766060829a82eb1d0413781750759475e37d874ca31f01cc8c7837ea3ab044409c51d386d2158e16f83ee8abf157c04685628a8705c4598453d8a861b5429e51d18d121bec1e5874aa39f1a3c32f51cd9102226a239c47308de00d28cdc4712335472e37b86850e9517862d485e0a39316c434a84330e1a17da8e3c467235d471612382410ba1470e2d885b50445216642c8748a38311dc8dfc475006946f62368469006946ee2fd85dea373212c44d51b78b6616d401a51b59116223443151b3847e08e482651b1a20221823e6c667234a1a943e6889710c146be33c916ea1ff1d0487f51ad8d021d2a8d5c6750cbd46a60eb8228a34f16bc33b916e8fa7466444a47758eea1f4a425c8811095469612c82e30559468e1868296a343030414e519f86320e5a8cec25d06320e7a8cdc4ef0ae1466644b88888fa321a43e8519784421a5c1125195821204928c9c05704421a5c8a6519186fa01cc8c7c7f10eff217c3bf45e580ae179415f8222a31b011c050847d01850d4e0228241039e08021a4c3490da20d4a086c10f021a1b921d3c31b074d462e36b86e30a7514b6292852d0dc946268c48ff1047e40028c4c23b047a40328c3c1190ada13e28c2c04302b602428c1c5eb08a645628c0c1cf03fe07f4375834ca2ff073c0ff517d876a1fe28bdc05704be09841115179a03210fc8105177a2de197c39f8176a2eb19d4338862c858f0b1c1d1917383aa09c28b8c44d089e121a8b7c74104c6197a8b6c16308be458a8b5c69522d3119c32f516780820a4c24180c2a2b3015c8ac5165801a000413b81e4a2c7015c1228090a2c308ec1bb515f8ade197a8aec25f0cf2456e235865ea2b308940198434a2af16448aac6b709d1454e02c84530121454622e87350d6e18c23d9c8870f65451e02b9146a29b09048a6514f87ba0f9c848514d80ae073c112514b857645128a4c057048a451e112801d0121451602b8243044d204e4428812a287136c048438b87160e3404851418df60f343a8513f88ba024289ec6370c721b1c1cb913b90e222043fd51218e7e16048905139810a158289bc69d097544d644b87f6a2670c6437d839f2263446c3a550f9a1f215e2886c741221944be1e2868904ba1d3c88d839aa25b0c6c1a8512b88e215d22e7c5af0b9d44a639f846b0aed449e1c2834c836b04bc0da5125881a00d2891c73f09de1614890c4710ae1447e39f84ef0b0a11c42bc51178cda0edc3a247f9a22e1ddc44491130ff21dcc44c911d8e9e18d43a2511b9132446644687f8a22f1fdc44a83990d861d3288ac317072d444e1cd86390e8944463a083a6a21f1164318510d84c60eaa885c47109de15e2884c68904b21d2c42cc6411132223442c510786320e72882c3210449440e1fb844d0dce1052880c897112943fe0b890fd8aee1b8c1d650fb8aee43e627a84f7006918ae12e825b144918a6314808f0c55) (ReplayFast.packedGroup 6 0x4aca988c09b00694c3e38285f6a61b1a1497e889b22812bc63448af0a6170f4497a5309862a4bf2983c12f260b152c2904b1386322c4a981c31b07594c060fd85d0a5ff44341f191da94cb19b453252fd8b521bfc43852fb86360ea21acc35910e14be613783aaa5ef17e42f852f584d20e9a979c12f1f194bc612d83b524014bbe4218718a5db030433c825f05f20a6a975c3ef0486088413681d722214ba63c08888a5cf0b7c8ed52e5863247d2971c22920fd4b860e1809096270c5458952df8892486a893c6e9224d4b7632e829aa5b7055c09b52d987920efc56152cd848a089a7cfc0a903b200d25bec6990eb52dbe04284e896bf0c6c1a64b05a59a2e245c98763174e2c142be8b7c960b1d8c5d392cd12aa25445b7846b258215d427a84f702ce05c40b7803516be0f1c3fc917d0766292c58281ef04c22172754cf9f032a3aa296bc5a10b3640ca8cdc15302652df68cd8b7ca5ab1e5c3bc52d383f64b4633b85d6a59f19d420a52cd971216045c952cb88d64ae2964c17122514b1e1319110a58b0c6c37252c384c60e9a960c46b0ae14ace38292b2a57f10cc25852bd87f6104295dc3d124754ae633c80c109194ade8e68520900f201c41152b58bf2106c2f752b38c324a9e2f785f50c861a5c8e292a704414ac62fc85470e294abe3e98744a55b1a5c2f752ab83a607f2954c17123814a9e0e785d090630c5c1d983998e8a47fc1cc481f9062207a952c0bf01214a8e0998540a543091c110529f814e12d294ec83d10f54a6e33a840f0b9d4a664378898a52f0da41a552958146033a949c77310f94a46088928f82aa04ca946c5fd0e2d4a2e13183aca513094c31852778fb61dea92bc77b0fb60bca926c1fb069548ee1349110a463132c23384b0a4230c0c17f8090a41b11c42b851a5849208128d0c2510c59467618583090121461e0888132a30314f429d84f3026545962bf84ef0ae1455e12e839ea26716bc2e785d30d961bac124865f050e07f287ec2510c6112ce32884b2a1f30fdc21a48978a961c52446c0392461221e39f920c814f014c05347cd85c61f32442c73f21f12206022918090ff116c8ab48798e8243f243bc3c1226521d62d4927690e716a491d486d8ce64932434c67324ad219e01e921090bf1a0c8d2485d8cf24682429c3bd2339211e11a91648a4b14948c345bb8b4e16ea08fc03b023d17762d485dc83cf00f40f341e9807a07a20f2c03d03c9101e01f8406816300e405840b3807202ca05ac039016904c602681308193012c0644213809e084a10ac04f04290846027821083d700f40f54217809e085a210c0510841108e0288422883f014420f442780a2109a212c0510849177e2d485de908322344204781912e1e0241ec897108d20ae44b882a8fc7225c3f147c390be1f0a3dbc85f0f6d1e2e42f878a904b217c42947d990be1f6240cc85f1049205e42f8818901b21e440647c190f21f023ccc8790f31201e43c88168fd3201c3f447e1900e1f823e5c8070f9520c641e88308f5320f43d4485b90d2216a42bc86910cd210e440887e8fbf22043ef4829910220a2408c88110852016402881090ab201442b4839900a20e2413c805104d2076402881c907720ec42a47db90761f6a3e2c83b0f891ee641d87b88edf221c3b7480b910e202a400c8871001119644284648edb22143b647bd910a1ef2363c8770d8d207e43a86c68f0721cc363478190da1b1a320c85d0c81119640f846480e71e0c039477b8f0201ca3bcc77b00e51dc63bc8072802f1dc400b476f8ede005a943c1dd0b7d46ee33f85a9237516f62d385bc8b7f169c2df522d80aa48b291ec5b1247949ae266926aa3b719e48ed52558ce249528cdc73f2335483e2c4920ea353015c8d445e5848617928c9c2412325465e02b9196a38b16bc8e25195808646528eac05523a9442e39f910a874f1d041d3517f848245fa163c0a9058d460e1239182a2cf03cc8b3515184a64542110c0570441088e02b8222844b015c112422980ae08a221ac05908691d6e39e875a844f015c11341ff808a07fa882c057220915d639f85748ae71cfc2b943af8e820eba2bcc73f0af115c639f85708aef1cfc2bb41db8b6a076a1ffc5b307fd17de2d885f6826b015409a413980aa04e209bc055026d033e02980ce81870104061412580860492099c055026517462d785d08bab16bc2ea45f58b6217d22f9c5b10be517c62d885f08bdf16c42f741fd808a07f2102c045040908060228200840701141014413808e104a208c0470821105e0238416882b011c20a4419808e10621d4c74107510eae3a083aa875b1d041d645d38b5e174a2ebc5af0bad00960228024a48f19cc92351f98e7e47e28e1c0572385440e0239102a4df0f3c2be926e8edb1db400b528581c2039480340a7819e0294053865ea50701cc08f87970ef54a0621a85b307fa1b9293fc65704de09b4372927d89e213cc01a527ba0ca421c1af8f5ea4f3062c0c2809d018549de34285dea4eb014c02b82d6a4e719ac0f1827ea4e3016429e526f8d0e49b637b8750a4d71a3c23384b6a4d3157429e52679fc23b4c197900a804b01e40128200a4cb440441f52618b521a1c37f9260a4c70f1492f5261841e177a92fc689112949760a39190a4b70f2c10790728fbb19a42d3883f0fba16fc2858338a4b3)) (q (ReplayFast.packedGroup 6 0x4e3226cc04700ca3fd43c9901d1a8210dc8bc805907ee0244124938b08fe136420a4065a6f2406421d901b00ca37f421c9017090203cc9b88793203a21fc9d39379203210ec80d80651bfa10e480b848101e64dc43c9901d1a8210dc9d5805523de10643138402a75710dc3c9901d00ca37f49b89379203210e480b843b203612049d58d4108054eae39092bd0a894de60328dfd0f2640749d3852b0a66407c79c93ab01ce4de29d5cd4100ca37f49b8804105be454c12983eea75321343c153a780ca37f49b88793203a350421b87330ac94e9618f838ea7230c741c753898f7a084a9c2c0e726c54dc621b902122f21124222901b202e12049c440658f2640746a0843700ca40848bc8449088a406c80b83f708224dbc9b8938480cb01947ee80450f2640746a08437049a4e9480b93652746009c1fb939101214e960328fdd049a01143c9901d1a8210e422090192036454c0768e6b0e6610e480c8793203a350421b93710ac94e8e2e48414a743045c37253718f264074295853326e2407a9cfc1d304014e76126802f021a0d1c9cbc5c704014dbe26585608f1b17243194065a6de09e4032878d1d964e5c1298562a72701ac038843727254e5e0218d41086e454c048901900ae10e47f4901703964e5a3c6d36f00ca35043c681cb1fd2015c12391ef0a16405a3c6d36f00ca09e46a0878d065e4014129850b202e4e5c8f7478d80de01ac03881e50f721e743c6939b823e002c058539780d601c421b8053004e39ac20a80950b6e4e5a9c3c53302694dce9bd81e4a6df45e48108445202e0fdc224901b03ba1e4c80e8d41086e1054208867509b3174437384038b3615a2032c1dd0f2640746a0843700ca40848bc8449088a406c80b83f7082a104433a84e10ba21b9c2b44065a6de405c220901b01da39ac04a827900d64e54043936f202e110480d80ed1cd601940088439203209e4038843703ce16dc20185d90bd64e1c7f44403810e13643164065812a10e480c827900d601c405887890f1a1e143da87db0f2201940f381c903963fa42f5822305424dca032c439203201ac032806300e210dc2db84030eda07240e58fe90bd6088c31682a10d3e0bc29ccc50f0ac14dbe13c806b00e210dc9b7800d012a39ac076901b087640641fb9393882a16dc0f387b50f1202d29b7d36f0f2640746a08437082a10641fb9391a03210ec80d84e127194dbe04382790f2640740358071086e16dc9c980b10f121e3c3da882703ce072c7f4939109c2406c21d84bf20321a7c2f5936ea72710dc20883f720324e4c21d8e6b01da406a9cbc1e7272b1ed43c480b0a7270b7c05780c501f6135c9c8c793203a35049c7c437271b1ccc2b44793887a406402c8443202e111c80d844b20423504035849b1cd64e3424084cf1bfa47bc04a8247049a09447f48fdd1fea0aa413c93730f2602c29c6c43d2032110c80b938b886e4e261fb8410a70f01ac03882a9012a084c05887870f7d35066a0901d088e406c21e9019092e126c80f8e6b26e2350480e81510a0e3b2a9c2c49b1cd54dd608a81389a8301c421b815702c6057479c90051d9635049ba901b087611042249019202e408487c842f0bd617647f4835f082a16dc2e48fdd065e072c0f49383842a4e063de87b0a6ff4ddc2af537b8f721e729bac59b02ae3ce49ba8d4126f54df61af81cb042918862af862109d14dee399855ea6ef0fdc87c861908294dd68bc849726f51e4e3c38792a67b4cf40595155865e047c3cd878b0f6e02cc00681e89a8302142ac91550aba055c79c815d1d9603fc0b1900501164ddc80b8d4120364dd48bc852b26f7126c80f9379835e39aa9bac4cd0a1e01bc038843726ea18c431990190bb216dc2e48fdd065e047c3ca879b10261edc213801503d135062339377202e15740ab8f3900ee01fc04584371a7e350421d84492032408429385310a560fdc219901f0d8a45d431886e50d1e49ac32f80a503b200d408b81a51f514dde2ae808b086e111421c84412042406480d9375886613343185155886e4ddc9ba915520354dd621b843b08824dd480c5377886e40848bc844526eb10b42089016a6e702540645371835e3ce29b7c7330c611b162e284148d831b04362936d8e96446c1cb536b849208029b4c24b03fd4d9e0e581e9042a16dc2ec862ea3df011c8f740138efe01cc3d1881d0262004c20f53658b9210629b1c09b01854d8623392b8a6bf13bc29f535d90861c5a9adc78110f548e691c85baa6b3035c06a8ffaa6af038c06c8e64a6ab00ec01f803d1db5130e1178216897f12fc03584c29adf37346b785db1bb94d4e3368744a6a31bdc8e591b910e54d3e36b86e30a7d4d3612e82aea1f3113487c534b9086226a9a4c1cb03c94d1e14681fea68b054c09b5343834239aa9a0c3af064604e299fc4ed260d4cf63c5879aa6772ce463681e3150d4ce6377874ca66f044409a5335862a0d92999c6950e1a10cc2f7533188be18ca997c1e30b794cb61e691d6a6570c544385329879e1d32993c3cf264d44561d99114a64f1a243a753258e4e17ba991c6f110e14c8612f829aa63f097c16c531d84be197a98dc0db01694c66334866d151d49fe18d927f074d47d610791f48fd31fa4363524d8dd6493298bd27f07594afe26584670d2a4afa98ac67526271bac2e752b38dce) (ReplayFast.packedGroup 6 0x28432f54ed88b6055c2978560a74711649d154538482514aa75c087011e030c0168410a9d30fcc2ed8420a9cf025405854e582ae4cdaa71c04101de02429b1c48326c5538624a84a10cbd21fe22d887ea9bf12cc23384b12756537634e94a0a9b71bcc276871910f620ac29154d987f6105a252c4a5095a197aa6bc2b9058a197aa6ac0f308f6028406154d382020cbc08f54d1811602342f58630a92f08c4a4b478d88b21e322e3c5c706a5533e3bd87f306ed53363e28214a99710540188124a99300cc0178415011a0492a63c1112459531611b835d06ed44e60449138a98711c42bb54c1844652fe01580cea97b08b40e581e8a977094c12585d08007205c3bf8003083d44fe07c913ea97300fc221877ea96f335c2ed8ce2a96b145c68848418b7a210442454b381b62232a58c0a3236d52ae32b94aaa95f526c6a98d8b06623362a56c0d5199152ae14e93a7053552a63508d46a94f0cb40a3811ea92f0d6c1bb4c2188b615a260ec5b1183a308460fc5fb183d307630385fd18392d0e2d785b1167e2d0c3008b40a92b046c8db4dd9a92a372c2208dd8a47f525c91f8d5ea94b0cc49a446b98d7218a2a51c0e72943026c067549f808a010414e549d8efe1c4c3f8837ea91b025c05853a78b5e16d49b54c3f8b5e16c462393a7187d2d26a468b48a937526c66e832b19a9526e196832f1aad52666b3832d19ad525e11c82331aa1525622484451b89524e06d80e319554e6e3cb939aa923193432a84b0a8ff0d04a3847db8d421f6a622c45128fd310e2d785b1187631143038c42a91f337c2848db4a91b17ec5a6548b968217f45a354718b5e16d4a384c73a91631ac3038c72a91717f43008c6ca91316e46a154878da61b7c2a084970a7d52162d785b5049a0802a41c5af0b661052a40c83b0ef551fe2d885b30a5610d23edc2a90fb551f622a8412a8f70d7c678546d808651b2a3cc455082951de22a80f3090213a2a3acd530b72364293bd27705d951ce1a982d4a8e3092c100546f9136472a6e7cdcf1bb6145c686546d821602748db546b811a022c316546982de05ac01a54678d021bbc3a553018dd64c02403c41f100e1302a32c35328a619dc2e7538782ae4e1aa31c1570a6651862288564a8bf0fdc20a545da7ae04caa2dc797023d51669eb8138a8af16dc20a5455848a08928cac1512329514e0e781fca8a3090c12885f4a89f0c841369110a89b17dc95085eea897175c12685cea89319d420685d6a88f19e414e53258e0a4c9437254459c46415c13c909aa8870fbca20c71f0e561b92a1fc0e9252950f635a86af0cbd50ee2358574a37f1b8c8df54398cba09b41378884a86f1bec3a5527f8e1a49faa1ac02f040150ce9578748a86306b473450fb8dc615b487d83aea85f10cc99994270a8a17dc9168247005e0882a16c5870eb550ae44888570d4550a60428132a37f15e423b91bea84f10cc386853aa84b1df491754238cee0a6aa10c6070e2945ae2d8916aa83f226c4218714a21715fc88553f5a7ea16f2a0dc57f25810bc6058941b05e1507606e82ed0162506e3c387d4a8334fd438a54178e9618f41cb54158fbe210c438833509fe1c62a09c71710862192a08c70d0bdd503e95e841107ee14eaa06c24d0409502e18a8780a813186439d540784b60e5aa02c5f928070b7c3525401839e08828f8c4cb23e106d61e681b4a52f227444d8845108616f438b81dd252d4ffe36b834aa7d34fa444e53fd83f619dc14b53fb9082218a9aed35d11354fe630385bd27ea1c5a9fbc6070b754fd6420887ca7e70c7c090834ca7e319d4243848f0b9e03cc313862501214fbe18e834aa7db0a7c14d81ef04ca00d29f5c5fb0b754fa642b86a4a7cf1b5439d53e587661d12475d1b10e9123a647488eb25522b22943c401250d4f8e0b893e189de44a2980c677260149fe3a0927ea7bf044c08a93dca6df4dbc20853dd8e5a1c8437253db855608429ecc32f03c94f5e08a81130dc94f56233869d26394f4e133821f0d2e0b529e8c02f23354f3e9df8770a79b18b49878632892312443248488a7970c8413683aca793047c1bb87f30f394f1e2ed8212a78b19dc2e853c386c2176c10a53c18bb6084c212881d0f8d45a620a84110cea45a29dfc7bd04220a8406753bd8072037c3b853bb88b2125432f93b98b8211fc20945e78bce14c421a53b78c96197424653b582be03a48f746ab88ba13a435886ab0cbd4ece1a081248f4f1bac2eb44b9903a1e9a259c4b309714ec6028804d1f354ebe349875a8fb71dec3ed82f0a7134e243d853ad81f213a29d5c6430ca2123298ec67926394e9e2fd8c44a71710fc3be53798c92197414b537188f6120c32f517982a2406608481328f27094c22f87390c6513660a480ff0a2e04c2032c43700ca3fd426c80f9203610ec2209019202e0fdc208843700ca3fd426c80f92036110480b8449204210ec80c83f70f2603c46a0c46709191e4e2e0841489b301947fa8d41086e136480b84450872110481090192036094435d915300821e4c24c849b0926123c32591750cf217ac16e83108f27136480b8445204201947fa844120361aec3c9901d086e21fe2cd84e889b301947fa8d41008e136480d843b08924064810825122a5136602380651fea350421b84d904a2024421b8793203a009c6a084110996))) (q (q (ReplayFast.packedGroup 6 0x10942ec914920ca49ec2ed8253213945260458087011e45241669506a5c301340938013010e01b407e8031027e06347d98119022e042c776803b25c2425c071945b0efe1dc43d18813026206640cb95232136424473e9295059a12ac832927b212a094ca988424aa73072c10855318bb64272a8dc03f08821dfaa62c0230036057422d8090a73b1144048401380264e747f981091ebe042ca9c545b886e112421d909d212a35dc6bc8441088e424ca629098a73b004c0ac939d28b653faa62c6c50bce1b92a2dc10b1f6604247af80e92a754e76a2d9097002600bc21b94c52132117c2288457213a425484983f30242546c3c4880d273a101a392c7250e620432a62c01302123d7c0858fb3298a425429cc1a50a71531600981091ebe10dca2d9097005e145ca9e909308b24274a988813298a1092a9ec1091ebe145c21b83f32a7a54c63c2951aa8b7004c0ac945b2a1242642829092aa571e3ca93c8270981543ea8790948027004c99e9098aa4b20740395507a1220d7484354c58bb2176ca93539d8b6e16e41009040a2db125c255909701b239f2009d16d1fe6004c84a8451298a3d7c0ab94ff273a5492a62d52b21294e760738ff30956426c0cc8f5f02220602009d16d1fe6004c84b845b273a3d7c0ab94ff01da54929ced16d1fe6004c84b92e18332548c917d5072135004e9ce8013213a3bb401d806d22da3fcc071938b245d45b67768023003605848b692e0a73b3bb409d813d0292051c7af9099210e4e74a9b545b88b654fa9dacd771af211442999367276a15929cec0311aee35e422b936727ae1054375945aa6cf1c94aa2516d88ae54da009ceed0046004c8b6814502923fcc14f9098a2db004c9ce90411dda008c00d916d267a426422f829f1fe64d9c04880e72a494d9e011829f1fe6117c03680fd005e055c0b18f5f210e0cbc08f87950f361e743de87b70fe65314848936704420b34a925367a0ca49ec9b3533d8a0e3bb2358c45d0cee1ac4319516da73a4104776878b0e2201b407e9542a2ab0cbc1bf40139c2a3bb4009878b8a0e4262009d39d20823bb403680fd006235dc6bc845f0a16424c3628415082216dc009871127be1ce47af9087027a0cbc08f879b0f3a1e2c3db87f303d20dec006916d0165004e22f939d20823bb403680fd1aee35e4aa48f5f027a004c0b081631fe6421c06d915480273bb46bc8d7708be55247af813d273a41040148023003600bca7f85650ad2034493e84e1212e004c3728117274a3ecc8438097267a534a009c50f1dda3d7c09e804d273a00ec036802f0dae14c43868351212a0894a98843b24f6004aaa4c1572a8f4f5caa2c5350ac9550e39c9087065e047caa0c79d0fe60dfa14fc45f29c50a5614a864b053d54fe0b080f729fd54f6409841ea2db049c011801b005e0344048816302c2421c93d8ff306ba088406a916ca73b3bb49ce95378a16424a25cc1310972108a9cec031274501b60369087047e427411b904104624194115802f1aee35e4a9b939d0bd20892a9dc1a11cf954e60c68fb2a9c70584a715537806201b48438237208208fc84e93a32a6b424c2858eecaa671724317406d80da3d7c1f58ff3032e0f7c848553182c61ce41c7552daa5a39f2a97c5eb044954b60d08fb2aa5754ac2559524aa57066484d552988b21052a85ceed0216068c7d9544382c61ce422f85648a73068484d84ab1cf901b60898115045601b484381550a720e3c1f59442aa13008c00d84552439510e6bb8d7907be510a036c1091dda00c411b823f208242749d1909300da055ca96406d847e4274018823720824e8c84981091dda01b4a9645c79026108c287813680db00c411b9041047e42746bb8d79045600bc1189065044a17a49eb85c72746424c374845f00da1592a2dc38f0e4a4ed639893d680db08ac0178d771af2143c03690870a720e3c38393d70e5e1b9c84e820104724102036c1091dda01c4036822b01fa00bc6bb8d79046208dc11f90652082427411285eb0bd2176484a93d707e6171c211832728b6205229cc1552a1204546bb8d790a724194116904106761c3409b453982223ecc115802f044214e47f99523032245b6a858e7c8a7308ac0848539213a3bb4011801b229e54ac07493b522da54a2a96c509213154ae0888fb3034e39f229cc1111f6604546bb8d79047208fc8209087067614e41f58ff2aa1308ac0179509213a08cca93550982123bb41158d771af254249eb86eb0dd254ac317550982123bb40888fb3022608ac011801b0d920d340aa952b012214e40e18ff28a7305540c995090a72426aa95c45f08b254a684c85092125549e1129064aa4b39f4a91c195031e3d7c0888fb2aa430fdc2268410aa3f115c2b0551d82f63ecaa8dc17f02f238547d980df2a33025c059458b8e16162c5be55178876107aa8ac2530121544e1f29090aa2305fc70a550f893639f2a86c6490975542e1669090aa13063409b8f5eaa0f127c73e55058f5606f2a81c109026954061269152a71701449c554ff8036008c04854fd83a60c921a1c0190042024219dc34306761b92a7dc43b09814e6e3c3939aa9f30fe4209484990de21242f054f78e0e1c1421a54f586760802a79c2530c5d0cf6092833d068a1b92a78d0f929df1a542f840a187ee104429890f90e0a132c2af409f813e) (ReplayFast.packedGroup 6 0x1edc01a879b01fa047a9b3c43728be16dc2248f87088e3e0c2e68f4900de01aca2190f91ede17ac1978f53297a1ecca8240a580b212b432f81d9014a00d216dc3f7086e33fc67e93ab05b54cf618e80348b9b0fdc2e68f8108924e8c7c345cd87ee4e8c7c3844b1f06125c7c284370142517c2e68059008e33fc67e8499093645a472481d126ce00d4054933ca6cf33fc67e914f267b06a479352e1815200d2967c68f08ce19c432f521d82a64872962c741258945be945916f242705b40b491b685b7484c20842d385b6194c169522f8d060aba909d3b722d1479e18d9126836b15f40da509d83e2076a84ad2cf09191226244848d0cea517a849c66327d5419627785870ae106d699681b51f671ea444f4e15860a484a6bcc66527c92c968f38f188f17097443b4127906e154a08bc4b321f254842338695096d0456208952107f212c2036c3f722d1005607194248027004c00a850f022e3d7c0458136802b045484e801500da425208ac1152132045c7af8109267904562fc8015212a045c7af81091dda004c045808f006235dc6bc93b50a66421c2b2843529ee1a549eb85f122061b9c3748241212641042dc832f164901b608b8f5f02123bb4036878a81331204061406d822e3d7c08981151aee35e49ee9462802b045c7af8113022a004c045808f006235dc6bc8015087a10e421f9099212642749ee86c52a8d005608b8f5f02123bb40938013013241941209041048a421c0888fb329a6045c7af81091dda01b4093879b0f3a1fcc3db87951026004c04c9065048a421c1209041065e091c84e8425083e00540f485398bfa0dfa04cc127022e3d7c0848eed0026022c043806d01fa00a404c8e7d019e0a8470a9087245e14e4820824d213a176c21288151036204c3cb87c51066047c10b836d026e14bc2a990988a73026473e8013245e127c84b8e15210e049c08b8f5f02123bb404780fd00620cbc08f87950f36204c3db8539297a515c849522f9c2a421c09381171ebe042477681111f66004c917824d2082534c009922f049a41040e581171ebe04247768e15210e0cbc04c8e7d010e00a4067869d0542106c047806d006235dc6bc87950f36204c3de87b7083e0844a5e83f306b616dc849909108260b2c23393bb096148be70a9087013239f400980870052033c34e82a100da42742ed842510361f1410b835b21220b2c08b8f5f02123bb4009808f006235dc6bc91692a6d385604c8e7d0052004c04380cf054201b41258253208242740e593c08e63064c7d94099822e3d7c0888fb300a2049c0848eed007601b404c8015083e204c3b880d501b23fcc84b850721321674a7681a9213502660288127022e3d7c0848eed007604447d9801300da0264212841f0bb60fcc84e9093049a094c8209087065e1cc43bf879b29a51cc609381171ebe04247768013010e01b407e802901b2034c84b8e150902030c08f827326e5026608b8f5f02223ecc04c8051024e0424776803b0026023c03680fd00622054409876f0ee20fcc06c80d32126425c70a872589021042093c1171ebe042477681111f66004c0458087011e01b40148d771af201bc0a481472132421c12293b526ce092c1299065212a4f5c820909d03961cc42b2850f0a5e426c09381a91cf9049e06782a12781045e009808b011e35dc6bc81170a1e049c09e814102863bb484390990e4a1592093c1170026023c287808b024e42642b2871d245e426c08b850f024e426497081a51f654e86a408614a45f045c287922f024e426425592e12a5948be08b850f0026023c04581272132425428d922f21354b86009808f011615946bb8d790e52453a917c5910ac145b6a778434a29f04649d04127822e013403685170a2a425484d916d0956125c73e9097088e049c7d9810b1dda00ec3be87892a4654c47f947a3812a453a093c1170a2a426c28b9095095654ea08bc117024e3bb40858fb30342069491741278f164b847f995130f46421c0a092e11fe6045c2ce80130116023c036835d024e1e943f9837d0e2215a293dc7070ad1453e06980b28f474b847f9914f00260914832824b2082072c129909d022e01b41b081270f4a1f149e193db2a1d049e07e8131027a542a08bd2e11fe6425c08b813d02823bb4843810b1f66068c8a74117822e3bb43d1812721254526145865e824f042c7d98013010e023c01480311aee35e40d081a5034639f484d9091019e12bc09347a3a292045c776810b1f66013403680fd007e546c3d1927b0261452608b8eed25c23fcc06f95108a730fcca8b411780760134009806d0062045c3db85392a361dfc8498449213a091c126825320ca410484381cb065e07a42db95288a734b847f980df1c2a547408b88170f86036473e806b0026021c0368029034614e40679091212a0a8416691492a2e419400a8210822f4b847f98013010e023c01480311aee35e43d1811701be036470a8e7d019e05ec34e8fb30a16068c8499091024f0b2c8b4411781fa04c401d927b1f66046408b8126a4f70134009808700da00a40d085391cfa4254067843b2a4a4522093c0fd0262047401d92e11fe60134093806d0062046ca2d877d0ee21e24409927b1cfa54c60bd8e15012a02ca93dd2e11fe6049c00980870052033c8a490950956426c0d89091059a453c93d5149824e)) (q (ReplayFast.packedGroup 6 0x50142f855438cd216f2a9fd53d28d215cc2ba84f708ee00d2a9ec4f508ea15c2a9dc46b018219e42475537806a0164a2b553383de076aa98c6df0cbd54be18d928aa28713848a1552d82420612a5cd52d0dc615c29bcc34926f20a540be857685674fa4a3382e505ce2274a5c87d1009e012c159552d8aea15c436784f5069607bca3452018e8a47fc90054b9a8ce227442293f71136210c9f486070dde547438a814f29721fc48b055238d1e160425b551d8c0e546e9ae9466a7d31a0433194670c0e4fa2a89c5fd24c14f6e27388890c7a4f6aa88c25f0ce6197aa87c4cb26c1542e3a287d326594c9e88b87d3264d506e30394f6a82713bca0d536b8cf2511c9b5829aa697504c35248418cc617ec4209502a55f0f2ca7b934b28cd49ce1db825905c6445c93987cb8f96224a273d2af0e95139627284e6aa0b4f948ff9114aa0717ec9305407862e0ec4a0354f786da1bd438b48498b5221229f8c6e727e14c5e3a093168157196405553eb8cca4faa036c44d00d90cf60ad833ca64b16c4992400380a2000a9b7c44f26dd4f260a393c8a60f1c04983528180b24a02898c6fb22614d960a79364a9b71bbca1946c18a96536a31dc63b0d814cfe380933e8f9b1a0c3e6488184822202a2dc31928b5515e3499456a86f1a04a1b521d80aa4872a69c14729a553a622294e8a9cf0364a7354a5845a52929e3c233278d4f6611b93d8a6ef11649bb52d78b2a4b5a946c6f125194e4e0ab9392a71b09349c6429f849a0a7a16dc45d05b54e5e1269396a6c7039c9b154f5849653d2a76c1512a0553762c794ec8f1b09343c654bb848e54ba9a4c22d26914fde33193f6a9571914a5553b382b64eca9a3c249268d4d6606c9358a6af03949ab4a658cca299298cc665263121d637b887490e71bdc439452587f61492a40c0e729b950061209400a8bf1134a2f546388ae520a9d7c709275d4b4e37592d2a327073c8c9517f808a45fa898c3c12262467aa2dc25b07820e5aa2bc709289902ae8a780ab02ed3a360ca81991d194cf618f933ca7df46f4903816907594fae9579436a63b4c7423e8298a41303042d7846b110e123c32f816b02de103490453dd82ce221a9edd135072d188e311929aa6db1bac0fd885d289209941308035063e04841a846358c6a18e49b653c388be15a290bc24f242d4f0634b85f2a777104c01680c2a77309240fe53b588ba1aec9d2c2510c654e4e29a8134a71f116c2b2538d88b254ca9bfc69d019d4dce34e9294a6cb1c4c1be53138e1a17d2881c04d02861df27cfc1fd262607fa7bec2330b723ad60e581e69beb1b9c2e84cff8aae14f2362c69d0969188622c9364853f172410040a181d64a52037c06f1efa110c7c184411f02166c050806f1efa110c7c184370ad201bc7be84411f02110c7c181611e6e10e414f8f7e814301bc7be84451f0e110c3998f8280df10dc0378f7f08763e0421f8f87087a3e0c0508f3702c216749c640a180de3dfc21d8f8101423c9c0c9818f1f0a127c72440a180de3dfc21d8f81087a3e0c2cd80a08b9b07fc01993a28a4f190c329829682331f643d740a180de3dfc21f8f8708763e0421e8f83086e02842e4824d0a4d02860378f7f087e3e1c21d8f81087a3e0c21b80a1083204645ff45c58e0e151208cc119224644e208cd1230c4102860378f7f087e3e1c21d8f81087a3e0c21b80a10232022c293c6b70e6618ca08cc06f1efe10fc7c3843d271e3e0a050c06f1efe10ec7c08481087e3e1c21e8f83086e171405086e302321734293818a8b9b057409285690e720d2a293c161271902860378f7f087e3e1c21d8f81090210f47c184370a4e1c8405085688a4f01bc7bf843f1f0e171421d8f81090210f47c1843719fe33f48a786e50a4e10340378f7f08763e0421e8f83008e10dc67f8cfd0b9a12748b49123015207642b0807700691736206806f1efe10ec7c0843719fe33f424e916901520e940bb45278a8a1584050c15d26fd01be21b8cff19fa0fdc2e6806f0822517c240847908fe37d49b98f270d8a3ad42838f830142132c2938f9f0ba2440c2b4937f82c2062a7cfc3f700b2011c24c85c50cbe1b948a78f9e8a4f517c367852726fe17429b9d37300dd02660798098a7231204a905373892e126c7c281a91c9144fe128913ea6cf02ac054865ea5c3124c32f46c5886e0fdc0378cfd19fe17343628f8308963e1c9dc849902163d2402c804708f2197c05480350392098413385e71ebe09e41fb85cd27263d22362c10b07ee0164023815d0822517c050936f024a11e423f85270dd61b9424c831d25c2197a2f3c0f904a21aec18845e381ee13a216dc6bb21f90a7e24b849b016f3e140ce8e4880df548416d848507ee10dc7c084471f0611247c386c50bce173402c804719fe33f4a2f806f1d6a05740868125017e02ec8f7803529764fba037c43728be0b6c7c084471f0611247c3805900de3cdc0b0829f0c4e02962cf856880df10dca2f8f81088e3e0c1fb82db090a11f42248f870d8a179c2e68f4900b2011c67f8cfd26ce149c29586e500de0cbc7b794bb0e72058c9c893a522a602dc01a406f9f0a16dc7c084491f0e01bc03885e3014a52f40f48f530392471411240a580de33fc67e87b70f36047c0ce80fd014a39222f1c05919fe33f42f585e31ea6027c32f94bd03b2) (q (ReplayFast.packedGroup 6 0x5a9eaae96a5881a0ffab51c55106ea1c62b50c16f08ee15e2958d3332562509ab4fc67305354f6e32991d88bc31a142f05263876a096c3369262a50f4a1c43652b5878e0ecc18b863527b64f92346c68d24111476379854b09da20bc421851d256a225ab4ecb232d262b4ab4dc4ed0a961bcc6d58870ad33210c3788601264613ec38a51d38c0257a48e986a4ad2f0ed49a952e9862e4ba49f2554f830a062c04e8176aa9b07f4aa6954ead2b2f2456b8b2d2d270f0ca82569184860c42b47c6cd0b5e45fc1a5568d82e24a2ab45c89b23ad5a260769294ad0f096c9005685a3fe4852b41c9ed13d200d2b40c65d0aed59fe0b8911eacfb01140218350acf716245be542d8e1650b2b3cc4330e1a1a54a2656779fea3d840ca8e7eaceb1a2427356738dae1d6ab38d5f5111d59be30b9332acdb15f4613566b95ae119cb2d5669841e1782b33cae50c0e2b8ab32c6890e9558fe8fc963f0aed598e8809466acc326ac4d692a9184d597e340866509cd597630393f70a0a1c52a0bc7fb282d1b1e31d86c710e21ffca0bc89b282d18ee31f863aacb71a448f055118d225442b2cc4570ad1595e0608186acab02fc24656538ce2594602380410915577629f853d0db61b7c27984f100b257729b3d36702ed1a6e39e869b23c1593e0b892faac9b11ac832564b8e7a1a6c8ae5649a82a223ab23c91924122cd2b22ca45128e25149048b8eac8758f42c495b124d55906235912923f258fe27a84f72bbb577432f563d8ce213346a0448b899a119c245563b85fa097c8ec5361899a4d82b1cc31b04c645bc42e81ef27dd58de22a8418ac6b059c0c25633aaba513273dc1951cf558c614e848eac5f0f5c91d540b8dea502ab16c6930bdd58ae379935b112d58a622b8418ac4f011c02285d6ac4b1a942fc9332ac4713dc894530589da4c12b10c46b0919587e44788432ac55726ae48890ac3b1c5428285baa64716a499147e18fc2224aad5c48d2b56123ab0dc5af2355586699e86e4ac2f165495c561589da571ab09c4710ae9584625e85a2ac1f1a84874535f8e0e4d7ab06c21f2a89582e2dc8406830701040218182ac1301b4258544b8dce512a9f3c6cf27cd581e34e84b6ac0b17e420085ceac071124260548fa91e36eab00c42f2bff1c142f742b1809e012c15855fd8da21b5c39d55fb8cea37d2aedc4ed2bb557e638a84fd27ed57de02b80590bed561e33f9586abeb1bd418a9414abe705c4a9755f1841e217a2efc67f0c021bc42ef55ef82e2442aaf6caa326022b62af5c823101a101aaf4c6010de21c5a98bc6eb262d579ea9d92b92bcb165426d953d0829571e2d495c6abc71f1400b55e182ce577e23885810ae94946018803324a1577613582670069576e3808870abb311dc23a933d006a07bc1a555cf88d6573a311c6eb0c45575e06093b723b122064408348abab13bc37255d380661034a2555d18d3a11c42c0953f04ce54c28fbc69d23ed573e26585812b9b1a7425848978de6225aae5c08d011618caae4c7c905051aa630387151106211442b93f70d52100425e8486a7f74fdc9fd86a2ab8f1bf443852f78fa2215c15686a5040e4bdaadfc0c1217a56faa99c31d2a65571634987090be1570e0858124ab83115c20850bd8382048caca4effa17a3bfaadfc6790ca64eaca23949f03ea450aaded0371cea06bc7a2553384c254ca14ec6490cba0a72ac2c4672b0956ee2008490a63b097c1fc867904be16bc96981fb26390fe62d7867725a60fe4ad455b984ce087c0ed55b78922113424455b5808a010414a55b382ee042c0c555b1817e02ec06755a78f4e569c2e855af833a39faad6c3fb2b4d4c163799304aae34cf4ab855ab89b61052ad4d2d32602569e22c8410ab4b00c40bb515b8ce2456a995c6f52655568e07880c2ab433ffc7d181a51e65567e0f7829c9e7705f41a082949cdb39b40d78f3aab3b3d040d78e70ab37141c81955999cd23cdc0d79012a17b141c28590bc816f02dc0cc81951d29565e74695969e0707d41a44eff9dfe14147815597a0163cd40d78e669d1b3a347bb819d1c8d5656060818aab273ab476981af1c6556467008de3035e37baac7c18d1ee156360ce8e44ab1717c4103885eab13083c94e55878c021a92ac2c4cb096d560e84681991eb9560613483aaa87350e48df83ac8e631cc484d51258dd6449278bc50b1e2d55fe23e84850cbd55f642b86a6aaf71c1c29f53f98cc64fe23f1c3650fc621eaabcc6630c0e4fdcabbd3fb0d4955d6947813302460d321fcc3f90cbd42b63218651090d3bee77d850b0a0e42b48588457082955ce34186a4aae307cc1a5556f8c3255b638285f0aad7062c0789278a24b19d42e791250ba155a61fc8410aacf111cab2d52700e5427e3738619256617442ea844d07ee19d42084eef9dde141c84f55638de6152c38c53a188924e82ab0c15d0249557e3039554aabb01642188034aab709141115559897a124241ec83d10c1555e34e82d4a53f194c32b865d253d54c6a988570aaab1804640540d8d2e087c0ed940d0be144ae895865d0ae9554e8c59551a45a1512aa7c6310ba15536a25808f08b207f42e8529d8de219fc30085df253a1c5aaa5c66705055526248848d008e46f2892c1f32249512e2eb944b03f94ffe36493feaa8f211442b85bd04ee1a92aa2c69705aa) (ReplayFast.packedGroup 6 0x4b4b2792fb281e50b418d8169074e09bc32e864b2616513c37a967d137a29dc6288ad70cca00d489282e30d0610342fc934b06d2123c0be834c8d5304b4b27942d17fe04b41d3865d0c964c2c354546f849e4612354c6f518a21aa456b542d8ec21e62a0bc059253d503e09683a726161e6437a86eb0ec22b5c5ff8c510cba192c354c68314ee313498c82e32af21414354540b810a0c42979d5212d82503a971c30d23b54a1e97686752ba64a1cb1386972bee00d2953c42d07fd05ce191817307514a1e33a96272a9a574c03c8034a44f0db4afa47998e221dac37a812d0e82489c2af87990b5e19bc92d8c55184e152c9438b2d06da558c43d9101247659ac5ff47998e22157c096925b18aa313461387990b4e152c9438b2d06da502c43d9562a50f309c98592fb15ae47541e592f2a4b704b40b8922b87521b8c9535227825a1c443b59227250e31549158bfea4770f2cb32522b937626f433785af289e59bc91592e3165948ae62789bb137a1bd43a0836d062a48ec903965b15ae0f2c10791cb24560d8a91dcc4f289e4b1c91d8a7715ae08a41db925aa5c719bc97d83a702da05a432e8035224a103435b8486a50f59fc0965227825a1c443b59227025a59fc943867117fd4a1e096831b06261bd46268b2d0b4e0db49438669189e17f4946888310fa211443785010b754a1e096944f250e2ffa953c1712d020eaa943c6d70d1657dc19186e30dc21d0496489bb240e596c32f944d04de5572913d44f0dea48ec88883a90ca609bc0b8816918aa26ec6268ad7079a1a243a5889d109a544c627870d2c65483e17c9644a4170db4ac451d78b9e548495350e185c6589231dc36d07820c6437794170c7657d283fc3c1063215c42bb857b02ce5b143a64dbbad66519a6dcc20f0ff648a41b1479989da309a3a8c89b0ea1148e2be933e825b04b43cc8523170604b41df87988a47483c6dc87111b76157c1e08c390ed60f041de8ae9060a148c6bfd69715164bb460945238d3e152c27683c113d6279c1de83190dea224444787c9105e210c4389563112e169c31f86371afe0d741b8836f06da17e46388523167a4c04337843f0dd62a2c92b85d1076a03740ee82849b7750b41df8db9878e2e5a3ccc799241e2f22542c3cd16b11e665ac812d079a2f72356c2672c1912fe3fd8852825b5b2c9078711150a157c3568bbd0a9636ec6dc84ed16b21bd4b65873f0ed62f74238868f097e295433995110cbe2afc13086890e96226c42196c72656558c096835725c512fe388876b0d5a2d64542855f177a2f74347854b1b7213b437a9307025a2f5c8e5889b10865b1c5d79563112e19c426683570bf241fc91386be825b1ab45ac8711150a157c5de8bdd0ed6152cb658baf097e03f409681391f1912fe238869f0a962d6437a896f12e21cfc33884cd22d6121c8708401097e208c3cc920b1136475c3a5857b0d1254fc1338abea417152c276882910861434ab18371023d4816388876b26c22eba542d1232d9522861db84e68ffb13ec43846c382ce44a2356c7112d96483c3b586c3250e1ab434585b128321bd439f91230abe22843fe936117e613b42a586c71b720ecc438962b0f022c74447889b0bf220fc3a593010d12599c23896aa8ffb27b460992ed0ff92286388855f0dea1cfc5458a6d14c613b42a5915b1b72095c43887fb11360e7c90281670af650ea3fec30d2b6a19cc345873f018254ec965920910da517c35b94010be51ab6a0c912311420c34ada87fd13ba303497691d924161ab23feca8518262fcc8e584ed0ff92a1618692ed23b21ab4132826109d613dc27a932328de5a0a450ca8b150a5b3453691cb09d61ff6ae3889a8d5b56d4339873f25964b0489491d90d5a15ec0b38257073e1ff43ff884d114248144f68c7715d24824a898c70ad9b1cfc54588c9118e2a145318685239644a444c816702de05ac88c887710a646dc12b8a230d22456ab22c25f27f94a1e361871128322914907876b26c22da2361c3190e22483c5cb876b06320c5c5808947128a1b0c39f8b692d9a2e442d8868b22b64a1c3a6874b0af61a24a9f826715614a1e338873f113a226442287732d2e2914b22953b018219a494356cd928e25148e5889d113221143b99697148a03049b6886d171e07742fe9542ad971c445c196cd0ed65b2c5e4941914ee4d845ff56cd97061d84b6586f51792314433296cd165a0db41d993e52ce3366cb3856cdad9a3142afcc6072bf15b36a0c8a77137626f45ff96cd26da1e0c62696d189f65b3e28093f6a833096c1da969723fe0e5a9fbc60728324fda3c1c665137626f43c1887110de2114447887d2d2e29dc9b68c4d0c0e5872b66c9bb137a169c6cd8c4d076a4db453b56cb86322f22b64c32307515b1e276854b1b7221c2b62d11b073d5b0e3868433284e5b06a638544ad7f083c2ef435586aa558a983d1172816222240fc3190a9613b437a83bf260e36e440f56bd8c021772b5dc6ef23d158ae276962aad730f3c3a55265a4ca16fab5bc3c7280d58162a584ed1052210c2869605112d5ad654192ed15c55ace30385a70dde227444d8845108657e4438542da85a194483256b1833a3a42b57c3b515155ab6329829aaccf2afc5658ae32d2e19a4511953b018210042df85bb03ba21b4b3356abaa221daab54c57d15a5))))) (q (q (q (ReplayFast.packedGroup 6 0x53dcb5191170e3218443078a5109f603049958ca3296634f291dc7692826467c91d94671136210c417889d10ae1f44422868128261bd4291896312ce1994b2e8bbf0cea1bac9b68a5104b20b8c91786a50d4e03142fc84bd0b9e160408b523b8aea1da4a09919f28ce226c421889d10ae2114340846b038e1cfc37a896312ce2aec33291d32cba2f045df85b10d2e19d432f964104ce54fca34859523d31034243519f8aea2f0a613d2ed07b104b600f8b83003e04b41dd8c2707aa2ac41e98b590ec22c14332950516021d5c1f183df128e2514388919f0abe2ddc2a591e9148a2da4905c46b297147a61da82e32131467e00f812d0eae2da4884c4ef2581309e00f8b83003e251c4a292a9003e1c443b5812d16d2251c9054ad386da4cd23f1c8430b4e1f8a4ddc319076a4bc4b4d87fa910b18d42734879911218f489a919e8fc757e4438428184b20b8c14047998d2e5042311c67522d5007e3118bff10f2007a311c12d003e0f4c31183d10dea0eec3cc89bb137a315456b8c51286e473444e889b108a213441788432d7e148c6278c270e1a597462686750fc6221459683b714ee476c06083e1030d221618d93168fc71d041d1916a8f33007c09683d107a61bd40b892c927c64f2c37184f709ea1f8c0ba96832476226c3cc966090f326444c792a88c47007c09683d107a61bd41dd83df07ca221456992e30ce221e44dd89bd189a315456b8a770d1219b427383b7165a0c6c31186eb27e60d341a5812303f207cc04891bd09c6595243cc6710e8205c4235965310f2061c8e084cd017e505a442c12d07ca007c4428ad397fe2b4c1938171030606148e08d7f804650b2569cad306362c72442c01f025a0f441e986f507764b8c44283271afe315456b8a770cd20edcb3a4d7f82e24b2427b9653030a50b48e04ad3ad1a05d40b88183030e470403a80c2910b007c09683d3110a27b44f492a918a92216338801f25c6169c09683d10e821bd41dd87e32476227444d884d105e544c291966127c626ec5968a77189e19a488485b10d161c34231865f04de09b41d1952d2c651f8e47b88f525522b5a3c1c3b31549128e39f84710b0a447c8fb82cb04ce44dc2169468803f1f8c4428319025a128c1ea801f0dea3144332969517fe04b41dd941914ee26f44dd936d189a169cb688782910b007c5e447e38ec2128a3ccc82f0a45128e3cc801f025a128c1ec4799803e04b41dd8bc90632506453b46418fc6558a2c3c16710a515d6291857d105e5a2a00fcd7f025a1c443cc928707aa4c7418c8575003e303c3328587110a4c040fd95a925a6116401984f507ee515c94490fd26f1161e60585a70c0e58ac5f9401f89de1c2c2c396a1181e1994320801f110b2c743acc36d07664f94900888f0c7e57d200fc4ef260256a49698459003e009c019847525e62212320cacb18161a0c12e86650b0e13bc2d390650ae6118c0b386410ffe214a2bac12d07aa1d64332871108d641942af953b0802011c33c812d07aa1cfc37a85752d3a152c09793f723d20b7c8ec82570ca648041d996468aeb1c4423590650abe54ec2008047257212f4060812d07aa1bd456984ed0a9604bc9fb91e90aea0b7c996829503f62b8a569c9ad15a64db43418c330c0e4fea3acc71108d641942af953b008e19e437a812d15ca278461a84ed0a9604bc996943b0eb2221a98ed2870f3235fc5ec8baf12de25c439f86f5025a1c44235953b0cf24194200855f177a152c09793f723d22f5416f92b5a7b64822943c7991afe04b41ec92ed05f2304c0968baf07b2097c18c92b527fa303c09683bb286e5acc60551cd8d024faa3ccc12d077635fc37a87112246157c8e6928707aa4c7418c9419144629b4276854b025e4cb43cc857588d61d5c2ba532d8632059c8ea88531a1244ea98ec12d077635fc8e6928707aa1c442af8a55177a2afc5ec854b025e0b8c8f48798a4b704e48ea9622a3d30f8c3ab8f6923aa50ea8e6c6f5025a0eec8f48319283229b48e68a86a3d31bd45de8bd9239b148c2be91cd23d1491e3039546a40b098414f4d7f8ec2496c1868673248e04b41ec825f2c760a5c0ee920506324ad46bf8b3d111e0db41d987df06654ad637a92b48c770ecc31d52b5a56a2c7292dc12d07761e6409683bb24b64c74905d65324160f62923d247265a4d843b08c12a65b491c09683bb0ec24a1a98ec3d52c854a1e5ee86a91515491e096874707b20c14096874707b21a4439f86f5250e097c98e86732c76491c14b927518162ebc0ee81ef0b4e19a418c953f0af64cb444e889b108a21c428085bea50f04b43a383d907761e64338925b2ca2482e33886910e7e482cb20525b92e21aa4464520b82de05ac338846b0d221cfc8db915b0596099ca3484cd090e0fdc3624799975e298c354c319283104b6096925b1705128e9768bfe825b1e6409686a9258e1b5c5be812d0f32513c35492c3258e1b84191910d0ec2503c0b692870946482aa16c0770249482e6278b2d15ae482c62844a38d26515c251842f235e263ca9b52878d524bb4a078bfe8d53503c5ff9287281e1aa45968a7715ae0db488b83b7079259c2943d40f285a1aa4096944f0f321c44b1791e30da21b5c191816d250e314437a8a77165a31341b681e327f1503e096879902e20ea436b967a8d5304b4b278bff0d52) (ReplayFast.packedGroup 6 0x1bac4d189a52a7a54fcad4831d03e629a41a5969706d2587a3fbc1ed263a441c4db854b038e1da437a831908d625f42bd85910b2a1fdc95c89b9275226ec54988e114e126eeb4b83b52d36223a4dcc1ed13762a6a4bed107263a11ac0f689b70a961da437a8319258250ec36786e309ee05bcb3e89b927520efca0c8a750b364ae454988e1224a510c4be4a75838e477252fd6972526225a4dcd2c10d9e1b8cb3e943b02de13dc36f846b06322864a9f83bf28322a6cadf867904c245da4dbc319136e26e45fe846b077e506452f8a7494e329c440f5107803e07b498e8c310a964f7437a83190ed2071c6048c6713a627449d48665265a317431f93070dd64db433a888f11122a04b029135076a0474b1a9106a80b1624906534d831e4d325a0c6010bfa2d029fdc76902594f8e1df839ea7bb13b4618531da2464c7295ad5b50e7e4ad29edc6170ba54f2e1de8aa6a63b4cd498e53a9ad9e4a929b0c0c105294d6e39e870b0dca15148c5815728b94cd63b1812ca63b007c3b4931783da319c33289d313a24c742d38c5d18124c1c4449135262d483e90783d8a63b07b4633866513a6274437a831918124cb427d850127ee3174983888f1112210c89a871906da2ccc978931ca60f274c4e893e52d2e4c1a996cc090cca274c4e8886f0f0221f441f88892cba4f94b4b930718b94c769b68a80a62f4bc43ac930795024db4599524f8632493a979d13507394b8e2c191dca57f2d3c5a292a58b4e4d6ca10528784ba0e5a43cc70d10f1498610389a888270fdc209525b8d1e12d291dc6810d4547de39f85b10d2e45728f4c49d0cbd474e233848ea33f056409250e18e7e47da19bc1e7066d41fe980940527f93c0eb1a878a9a7b194c9ee878a83db0e440f64d098cba0b5a680c1cb271207a243cc4330a8918d618c83c10c6a1d1443c888497f301fc091956a97eb097c16b4b19894e197a4d4c70d0d2e17c24d3c087010a0e3a45fc287051e197a416c1791e060242356c341031518ee08595608c3716a49d492608b0f543c60041ed8e8e04b43b481ed06320f04416861b0d5a519c31d85868d5b15d4616463b87820c646dd94190aea269c4d48c2914d64db45f8461b8ed2186c356863b165d1ab61e0831928ce161e44c9119283218ec5188b1b038e4bb406085871545186e45f81c70782519c44d83192d3250646dd86ad180229844c68c0325a656a4980802d0062186c0bb954f030e048c05e91ee8d5b071c1e0946711360c6433288992232210c44e88571b761a0419386f50b061ab42fc8b1925da0304af685878b0e061a58cc3c128ce226c18c96992832148c53d4a6f82ce1e2a45fc76906320f04a0c8a7d2a1e3012416c74703da04b43b49123117e20b41e094670c760c64a0c889b0d021bd40968575145e2c645378b278b2a4b2a416c3c10c7620b245fc12d0e8e22fc0f64a6f863229ba538c3df12f9297e9b695e6917f448c18c83c1283215d43b486f514e21a043328dbb28ce227444d885714be22fc537d2c1287613ac0b388710c7e21da45fc1c70b2a1fdc45f4a5f8d02297c5fa95a9260213d423a85f920fe1a9412b82df27f922fe23592b914de22fc33a897d090e12341c18381081e4a92538c319078250644d889b314e22c9ca9f81ef04c221745fc4b2786320f04a0c8a710b2a4b2c5fc478b8d121e2a291c583257d07b60f6852317a62eec2bac3cd0ae9148e0f68523079a2f4a291c1ed025a2f4c3b48bcf28ce22643b9889b1086227442b88450d021bd4b2e8bcb175a19944218523161a445ca878a528a4719d44b4896b038e1bd437585830a460f7c1ec93f32a9e048c09986ad0bf218048928bcd08da260438686970b365772356c7150d46151cb0845238b0625ac4b4936d14a6071c2918bcd0d5a438455e46ad8e1a1bac33a81c70d5a2c9c014826b1302553caa284db09c2048c8e28090964f49f459381212d860612593d27d237a5a9c01a4981817611b424649678cea46f48f4803483db04b436081ec8c831bd41b683150c8125961319422905b15d459346c182e2577a291c67f23a50d56300887283db04b429181ed079a2ee20f6c7690dea504c92d83cd17da25fc4c18bc70a960f24563835528764b04a9f86cf0dc61b041b4836d03da2c5a360d413178e04bc360841b2b9d0d56097854b09da1bd42bd8591267e3424416882b10de21ec1aa4523825a25945dc87690a4525964b283df025a1da437a941307b24bb44b38bed12fe260c5e38a5d09da152c2c0943b258254fc36786e303da2c5c1b683b71b124c1a0f6c98312fe0d341a5817d024607cc0f68be5228656ec9fb4967a826467c2ba94671136210c44e8857108a1a04a09846b0dea258c4b38a51239a19941db965d16162efc37593f312fa12f42ca86a3287617e40b7912492fb1bac9f98675091a121c05d840d2ae200d24b2c12d038e1da44b28bed1772260c4bf812d28262f1c2a5812f24b63e3479c85910b3650eca9f8f8f1f1606740718e4b12fa4b2c0508ac714ba0b8c7b0497d825a504c5e3812f24b634042a58f8d130625fc4c0897d0e7e1c4413395d12b9e1a7433a841b00da51845f286c11f1204ec1b78ca3880a50924b2c76912ca148e5da9467113620bc2919123175525960e387690dea504c8cf9467113622644218773247615d4585896506da)) (q (ReplayFast.packedGroup 6 0x1a1c378874b113a215c42686650c02177caf4871526a21a9444b820b0a9e1544173916100061fc24e0ca5f266a0f5437586e90d9a1b2c5e58c5718ba27043788687078a1d2c44c87732d2e300453c93fb103e1daa52fc3d50dd6297c5d88c57170a474444e884d2d7e4fec62c4bb194be4cd41ea86eb0dd24fec3b58bb117ae252e4a4894b25512f5e8e8889d109a5afc60b8575282630f25d8c9f313e24aa252fd3350dd6273662e86cf2592306a423c42d0a89207eadf881e87eb007c5c243d58dd604b41fa83d50ec62bba1eac3d507ea1bac99a92f505450f561fa86eb26160f5415143f5825a2734423930b07761bac3678a5f239622645eb8bb107ea2f2a5ebc773159b5a5c00f86eb083a4bb45234a5f9766007c5cc4847939a04b452f88470dd64bd45e58bb128262efc2ba8b5a908f1bac42388990ee65a5c3758acd18024bb453c4acd91321dccb4b801f0dd61b345b5894b26ce291a423c6ef0d9e472c3a6884718ad297e4e6812d0dd61b3c1e3912113b34c2c5e549cd8dd61b3c0968ad907ea2b324dfc3050d7d22065f0801f1735216e07480ce908f15ec90648218d9e4482000c0010dd620843b48c5890431da4b2786eb17c207b45824807913a226c422884317811fde331860703991e4ea2f84b480031b3c000920d0b020002232c3cd16c110765d887f716d50fd62c092c0868b1bbc9ae96ba85472e7c00f8be4843746c43a540018cca1a7c37586c9000217e415186010c0e30044df89c118ae10741a283470242048c13a83f504360b7c53c80af02fa4bec5e5825b2d2e0ed4ae4441d838e1b44364818b2b2a02fc20e8275069222041248464883b1bac36886c907020e0c5c289d9003e2f2c95d83a7289e192c329865d22e25132151c0010bf21d8c37486eb0d92316c63489cf180e272c0e385fb0546318420e834507020e0c5c5818b017e02443c9842b0bdd1e4e3298697074e2b7c7818bd0883b071c34f86eb0d9209d420e8349031656548bf824901e211962f886970621107637489cb139e1bac36483470242048c1fa8a7f043602bc0be841d25f622445e887c904b60ed4aa5421b88ca517c248821b2286190c12185f088cb17bca2891432755086e24784910ca246f48a1821b0be10fd6adf8679233a030414e91710bdd000633287630dd21a7c3758001139a316c63489cf180e272c0e3868105461a94432886310221dcc2dd95430e8a100428284050a1607741fa83e90692048c20e84910b364ed48a190c11c5e40d411580db04fa052c446441d818205f453f92fb2d2e2f421fac6eb04ea0d1477c87931de90a8e34081c70dd21b4416f8275068a2e2c0c2959502ce29fc1718adf25762f4412d8876839b1a94abc88650a0a210ca1040018ec6073434086ef0dd6071c00088970e2e1c541b485470a0a09d416f957918024b8c6144001838e1a0437786650d3e1bac37486c9110621f443d884d10ae1dcc88086a50d461d143a482df097a15ec13a85a307061e4c00082a307ea4b0caeb8bad003e2d9a1faca7b26661a54a3085ee8547199436882e3076a491c5e592bb15b1073636886cd0d9630240e686830cfe2b8463193d52576148c5408bd314be30c20e6cc090dd6317433281cd110621f442b87730d4a1a8c3a282df097a551caeb8a80839b1bac62e81cd0e2e1c541b4850504ea0b7cabc41cd8dea2e32000c5df0002199437581cd05be09d60e383ee839b1804378867f0d4a4d2c432881110865a64b2e889706ae2dac5bc94131709000630086f10dd61764374869f0c52199433f83270d9e1b3436586c906d20d1419d83eb2bd24d2c441887d045e215c3b980010d461d140e682750546039417687d70faa1f044008211003e0ee2000c6f10cca180433f934b2bd2220c42b86a301ca21f43b98745109a17742d4885b07ea4a74117804f100e107426088231042209c3da84650002211c0398fe3028a3b7a403c6650cfe16a437895e90c024d2c441884d10ae216c2ee86a307ea10ec072880697831bbcb2e4bb397ae2d765d98bc117d21d9c5f3857516b94ea6965953b26da57929b3d5bf169d191e340864697d31d8c5f4536588a210d2997c7070e754cb618691d8a63b0c34b4f5317814605da983c45d2a294afe0ec8324a527099c8704bcd862a21ba5d9cbb328262f32907c24303aa0ad411051ed8e061d6a8eec13702661c1c9eb517786460eba8aec42f0e1d456e13491ec85fb097c17e93fc9a0308b468051078dc25a3a6dcc4452c152d3e39f915c964f19d4ae94b218e7e456a54dc4d52a4529d611f93648bc31bdc2f0448b8ce2122a538c66b265d29a60e994f49377013c9e74641870219024dcc0870c6526de2fe8c82934b0c646dc924e92fb08ac109481f838e030433c9595030e042c9b347598e1258b2320c24d0691007e3ac801f03da4c743208bfd0fee1da4590881f1845190632087598ec6007a320c7f703da0c640968769262e1d64320881f077e50644be8b27147525f63ac8641103e1d642a584ed0fee07b437a8319126a24c495f953f077e506451d80c103e20984a2346418fee07b43208b4e8eb31fdc98e81ed18922cac3328758903f0db4b0f8d788c830efc09786408fef007c3b1801f220e4c740f686f506320e443b489b70a961fdc61193a9183625f42bd85911376207c9078a6892fb) (q (ReplayFast.packedGroup 6 0x15642fb8175048e006ca7f863309ca032c259482d8ce21b34364868b247a2c8490786be8a3b201cb5d435982e600041ac86690dde17f454d91fa86b305cc416812d0d9e2a345758a8d0a3a0a8400081730dde2ab43a68807105a04b43a386d10d9e0d645598aed151e0f62559c6cf0ed22a3c5e1435982e61bbc3a6889b108620bc0008807105a169c3648358951b05cc377812d105a2ab4000874d100e226c421857f0d921da45598a8d185915fe3b48c5e8a3b05cc556882d025a1b3c28e8b5d151e4c2c56d451d800205cc377874d0cd22274422889b108658742fc882f100e20b409687470b4e1b2456e857f06b3143c27693052ac60d6428e4add95aa4c2c3b48adc95ab1da45e7457f8da21b245d88ad5282615fc8b286512bee17c45da930b043e257ca9f4bb591d20f625d8caed15ab1da456a930b17852bb6a0991650cba1da48888bb49567143c2ba851c955b05cc377882d025a1b3c556889b0e921a241e69121160d2ab60b9882d025a00043648aad100e0f3c5598aed079a2c1ca09910b02e22d4a583cb5726162aba576c3cd0a3b2c1434595f70a3a2dd45aa893f25512ab642181730dde20b409686c90e9219f43448ab30a3a0f345468b5526162ab2559cb5d26160f345594aeb951e2d72566c42d09612a6e44e889b108a210cb0e4a8f82e25a049814a8d8b06136a416c17303da04b40008a8d100e20b2546c173025a5aec416c769160920860a581bd23d60dda40fc47115350ba617582e9299d1f4e9998bb287eb1f4c3a741738dd205cc40f83f482e71ba4416817315122e5437d882126162f6c52fc3b50c692086374882102e6297a4fdc3c50e9d20b60b986e913c627944fd882d18a5297e57391d1172927ee0b986e91821264e55a83c115890e6e0b3825b078e0e6a410c8990ee61ba40b989e513c6314c60892a9105a2f6cb4b8a8882e71da40b9463d8e9e1d3431e8b068af305c42bc481f8ec205ca365c4cd08ce1a3c93584b12b62517c245453b8f6e1fc20bac6cf0d92554429d417393261ba40ba8a5f0dd205d44c9817318a615f46178c650002301c34086692a1e148c53f8c610bf61bdc8e584e72a8e22720bac1730af61b3c96086e9104230420b9c81f0d96000437486cf02e649644f289e3182244a40b88bdb076a20b45444173932627ec34086e9111244043a486fb0df22dfc4c989fb0d02222488087490df61d3c40f83bb23f61ba436886c9078e2a340ba930b02e64444a278ba112ae194cb194a8d8dd22d8240fc6cb0dd2314a365c6e91042301c3748821132627ec34080010cc6207c61786f90e9250cc44e88990ee61ba400087d11396273c4c986810cc61b243658a5f14fe5a5caa38bd10bf217ec9858c610d2a562c56f481f8dd220844e589cf132627ec34080010cc62a343a7889d11321dcc92c86cb14fe551c2fd852318c11b2e36686cb0416207a546c6e91042264c52fc3bb079e0f1c56f92f517a128761e3917c93f727ec374882118c927ee3748c7893b31a043a749cd84b20b8c917499784b60ed4900499393261ba44cb876318a5265e4c986cf2809264e37483f598d21ba41fa8bef0d9e4b243748c24905b030436786cd0d961b24a9d9129105a4b2a1fac6e9143a286c36786cd0d961b2463483f5153a3094a9d912925960304416c34708aa0cec1c1882c87eb1ba41fa8af718d21b3c61283c32252059c1ea43f58dd230943748ba907ea4bb454e43f586321ba400085a70d9e4bc43fd8c69258231f42bf95db1895000600086e90dd62e7437486eb0002316c37480010dd6264c5f186cf132e32141fa8aed0f16059c8948c1887eb1bac00086e913262f8c18c8997190a0f04a0c8a910d9a0fd24cbc6e900021bac3678589258230624c9c0010dd61ba462d86cf25923062440c6fb0c690fd64fd8c6f18324d9c62d434781824b2ca9d845507ea062c1a38123105b467414a43f5837e070c4164001800204b2151c2f50faa20041dc400185461bbc000888922020fd42c3c6892d710fd6000888922020fd415186eb11020eec2c38ac12c9e2b62440d4670ed22baa2c3c3c70545136e36792b080031b3c8908000883b4b2ca9d90bd09b61384023945f082a009cadf80910bee091c2f7400180021bac20e8bcb2d2e29e220ec6eb0b0d082e33c820a80031bac15183f50dde0004367841d18022b6434483cf0e96226c440852318512206417857d267e2e1220ed2c902e2265c4c991c087eb4c2c00086970dd61b241fa857b083a223c28e8583110110761fa86eb159a16045e543f58dd61b3c1fa92c108390fd61fa89d885474cd415149c188a609343194881977e007c5bc45518d2a50ba151c6eb139a0a8a1ead6852d2d082eadf963880034cd41ea86eb14be27040008c8113e627c45ef86ef0d120f143a588990ee65a5c60a8a8d275204b2000d3fb0001000e028804f0bc1000652f933507aa1bac000820f054622042ef91b923a1000600193350dd21dac52f86eb00020a8a001d3350dd21dac1ea86870de2270452f86eb0d9e0eec001887d10f61dcc880874b18362f9496096970b2a4b2c549400387ca0eec99a86e90ed61bc44e08a5f07aa1bac36786c90006320c3008715112e151c620857f0a7615c424985a280071a1c37886eb064e1d2c44c877300062f844fb8c1713ea5a5c9d48a8e8007) (ReplayFast.packedGroup 6 0x52a46994c658caa16bc32285b308aa317e246841698b30a6c62bd3f3017246da629c1112961312618a8362988f11745474b5196a22d142fe8b4a9883116c90c45e1a3f646e42f04c3d825a0bf261bc6770c3237d2611c4590229294e529912314a215f43b18a5c9837190ca864c17899612ca5f5c97117d60164029859b09652a262388a8898231a6423384ba97d716444b847098d1e0164029846723e51a4e34987092bed2f9e228845b09612cee81b85db2059286602295008af32f9cb3f8578942b0c541b694148af315e45f38a15143215f461a4a198d822f9a50ac57b1432285459d4be98dae554a5f3c57917da448c2be8bc297c755bc33b8619280237d22bccbe307a62f8c2bd8b7d08e21b542bc4be38ec62f625f0d4d7014d2f7e1e393292236455a5edc49925c12f5e1af8214977f01649ce4bb5830e467c0c44bb188ce12041fb84b4974b03a44d383ee972b0f341e78ab4969b05c496486e307512cee0b8943894230bf45088c6495cf119c26584b48c6707bc3194add8d0e2b7254cc4d10b45284e1278310914319b44504a118b02577c0b38763142628440b8953f17d62a648918c469533322c1e3857d0df21d3444d8899245244643b9911322fa0ecc54c8b4d2a66081c5d283bf25c92a6e067929525f12a360c78e9e95131a6425d49e584920c42403c4672c0d1ba68e591b910e91b0e22784348d1b446c90a42fd98a61cfc4f289e305fa304436186610cd219b43328c6f15121a3463c46c398a60bf4a0286c318ea16a417e8c5318222a345ed84eb0dbe1ba45448a9b2c962cecb498ae68dd3314c60882fd08d6419461b880717291b0e6088a8d17b61b0c59d8a9b1512096c1da920117291b0e17e8c5318222a345ed831707664f94b49888915ce44d48fb8a8904b6501c1ce86e90d8511de000873f0caa11dcb0c4b5d862e5062403c66d151a2f6c1da8701100d265e3368996960f02ec24747778eee0e7254dc9e313ca4db497682fd18a654ec9658455082a2a6c1fd86c29537278c4f2936d153611549658c529537517c0008a8d17b62b9c20a948300660fec5ca94570632214c63a87fb2c2a30dc54d935a951f16c42d7862e930702f414a482ba3d606f217ec2fd0cda2a243348c6f182219844158c7913ca0c3495a8c5285fb31f44158c7905fa2e545468bdb076a2a246298c110ce62a345ed89e513c658ec996846b1a7a2b9a17ecc7d151e2a345ed82fd13062a243548b94930731f43428c750b621a24573882b18f219cc12f90e118a50bf64158c7918fa2a345ed889505fa222488089830e950bf65468bdb04b62a2412e8ae727ca0bf2415cc7d172a1a045468bdb06320f0437d874b1136226488c87731af22cec5838a8916ba31bc2d3882b10e12d764f289e326da3042583c3b528b52bb61e0943695d719943a242fd96760bf492c8c6e95bb0ef4927820f24860ab256ac253071d2b4612681fe84db0c8413683ae95673a4480781951ef52ab67af81951cf91036206848e953716246294a8f879a2e52546cc5302e2314c4f289e32381270604e803493071bec5ca482d8e7e5752415c4ed186e448c629480786321e048f246e987761b54b3d46cb80020114021834e8d17000418d967d24fd18ce0f9917f0c1b17dc4e085f08b0f47fc94345559e1e142c86644db9ce206b47a040018aaa0002202c23505da1f5c3da877d001207921acc1cb27064d221a3c4050c1a16ea0e6c6792c6105d624b83fe82e7007c1da8a4e80031a2c1a3817502e60004367812d0b0e0d6400f81cd0c66136c5dc4633a82618cc9648bc68c6718cc44b41cd8dea04b460489d313a22f4c1058a81039a4c2c570435982ea2e341ac81728b0f05d40b986cf1846161c633427183a209c2345d3fb02e513962358486868f13941a3812d02e50d1e3b4868b02ea05cc00086070bf21b2c57a834726663122365d30b08391a2e00081730bfa05d43038769190d161e964841d97da007c5d34347883a0d1c34581730de605d4000858713a6274409681cd04162a02345c17517a50d1e20e82a1068d073633486070d060b8c0e6434782e61bcc2a5817500021b3c31988972ac650842fc836902ea1b3c36686c9259244a40b7898312fe2fb41a3868b247a45cc590463388d621ec41585710af64c140978b6312ba256c954441d82ea05cc37586c9003e2e34319887d0ee65a5c527841d025918ce0b986f30a9605d40008897284217e45d384cd1059161e9fd8c6689cb05d40b984e50aaa2ee42bfc01f16e5155699a817289cb05d436784db09ca1d8c5ff44e58d9e2a3a26dca8f181105d60b9817506b31b3c890812c85670f1c1da84e682eb05d41ac857b02e61bbc00086cf0d9219a415984db160e15f42c38b75113a226c2a8884510862e1c2fe961c89b70004334817506b215ec0b986ef0d9e1b242be83cd09b62b442a88adb0bfa2a6c8e544db82e60d64096857d000215ec37786eb23a2227444d884d1086544c403857f09b62fc43658c2c856700040ba8173064e07b455783cf0d120974159812d0ed22e220bad30b05420d642bd817300021394583857d079a04b45dd817516ba472c4038ad489cb000433483590af605cc37781ed09ca15f41e3812d16ea139c0ba8685170d13961da8a4325da2d9a0bac69d0dd61ba436786c92bee509c21993330aaa)))) (q (q (ReplayFast.packedGroup 6 0x28ea62bd241161125764ae839315a2521254bc5b106d62e8c2d78b9f0bfa256c4ae83931b8236641f183e51b66361c6a7823b01c23c0c5b183b3104128ee14b834b149e3c3c58449358b6216d41218224925f28ec69a490399e2068465b48e1808616d42d980a3021600d2317c5b10b6a17fe123822486d718bc47089031b3a0e4c6c5893506d617fc8cc8f028bff0e4c2ff8d8b126a24c478145ff8dc2362c2d886cd06960d348a68a9686d70e4c37086cd0bfe33f41b5917906990dae1b585ff19fa0f8c6bb892f01c234ec0a9934502660444677492f8726362c1b585ff19fa0f8c6bb823b0b5e2d143348b17125e1f5cb4382ec925f0e4c6c583e31aee08ec8bc8cdd028e1fbc00f837e8bff0dac1c98d8b0dc216bc2d885b50d9a01341af81411ace089411482cd229645341158247198635dc1a58db301ae24bc5a28c8b0bfe495a1b5c3931b1624d42d885b506d6315c6b3822504520b348a5914d0116330c6bb8d57295e406467e81a11a3e51b46508279012a507262bc3931b160db419385af0b6a0d7c67e8c570266022c0a882012935315e19383931b161b4c2d785b10b6a16cc36681090222526ca4282011b66023c2ed8da5086a430488f873b18d124d602a80571911240e1c985af1206315c0118077004a24d409294ae98af240c31786570dc219142da85b31902527ca558c572576337c69e9469166534f632a86df0aee2cca677d11f1665337e06083b31771315e32b86e1154e0ecc62b8ac69903195c37091eb2576315e8dc83ac920718bc1c986e10d9a0d2c4818af58d9a0e4c370834b15ea47dc62b85b10d9a0e4c370834b229a1b2c32686571e064fcc56391b7019a0b5a62cccf51a22176c6824c5795ea0e4c37086cb076a31f45404af58d9a0e4c370834b03ba195c3228a0f15ea0a6a5a8cd1719de0d7c68d4af58dc21b2c3668c56941f16bc2d882df05f20c345778af5249e19a469e8a0e920716c48a6864d0cae16bc2da807900a6240c0ff8b4b85f20b5a51dd47b1a61283eabb954291c316c43178af307261b8436688e11b16283c51d834d220e2a5e8bc8c88947716c454b85af190216d410192411695283e2d883931b161b845068a0f0c9a195c2d786450b6a16cc36682f9052e0a6c8a68d6705ae0d7c04d8cfd006a45e4088834d0402022c631911f026d23862d886e125762ecc5068a0f0726195c32286cd076a0ecc54b8b4b05f23162420c1e31aa518be31785b10b6a0a8411485af19be083c6b483e311c22f945a881dd10822fb43b48bdc91c3359c6b086570dc20eb48b78a3b193609ec4704a3b9ace0e4c6b186e10b5e16d43668d5902fa0d341018a3b04ee35428b7c6e10cae0eb41c98d630c8a09cca4f829b1ab21b8432b83ad07261b348b7817d16bd35660be949899bf18bc2d88a0f141a3c0c5d94c8999fa0d7c6b34c878cae1b841f191108c5f321c1c885b10b6a0a84114820f0c5d321e2d8801f19121d9c63b4b518726195c37086450d9a359c14b834b23d518be1ec8d68872716bc2d8922107be0e4c9438c8723460ef46ce8d690c5e0e341c1815b28e22d4466f83311ab1468e1c9864d07d2195c91083df05aa16bc2d8924f15e62bbc866c7650bfa2bda643c3930dc2195c1ef91110b5e16c45f28bb30bfa26de2fd8bef0eca2fb2317d2870dc2195c1ef91110c9a0fa491082d50b62490c93f8d9d24864a1c10785b10c9a0fa432b922107be0b54370911124d60e4c31789b7190e0e141d98c8a8c5f0f7c2d8864d07d2195c91082d50dc244449219287041e49ac90c862f0c8a1afc1da83b3152e2d2c8d184d321994a1e1c985af0b622e7c5d185fd0bf62ea43b28ba6a4ff0ef49355243872619341f4865724420f7c16a85af0b62493c5798aef0eca17f4921526b9766083c56343938dc2195c1ef91110c9a0fa491082d50c5e35cc6d98d871b820a9c5638ab707260d8469692911a21493e2d785b115e62bd42fd8aeea48732245d4820f15ed48f6a5b8cec98f348cc6a249b798f216bc2d88a11136e321a919cd310bb6353a917c4450896371a910c5b10b6a515290cc95d141e083c48152159df2353a781c6570dc23c0a909d3cb162d479658483b316c518be39a862ea06b193432a92208c5f16c412985af0c5218bc62391e500f6020c3b4903482e72a740b98a5ca41f2dcc612801f177147de2d785b518e947ce69982771a7547ae8f59232a347195c32291a2a3d70edc1da8b16a3cb16bc2d8825323c945be32686550dc2191458b893522de28ea8f2c4590c5d470608e818aa37324044819212a33f325c69982791a5d238647088dd242532d66778cb5032a344a8b9cd2f1a6a0cac69d51718da61b3435b873aa22708ec07082f4a217358c2ed8d92a19b011432b8645053607d40798090861f16bc2da804504920c3c0ff50c18b6216cc2998434a0cb35442dc8d6aa06b1954322848718fa2ffa787c3b724813c0e90983ac9df352246974ad18dc21b2c32b85af0c8a16d4366834b27e62b448db80b905353bd6084809b236d322e2d785b119153b7e37086cd069938be01e823728492c1e32a8645160d31f62da85b318f934f6341867f15e5322e5a285fb16953216070882099070224043862c98f316c463c4c7da8d247e263ccc790c0e17ec6444c798b5e16c4aaa8c8498eb09240ff4c6f9a9e) (ReplayFast.packedGroup 6 0x21f438a43478f5a1fbc3d587b30f2e051c01d8237065e047c1bf8377000e004408281030dea1df40f281e90f0219ac41f8346816313640588d4307be36d40cf819b05e7372424f8cc481631b646bd86b909b20bcc3c386550dbe19140bd8da1194e123c13d80dd01620254662849f0ae216845ff46d98d720bcc3cb85af0b6a1b646538041013a4d1c6ad8da1066205ec6a18145023e03f407f91b700aa340a36cc2f30f0e1b644818cc5012a02c413991f715e6356a481c6d9136e0bcc4818d5b07ce350c0a2939b15e709f46d046d981b61b624dbc32728e226da3d0c2c125291ae65798d4305e61e1c69186b9194e1e841f38d7a8f4303743d0948c95e7348c0a28b108d73348c35c8af31af62bd4588cda102020bcc3cb811f064e0cc4a388d5a95eb057c26c80f300820bcc3d98149027a371c681845b22c648746b5824b1ab6368413b94a495e71364020810105e61e5c1278af3023e052409e8dc71a06116c90e4af38b6a16bc9a389b79ab60cc46d046b99a86348c35c818f19891ae66a18d2309b2127c0c98dc889b31ae46bd92211ad600ec02782f30f661ce411789b71a8605146e284d917ca486a262c823098926de35c8d7b05e61ecc9108d6b0e721e1c32a864515e6329c0bd848723f2141c4db8bfe95e702d43d0c5af0b6a09cc13c93691ab51ae617987b3244235ac39c87870d7233145798ca7012a02c413991f70f42356a579c5b50b5e4d1c6ad92211ad60bcc3d987971b420cc4a52827315e602746918101023e051436c4af38caa191424395a28d730bcc3d992211ad61ce448186b892bb0cc408f490380a6093c17987870b5e16d4022947103fe4d1c1938273194e4e6ca46813d1a46314c68146b985e61ecc9108d6b1ab61ae465387a19b4209f4a5246b992ba1ae46d047399b8a16bc2da80e501b2037c6bd8cc5194e4d1c4ae8da11ab61ae613994a489b310dc57a42f3a44200ec6b5804f05e6340c09e86b90e721de426c89031b8913666b582f31a0604f435c803b009e1ce43bc8af309b2329c06e80db0f412bce40a845b089e11746e38dc31b96145c2ed84249207039407187a19af61b661f38d4289b301046b582f31a0604f435c803b009e1e8439c8779023a1b4c36f86e10db216c436689031b8e521c9408dc309b20d846da83db1af6038406b8d43198a014c04d817b2929240e6b582f31a0604f435c803b009e1e8439c877902c6240c2878af31b92163c2b0490381fe04f409883611b6a0f6c5888d7a8e73340c21b8af512061ce46e5843f1b86125c24d8dc9035e331239cc2530e72311a481c4370da61b8436c85b10d9a371c21e948712052bd62d785b115ea3712640c02902650bce1798db519020f6c6bd4c8185e636d46408b1181c22c42640cd6b045e0bcc6da804f0076321c6448c810ef1322657787351b95321e1798db51ad6013c01d85af0b6232043bc843715de53cc6e54c81828a2c461ee8d4295eb111c6ec8dc70e7253ca179cd6b15ea35ac3ea83e91af608bc5888dc501ca0bcc5f2c5af0b621a7c3508dcb0e6a18a2588cd6b07d235ec117804f007616c48a88dcb15de2f943bc80e116212f960a28b1187d6350a57ac2a707d235ea35cc22f046635ec35c8dca95e7143c2d885b30a2a146c6e393651b851ae62d785b10e6a1ae21bdc37b0a760792577c437245e10fc568d0c11b852a5637086cd069a4e9a51dc0ff250526de2cf8dc692bb195432284872709240e9408dc2916708c41af821090cb22c44598c7d1485210606a80e1197920463408685152917f62fe85fb14210e4e37086fb079a0e4c95d85af0b622ecc58886850e9622643b99258872748842d7917f1b3a0b34a57917919fa330c0d081951a3e05e469d436b920606340c78cb284530dac4088a3b04520eec32b8645077e0f24563895d07260be414b439386d60eec1148a3b10220f241df8ac712ba16c45d98b170b5e2b441c98a5d1082078c1b689b710c92b461df8be494770dac1dd86570dc24442507c05300ae0b724aec64d0cae16c48a693a705a908a651d85b10b6a08a41b5881112ba0d6c1ae8cf500aa283c57a8d66941f20441e4836a92bb32040ee865706d60eec1d385b10b6a28ec11483931022358c93f895d141e47da4aeca3b0b5e16c432b836b07760e9c40885b504520e4c6b1927f15de2bcc568895d219a493a568c5b1147616d411483931ac648645684c8187261b84366834a94770dac1dd83930c9a195c37085b10d9a28ec16a914d069528ee1b583bb07260be451d4c578d4a46d45754ba786c233e2420ca5d0b5e2f941c985b50406210458b4a3b8c9a195c37086cd220e0d2c8fb82d492bb36641ad8d7290cb354c6af835b0c5e3542408c95d190e2d8c4088ba7061a293c8fb83b5147520464ae8c870b622e8c62b8ab70d0e16bc5cf866905be0e4c37086cd0bf61a94432886310221dccaa1925903ba0d2c8f24c5792ba0e4c37086cd05f2293c8fb8c870696479451dc5af173e0e4c37086cd0696315a4aec5b1174616bc5cf8c81174e1d945d485fd14762572640c5b1174616bc5cf85fb190225764ae8d8706d60eec326865705aa35cc1538ab6990316c451dd14d14752a5e2d785b10ece1da4314436b86d62a5c3b38b96952f16bc1b585b117522a5c35c895d92ba28ee2d78b9f0726195c37086450d9a)) (q (ReplayFast.packedGroup 6 0x25d45bd871322152b462d8801f15a22ecc3898d6e95eb16c42da822495e73774a5a8dd295a3358c5d38d8c946b23844ba87131b26145c67c4975831a342a3dac87d187e310c1b6910a898b024c26289750f6926ee37085af0b6a1b341a581ff011e520a4bac64d0cae16c42da88af2906023c63295b107da0f9411282d491c334a469687131a3521f62d88b4315a217f43038b468f6b1ed42628a35012621f466788e1115e32c432b85af0b6a0fb41f58edf198632f48ec8cbf04060cb465c82771461238602385b10b6a16cc8fc946902e2330c02b80591976331c2ed83eb1dbe25d243ec91710f91ed64708092898b28d404985af0b6632dca9489171a9e2bcc6978239007a014c02385b10b6a351c2248b1128c635244dd8d3318de2bd407284c50f6a440c6788109236e026c8cf94551a624d241939194898b039426249bb9622518c6a48d471a9e014c02386d30b6216d42d986cd0d7234c44dd80df192e026c01a810919e20fa469a873b0e260d7c17e8ba10b4612ac63c49bb95e634bc35c8d31039603ac58894631a9214e46a78d47089208e401e8053008e16d42d98b49192e026c01a810919e2050c4dd836106be34fc1ef8d34969334c40278d131a9e351c2248d2f047200f404b8b490ef21e1c0594b49a8c635240a783e91a692c46a318cd30a0e352257acd351a9e1b4c36685470e261cec57a4af39a9e2bcc69a823f122e351c22486d30b5e16d436694631a921cec0a7871315ea4d1c8fb8c9704e6517c06f8d4500a2223257ac64d0c8a31bc35f8a1095e7245c2d785b5049607fc32a92b9115d2bbe129918495a316c45a48b42946f03fc1af93c8946b024c48b8093018a19344e0c655104e12d243ec17f10f90f860d383e1194926de32686550969240e2d785b11205245e22a948292071aec8d048e18b5e16cca9448af8b5e16cc20b487d8caa16bc32285b318bd209e2d7945e8fe7373c3f985130a2a34123f9cdcd0a36342a3ecc153266d1e5602a81110fe50bce8bc854081270bcc3ec859105e61f642cd80930163195432684b68127024c6818053016233844708794812721f46e28053016233841798043021246dc049809b194e037c059878f104e53ec6e188ad88a2430243ec2f30b361f623cacd2310fa06346a142f390fa350c4568d2305e61e52456c79510fa350c3ec80b119c214e4662819d0b2a37223cacdc710fa350c0588ce11b8a111c07187951a4614e40be8cc5194e54ac3d1479590fa350c45680b119c2010c3ca48ad82ce061c43ec1c70fb11e563ca818f1a06331402a8ef48fb302c467091790fb11f6e36986df00aa01642a047d99a061f640588ce10caa1b7c0bc85770f87195432287c28e731ce417e47c382fe1f0a3ecc7951a851f0e2478bfe8f3f014c988479d8d7a4eb23cac0b119c206340ca8d230a72331239cc5af0b6231ca36cc109236d1b0e0a0835f11660df4317c7c30fe114e602988e089b316c42d986c2868f04b42a940b1868e02c46c8811d047608dc6bd8a951ab50d1e26c8dc5016236440a383471a0603fc36c811f0f3614e43db87388a7303fc0268dc5016236440a3803b0b6216cc3ca879b0f3e1dfc21b8dd90876370c21a850f02620d7c3178d6a868f13646e280b11b22051c01d80550a720d1c3cd879d0fb2331402587790f661f6c6ad832f29a6047c69180fd002207943f98af3194d1fce2da85b3008227023edc4d91b8a1e7429c80b10fb2331408e86e10d9a0d34058811d152a35ec0258d91028e00ec2d785b506a652141018d6b1b9609cc3ed47d9868e1e6c02a80b11b22051c3ec8d5b008a314c69181011206047a3ecc3470f361f646bd84d91b8a1e7429c8055016236440a3803b065e534c08f8d23000e0044629877900821ecc653827903c91f6602a80b11b22051c08e8a951ab60cbca69811f1a4603f4629807f02651e7607280e31af60fb46a1434789b237143db83470e73039406c87391af633146b586b984860af48e14347807613646e28539016236440a3877f009e35ac0588d91028e16942d786b906a6356c1978347122e06f40e38d428d73047437085b10d9a45341a74539886e111c21d8ad11b8d136605886b909b2348c29c8d4305e7064c0c782f28a730fb46bd88ad1ab613646918101016236440a386d9023e1e743f9879b0f6e21f43ec853904ee368229cc5af0b6228d451b93490a7235ac3178dca8fb322b43ec4539816236440a38538915b13646918101016236440a386d9023e1e743f9811d0b5e2a541a98d7b1ad645841ad83e51b691b6605889031b2113660588d91120602c408e86e10b6a16cc36684d9194e1b646ad834f1b4252ac13e88af115a51a451846d989b202c408e86570b5e19142da8a950db20a6c10144d989b205ec6a144d989b2036c06a8ca7198a0104029849f18a637240cc8d0292070cb46d0487d8b5e16c4115823f0476372c6bd86bb08ba18b226cc0b11b22051c26c81bc8fb3195c32282968db302c435cc11d1dbd13660588d910b4a1eb43d787d9068e356c35c832709b11ae60588d91023a2a546bd823b028e00ec2d785b5290a080c1a98dcb04e635ac9c582ed1b860aa424d8cc489b302c46c8811d0b4a0d1c6ad8a951af608ec3d687ef0f561e5c0a3803b023e0dfc1bb800701fe041408186f50efa340c437854f15de) (q (ReplayFast.packedGroup 6 0x16742a288af126a024c20085b1189e2ffc58391b700b221f491e45458342346229cc09307c2142c65844d981261e4c2858ce68973068469343e786d6344a1f0c0410b6a16cc3cf401187c2037429c80110f263602008c5450a72521c26c83e101a60ebc0688093080216bc2d888af0b2e004449a83e719e232dc6a48d4f1a6231e46a283610a2e34fc61d82c11df24a54a3f81808023165c1f080d3075e004435c83e7196d00462cb8545115e14e4a4384d9075e019c03580690126240c1f38d491a6231e46a283f30a2e108c25c881b00225332481c597075e0f9c67845978a8a22bc29c948709b20ebc49a859707da1b4c366873b1a6a16c46a48d4f18f21c4c5d04597926a0fb449745458a8a0f8229cc3e10a72151606f83af1a8e03741f68d7c8a73240c1f080dd01a632f424d859702c2116c29c854492070fb42cb47b1812610042dc906528ea0d7c67945458da61b7c24f85450ac1165e1f080dd01a60ebc65b8d33093e126c1d788af0d7231e46a78d4500a633c422d80d10126100436986df0b5e16c46a585450a3630ec4d78ef9242e092454a815d188114e61f080dd01a6037c1d780930802195432285b10a721ec42cb859d09b2163c6788cb71a6635146a588af0d72146c63c848f17ed165e06f83af0b2d1ec62cb86d30dbe16742c78cb7093615122cbc59f1a8d14e636986df0a72160c29f453987c2037406983af012614e43d889030a0a16c46a48ccb1b02165c45786b90fe635bc5fb490381261004420c6550c8a123a3d8c3e101be37543c9c505012514e61f080d301be024c26c8d07199237542558dd7034a349c29c850919c913168918bfe87c30f8443e8c9087c30f8465580e5193a0ebc1f68c9687c30ebc64b84c5191e035c64e817907c23252262cc930a7232540d287b0875f036c06a83af2926323c262879319251ec624f8cac8f27127c0cc8cac898b036c1d784c5292622bc65780d5191e1ae464d849b1952176c3c9805318a61ec23c9c0930b5e16c4022879313e11ec61d780db01aa323ca498c95093e064c65647938b7232621d7c4c501c603441d7879300a6026c35c8da91ada1ec44208d2711c206446db48418b6a16bc9a38d5d0126100432a864528da3394a528273090e030a3d8c0e3075e16d426285af268e35743c986b91ada072c0298041013646dc07e806700d203443d887b70f36240c68393bf10820d7c6db83db1b29240e6d480410db22574672484180d203441b093be89a7072c03580690f8a1ee441d8215297a0db430a43af81aa0ebc42084c50b6a16bc9a38cb90082193432a84bb120653742694739902653a2269c041075e16d426285af268e035465c8841120601546638093115e333c0688ccb09a61ce465d8243012205442848cb08e73024c2dc94e9102a1ecca5e83270a12465465844d380820ebc2da84c50b5e4d1c06a8cb91082240c3ca8cc7012622bc66785b90cae1b842d884d109a61ce49108cbb19860eb4a7485db102a2ecc3d994bd07623df239cc0d5075e13144578ccf0da61b3439d8738920703546638093098a22bc66785b90da61b7c2d78cb31206116c2688ccb0a82145c619490381aa32cc04984c5115e333c2dc85af0b62240c66594870a2e30ec2ed89351975240e06a8cb3012616e4262806901a216bc2d88935197653a42ed881b13e61f1490b937d197d210606a83af089e125c0498841218214146654841999a066465943af893613141d7809300a651b436f849f0f2a1ae445785b50b5e4d1c06a86d30b621514420887d19a233a466a8cd719c616e42ed851b187521f62858092908334440cc887c875f026c26288af093e21041d781931a590ebe2da84c50b5e4d1c04d849f0936210406881930d72024c369864d0cae1b842d88d171a2a3494a7481cb11c2176c40d875b075e34845d987c504520f149e348e18582033a420c4c501a2210469548af88ba240a420c191019e0b046de44c581c2131442080e31afa22bc0cc849f1b0522be67b8795093e34640c98d8290fb333c24f8dde904303840de441786be2082049c09328c6105a3d0c0eb0f4121962d785b1151e45c431648278b5e16c4303860113e51b6602a86d8882f024c2d785b32a52105a2d2c1bd02320bb220bc093122e105a262c0e101b6327220bc64d0126270404984c50376011c0298417236e026c0518186882f105c04994830112193432b802924420fa41ef82d5019d105e20b85a48f6b08ac8e1923e8f27038ca5645a58b5e1954049864d0f25105e20b8093115e1b8436685b50b5e520c0478655257207fc1a78c650da61cecad894af0b4a21f46ee850719d916963268645137d105e04980532906023c0448827008e31f436986cd0e7613140dd864d0caa16bc32285b30a72105c95c898113763c0c8ca8af512ea238406782c10d7e16942d187388b4b14e48ca89750da61b3439d864d0c8a0b0435f887d0caa0eec36f8541257216942bd875704521ed45088c3f13b213b437c8899179a2e2a3dad19512ea1b4c366873b10fa1b7c2a086ef0e9a226c44c91190f6a28d4432940716a91ed643e85a50f6a13b499548e18c8a260406788e112eb34b40c68d1091c3193432b82d50da61b3439d85b111c225d45a88c61031a31624bac5af0b622e845ce83050bf9238636986df0a8216c44708ad1146a) (ReplayFast.packedGroup 6 0xe3c174894912360db41db83350e310ba601b86b3111244d43ad80610c6a0ba40f696b712090ba601b86b3111244040308635008a011c2a785d50ba61b44337861705d2241230bc6b3111e210c03086350dde194438c836d0c2d19463ad83b7010201fc01b838f0d66223c03086350dde011c19a8617a57624da19ac7df06da0c54a0a83350a12363a2a7c6b3111e210c03086350dde17e438a854b0d66223c421863500c21bbc2fc87150a8e1c5c44491011122215c3c9875b0cda01fc00e854f06da24dc4a7893f04d20f4430b870d12a21a04b5d95450af652ec8c0454f8d6618d40308037111244043c989051242185c174c927079a519a01bc6b3111e210c44888570eb619b403086350dde0114023808101060c9c000930b10ea1e9c2ea866f0bf218c438b871506d2151c36586d70dc600dc2a5865112c500de0a7803703da228c4a8854f0d020ba435248759292007c4b946b38eb619b40228047222e1d141da887d11761d6c33691170d661ff68f1879f82e224423c9c75b0cda018431a86ef008601142d48793113a226c44c884d10861dcc88b8745076a21f43cf88750e2e1c541b48349120a0d5c3fe47938eb619b40308045008e472c3c991170e8a0ed443e888511774c2c3d3867512bd2216030875b222e0f34482487d92364c2c4b9479380c218d48e583bb00fa020403f80830bb2451c3ad86ef111e1e4c300879f13ea25243488305003e0b5413489728f3f16a402280470bf218042e985d50cde00044a88927076e28523c9c88f1086224442680610c6a472c8fd857b00fe1bbc00d87170e2a21cc43a85470836144c1ad893f026614f23adc75b00be478c0b888c28eb718d4030805f116e07b445846358c6a017c46c463580c21d6c4ab86fb0c6a25ec8fe89ca8eb70edc1da892b261625ea385c04300820bc2359d1170e8a0ed4484467385b2465c169465180fe006c21992a28bdb169c43845e184f6411a2cbc1a903423d0a14cce73034a39020c1cfd90662400a052cfa926863ce2030c0a50eba0a6449880a500c2165c4fe89d113d217840e381828bc3078c1db816702e225fc18b825b25e61f722cbc06104e60074023944b0cea268a256c6e725a10a6692580a5814a0a6499a876313c50296052841f8ec630f2202c94112220db44e540a592b6286c985893106da020403f838f0086010402380831dfe02940c542f1838e062a14cc95b1436007c4bf406191ba017e17c95b480bb0f1c18b83b31109016e02b80530cba194416e400987e601cc40e9399083d0016027804b27623d6472a8299000a016c6fc806100be19c433a917f00ba3d347d080631ed609e446a88cb001216e47ce847f1f2d018e075969080bf0a649d8805f0cde17b40278f5900c20a6402f866f22fe3d3402d8df91176265413c85b91ed61acc7d0405f809639549d8859700be018c030805b1bf2001414c804b1caa013c7ac82470b863d3445d82791ed603ac1884063809e3d649d8805d00bf017c7d04061809639549d885972762013c7ac82990ce619dc02e8fa10cf2017e004899c80bb091c22985eb0c59016e0258e55294600160258e55009e3d641668f8f057a3dac150805b00ba017c03184ad229a3d3400282731f0a0a5420283311d7e05f40bf8060800b013c7ac84ad229a3d340258e55057a3dac00282771f09018679681911e85001600284ad009639540278f59059a0a6432193b111a2235403088df0eb647b438588db230618047d04061809e01442f04005809e3d64256914d1e9a012c72a82bd1ed60a8414c8649000a01740308d0f1a1a1a7ca888671270a37e413c82f0895b013c7ac804b1caa0af47b582990c924ec46878d0d0bd63e8425695110ce219bc8bf93851e9a37e413c88cb0b7217b67cb8413889a104a256d3b1009e3d642f58fa10096395416693af1f1e0af47b584ad0d42165e24d8f9c895b254c1e68a168533012c72a84ad0196012c72a84ad01da3e740738df901d63dac043804f1eb24ec41108227280207542f685eb1e9a0a647d086bf04f2002446a44ad809639549d88d0f1a1a165c25680a6801300243508f6a8b2f012c72a804f1eb24ec46878d0d05921292004c69f009639540278f592762343c68680eb04860af41888009094a45ec0278f590096395407582bd1a1a343c9d880090bda029a004c69f009e3d640258e55057a090c075831100120fa47bb4009852237e40258e5504e6001402e8061272a4ec40048d0f1a1a09cc3c984a5050e165a3c9c273051e165e7c28f4d065607922a2d3d90a734deca6942b38cda0aca25cc23b1909046e1978f1280230ebc0498011023633c40bf850b19a1046e00883af0126100432a86df0b5e19142da811b02fe05f42bb84b9268e14e46a3848701b232dc1f0812116360fa48b94539875e004408d817f097205f4689836b0b6a16bc9a38093080205fc45792150dc205f432b83ad1a7616c435c83e1093631e40908bb307662cfa25cc011023605f41d7817f0cae1b7c32a8577012616bc2d885b51a66035c0728cb71a8e0f8424d81211a8a14146a484b928fe0d4c1019485125e47649198b6c8973191432b82971a5e47cc2cd8a76823700441d78093023605ec1f3c50b19a5046e00883af0dbe1b8408d83e107ce1b7c370811b09b2004402086550aee14e406c80d70972)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c46442b38cca43fc4b882b32d26232483f89188fcf448c4de47e38c86192425a47a7833606b479f479f879a0f1c49c479d8e0e15023c9c14d02961c622e2c05900aa13bc2e2475b8336065c72a470b899648c4259948127551b2e088942925291ace2578b18869f00041a7438b80320e2a328c019260d18d6075929508ce535a30dc6b50cf5185e01c80df0ef5153e1258341286a4eca291c0390efa1e243d1450387e210421b2c089010e18c21a5c71f0e56453a199c45b0f390c7e220844921d9078e17c931f05a6464c293408380321b7490391e0810300041a5407f80020c7c1a8407d82a6461a030c26905a901161ef92c68087514c84f40418032015491b40378a664e1c0188434803b00b4236898128f2123a00cc0190e1618d200dce7505523fba00cd24b00c2006438589e8803300dc00c801b0eba23fa00dc0190086078c16f82e30eba56d446c4019808a020c0f182df006e01fc00d801907a656d42c588ab026a23b41db9117111e1f7c0418711006e01fc0208081071e239418a836d025e0ccc13c8df28033010c00c803700fa033c02281e305be0b8c1e995b50e22020c01b807f003a0204110838f11620db41e48502808b010c332808303c60b7c01b854f008a239c1d992012b6a148a022c6650a9e0b7c020804505c60d9414a88b68a9f00dc4729693126d0d961de950480870d94021875d142200dc47d81e3010601fc03e8019003a0204067822112a20e3c18a836d0dea140c1e98977076644544d287fb0fce153a281ce89055241b21b2c043006e23ec1e4895083c7020c021803703c60eec28188fb07a625444bb8b130766445430b87fb0a9e48a4097870106ca0db43ae8a108a071d7433281e3010600dc281861b07a6239400f88e68c3719941dd95050d0600dc00e808107a6088449b836d0dea56249a58bb30bf25712281c3bb006e23fca8283d312f5078e3b1858b0eba26ac03f801b026a00dc04189e311ea25141b681e28917066c0d68f3283c70f240978f6107d23dc2041c06112621d8c48a404786ba420a021c76500820114436803700fe006c00e8081010624ac46c83b704420e3c4ab8315008627e40f181332075010e01b88ff00860114023866f0916174c50385f90dfe083c30d90750a063b92041c06101061d8449840838ec20104022886d00c2237403083b7006e240403f807d003a011404080830442256c1c7836d209641ac0f1820f13fe122c5064635825a278a30bc25d15b9148e01b825d04b622aa08dc11b216a0cc47834335a07e09f4709411b8656046a030c0610a460cd430b926305c618d449b4617866a148c01b88e709fa239219ac617006e011c19a88ab2a7623c219ac5230c2e01843328045008e0cd449b88b1078a541433c89050f4e0004b3e924b12920c4c6dd8956866b01843408041008a0f2c31a93eb05be0a5445b81ed066a236231ac61700c219943408041008e474444e88572ab21a9a291c0610c2e18d43328681006e148c32886b311ca238c37d83b7079a139a359c0610d3e185c31a865105c601f401b80810622010c02395350c2e18d429186510082006c1db879f1769194638588c68c6b01040228263288d185e385898e87270f1412e925e85e30ed444a406180c20e4c178448b8cde122a1c9c041008e0e4a178c95100c30184021804105e2277a19ac043008a491490f4061806e1bec030876511fe07b4473803711fe01fc0208045008e020443488ab0a460e3c4719117076e0db4447833525dd13fe000912c8917011402393da80c31d9427f86170082011c030848b1215018602180450002018427e8c3d24aa44b44af4617a3a222643b986fb00fe011c0408327222e1d941c78617133e54ec46c46179136210c021804706da1c642a38efe89ff00dc020804509fe271c3b288f11222272c8e881ed113225a43b98869222e230a2a7c037003a26c4b3c8a028a47000492444ffa49613fc0f689ca89ff00040218045225a25a2030c00100860104022806103da44b445b886d12ed01860208045142221b446c405fa5fa2eca01bc037249613fc030805f118501862a780610dee1bec37c8617127e2514291894e8a9f153c27f89c70cda18d41db84ff00c21a0427383cd128118d627f89108bdb0c542f6461789fe26222a7c765006d13fe01b876723fa017c01b924b00c225bc4638915078e2d7227ec6fb14bd101634086a48727122c49d4037806e1d6c03086350726101449b96971122223c42288431276594c5e08950880b0e4c01b875b0c6a0104023930b120a445c4488845127629c4303848b12a10e4e01b85a70eb6018431a86ef03da0ba41c987fd12110e4e1c9863500c207b401b875b0dde010c022930b06920da420289770d024fe413b87f6880b18d403081ed0082011c245895e8727010c02284fd06d20d2431a80610dde00dc2d39259111e13f427f8891108a1f8c3ad82e903da09cc4848927080a09a434883d1060a0b541c98b21121513fe31a8369006e0184377875b0b4e0ba40f683130d964aec48444fd8c6a00dc0309259111e210c377875b0b4e0ba438b928d0e32558c2fc84fd10e20c4c27f86cb12424ccc48744ff80fe02041c780012cf913f6021804709fe13f478542e9a22e0edc1b683152c9100de3ad80610c6a1bbc03f804701021acc4478843006e) (ReplayFast.packedGroup 6 0x1ef42614be581da2bc25e6c44b29392f060cb8e34977f03cc2744bb58a6e04e25d3c8c70265245647f89148b9f1b9c2e74ba58e664f0a5d0c73d0e7e16325cec64f0cb212c25bdc001067e1b925b7c28d2b452db65b68b6f047a08bc8384b6f96da418c119908e96db08c411f823b20d12d7e196833120992d769b880c296ab052c7174b51846e45525a4c24304412d1e2768b438df222a2470c32311c12aae1e783cd15552c8680e8e9d032a3e3258cc70d0a81247e1e892bb11be513c48f4b139e523ea40ca8e5c96232c440d3819103463902588c0a5031e063472545978532165c0c681931ca90a66588859705312c4672c8f21035e3eb257ac3ff12692bc622a84e89427189431380908ca303c4509415f82be03dc3284add84be2b462d786770cbd020e370808285e3096c1784aa984b60ed4898496f80a625ba54fc45527590a2e1458a9383a207f2548c23f0076051c9c54a898c9e196425a4a83888257ac2604a7981da014c0b186508f1f10e41f994e7084220743c745e5839e179402b84590b9245fc45f88ff29f129c60b0856094bf2c141b68a108b2f063c2cb4a578116502a523ce5b1f4606547914a3583ae089250dc6fb0dee1be45bd4a0b862e282a50bc0eb012128563ae858c941f59b462a4a0d88ce1a5425a4a0b862a2d62504c057048e024226bc6a7236246b20e9c1d30405134626b84d101211786a2285e104ee09f470f45e18bc2383a1edc64b0c860b5c1ed82dc905708fc0a5882b06fd280e1e38a02940f0224047831094072e5c1df8bdc9403192c3218a0e93ff0f341e78a9e93fb27d45ee89f9972e0ef457449f593ea2afc1e58b5893eb0f141e08ab087870f241e183cf16c524ce56383cd15510d8e37d83629247248c001893293e73cb40ca8e6093e3023c045856093df0b2c24a865e93d30f3c50f49e3879e2a824efc3b31101276e82990ab065e3c22466c3c70ff117762ee8a93148e23344ed8a9103da295c4958a7893b71d9c54149d7863a07fa2eec763150511de11d942488eb11d423b45118de6212c42193230bba144438a49d1885e12d2343c6872cd1272e788832f20ad1c661b686f50e31271e7f2835f1e65270eabe889c9383160449f49bf811a2dba4ddd5f7141126c6342868115e126be130909c935711643ebc3fb08291f062bb810f02490bb690983c107962a82006c2a701b608bca0e82ed001a1f5c3e08210934b020418e8220934703fca53499f807203743bf499d828610f428b8346872f0ecc1cb499980ae073c49f49958b5e1b9c37249938cee37d24c7c15d2a3d2626124808092ff09a41e882d892f71a149364961838205924a6c09f0185243622e84e88bd317a48a648bd85c655ca14ec0c1053a4ae21d8c03d0072253470388bd12c20ec4486497788d20ffa4bac71d02190a06333828092e719a42df494d807200f47058e0d0a2e37c248fc32308e522a62be812f256e22a247cc0f10621233e68486c4821b0434ab048a98afa450240fc31b008a4932142c9c30e7e0a1450088a91332276c338963d103e2504a5142859332199447c8bb3050a25d44674285807200f41da828491f300fc049874112ee2244575894d11f24f5446783b72616247a4a6c977113a119c01f809312e6233c8d78699141647444a6497392ee22445758973138525de42b87c9108a119c332803f012600f42df89ef0cea237c47c86830502233c97386650d4e12f496589c2850300e401e8280850b096c14287c911224d4a4bad50f13b525ce45483b512562eca36cc22f06be0cb49e4401980321b624b7c019188125a600c8f0292cf006463e4477803211da4b1c019177d257e00c93a88417006410544a38032128a4aec01912cd256e00c920a92af0064b1f4953803257624a8c0192ab9253e00c912492930064ab549458032450a4a0c0192ba124fe00c953e92770064a5c493980324fba49bc01926d924d600c933c9263006490b492f80324822495c0192551249e00c94689243006489f491b803243ea48bc01927d9245600c93f0922300648df490f803249f2485c0192421242600c9278920b00648ce49038032488a480c019240d221e00c888688e7006423948ff803246f247dc019236d23d600c9152806b006401a409180320242478c99307960f145b043f587ea2baa476c01908b6480a473c08f090253ac0fb841891cb03ac5d2466b8cd6491a471c3c923e91b0e11886c291c31b8c5f448958cb6225246fc74122b5219622e886486b308b41ac47e7827a1f9a080c101294d237618d8080806f114401b48db81d62382031c2bd00c52366116953891ab13c495345898b122a22468c00116bd232e00092c4918f00049f9435180020d421a6c001069900160268004918700049cb48bb80024a5a45bc0012ae922c63319546915719d495a48a384ce503244ac64b253d2216a4191688aa31c342a846eb8dd6569a43ec73f2a6121d6377951a90db1bbca8e40ab8caa02aa434c3f726dd1ff600c845f04a2488a3f3c0ff023d149e00c828d268e02744b395a2872f1dcc88c831727ca18e41cb42b380a6016425987e70b1a11c425a868f13c227b43f3805900a612cc2c68471096a1a5433e86530d8a01dc03a807900f626b447b89dd0df249bc44e8899108a215c3b986650e8a0acc4eb85fb0b7a1014aa381dd05be)) (q (ReplayFast.packedGroup 6 0x3ffc072902e85f7337c80342f785f60bdc0484e3381c603547534e2f82e216321d0c3a107b138b61248c1e9c531ca43b54e1b83ee264a70cc03b24b9343602c94ef085e3432709c0f710fd383e3408a1b11d723ac3534e0b8cc6199c2ee4c1f93ae081260ccc1f1831368622f90fc9a5b07c42eb4cad838e157a632cc652b7927be4f780a6994b34b46d04c6f995a32920e2cc6f038932b6656958d1ed533a667495a09c0f116c2484aad955a3fca6ffd0011eda06547434df39d2606547c04d69867e09349cf4cb5996a35a26f8c93506a137a674781951ef137961ff89269bc707541104d9d88ce1b1265acd9d1dd60cac76b436b86d632d26a9cd5318df03846374d058cf20a6a588cb111a0937561c280809b9f08c483d4dc99b923cac72f81ad1f9137266e78dc91ca1373e0d381a11f1537361da8bb283af075c19281d905ad2f862538be09b97116c2744a47948e372c0c7818d1c89372e73281a11e6537260d18e9a9b8f187c0484dc5832e066c7244dc389560af42fb46d981fe1b626becd7d1f9a06347c84dc1a0363cfc0d18faa9b1f3fd40d18fa298cb31946c78e569b7b0274061446d892200b423690949b7705f42484af592ce15bc57a4db78c02300a6dad09b1fe606647af4da98c8a195424349d793ae0d32655ccab2029275e4eb83489b4b24d41a64da19e8a40dc0d28fae9b3b35a4198832d207d36561a683490dc2357a57ac16f0ada2bd43724d3f9a7e43a2639c04d18e5364e7fb86a12045364622b95689b1f06647554d03811e340a6c6c051009a3cf26c5c089010a15926c3cb6d18821df2677c03f007233ba681c08b0ac9338e6968ce319d133cea9e8d3299d3340c0cc818d1f7108e66748cf3207e08e48474d8382c60e3a6c0c251142d35f60c881971e5d26de62289b69af7052c8c74d77848628d26a2c2890522197a65bc6450cae0a6a655cff30d42404264bc64925b931fe32196ac982b181c3008c1498f332ac63f478f812631e465b8d471a8a1e3c64b4d6d8cc64fd4a104d6b88e612d26b4d041210e0cbc7764d67aa0e3d7a6b0cf6f21560d848354d5f852645225a0d05521ae16e48654b3f8d3e2d043038b3e82371a8408d42d985b2197425a4d5d8766296a6adc445087e43aa0c1c1831d863b1c1958ec89ab3356c6ac8f0d065e41526adcd59065a0cac76e411b823641626acd04f1e020cc48574d4380a2013c0258e789a3f00ac68f4cb99972350a6abc197032a3a6a639c05118e5354e24f81c498ff31fc75681411d8d35466a88191031a3d826a8cfb5032e3c8a6a5c19f03323e426a4c22b044e2db268ccd491a3133a66798ce89a9304fc0a58f5d0d423de2677ccef1c3132e60708cb89a8732e407280dd1bfd34fe0cb8fa09a7b065c78c4d3b9fea3ffc0d88f329a6700b4ad24d31a52a12ea0ebc1d7064934b6696818d03263e82696cf2f03323f52695c1a51e7d338e3508ce29a5342a40cc8f669a4f39d47a281ad20410c7e21d831e9a4b3ab476581ad1c65348e0cb8f729a43348485b8f8b06be41f2690cd211ee60d6c7ab4d2186ba0d848374b1386ba0d847f340a59626029268fc02f02ed346e0ce8f9c996332c47374d19827e052c7b94d178b66494268ac1a31f4d338e671818d03263e72669c04d19a5344e0ce8e3e9a1b075c01a47a79ca21e9c7c54d0b81c61124a124ce39fa606647954cd5807e038c6714c41809a3352459cee11dd63b5c4598eb09623038462040a5814a2c4472c81ad1e4133866708ece9a130d6c7984d0599223102681cf2303263daa67ec18d032e06647e545a581c21692655c145195533de72886a11cad32460728c9099e708f411a823b19ce4142677ce2d0d4238a2674cce519cf08aca328b6c99cb08dc11f904899c71104a124ce19d8a1a8476a4cdf9fe21a848064cd78bb62e6266ac051009e3d52669c04f0096390a662c04d1989334602b82430121333e6678f4706623dba0c1c183065a0cbc7ed4ccf865a0cbc7a44ccd9d12065c7234ccb9ff63edc0c68f66999333247da81ad1e4533260d381a11ec1331e325826704be3e7a662c04b1c812f3611f8bcc98ff051c0a2813d1e69182e308860b0c0a31fa50bc053142d0d0e1a180c2998708c47f248b3839622ca589cb111626066c0cb8e3e997f0efc55b4cbd83ea0e041a44cbb8492093c1a4438780020e1c39d4cb99972036c0718e1a997337ec06f8ffa838b071473280d31bf532ce6598cbb197132be6578e6e9977037c06c8de2997337fc0698e6e9967036c07180d51bd132c679f81af205d32be3d3901a995b06540cc8e849957052c09f8eb2994f014c073809098834d649ab8e80978331045e08e30994b399479981af1ffd071606d80d51bc907060e081c50121315e3328c5684371a0491d8a1b043532868e984e8993b48e492c4c9b9d9e3aec0ca8e3899330d7ca674c95819603ea649c5c10cf505260a281489923035c737421183920842647c67b1299322e21d90f4991301642268090990f09ec05a4c6180ae3182642c0e101ca40c263ec279016931ce0258e4e98df035c06e8de2801b09ec0064c65833a06547d04c61926a00d40e7835098bf06740ca8ebe98a706546fc4c47870a1daa0a4c149027a3d02621c13f029a3af2620c19503363ada61fc1971cad30ee0ca819b1f212fde0c68f7297d3) (ReplayFast.packedGroup 6 0x1f8244ac56d0ade1cfc44a88bf03de12a46f248958e7e000427193ff11ea2bd23a7c4012c6e32248f784b509c619f40ee92650e9d1f865ea8ae30f162e3a293c3d91ec1148e2c680d50316042c71781670af61cfc2b794ed024a04ec0ad852705be0be418680a11a864b2ca9d84bd093a125c20088bf125e31cc1c383e30fc227f48298523218a38848d9803d01b6112ca1247e19d6a2d4475e912f15c50e1e3a1838713ea270c4f1452782ce31fc7b083d9169e350a19ccfa714160ce43f0874483731a0409791411f6606e21c3cbdd07662cf2138c3cd07e903562c680d502fa02740b58ce504e230f41c29127070e0d244eb8da523aa0c74afe85b707e2257429385c9270a2c447388f951d46142c5418c9a84e3339406a856f02fa38bc0b3857b187a350c31a855504e21a7431a89fd07b23bb2242cb0f167a2ce41e383f484e302fc39f957f090a09c444a46359be20edc91a4485817e1cfc2429293124e2ec420486351cbe0e2c1f74df1961e0ed45194271a6ee1214a2f82711be9350e5ae88cc99cb15bc39f817d1c5e33946a1869d187a0e141a483d9051a0fba6a1cd95070a30f2672c0c11c5e059c2bd8ce5119b304c4668bae8aab155428285071e1533960608e2f16bb2c741d98bae88c30e2c39a846093c72f6459c950515c9035606a858c82eb0c5c3bb40d581e6127c0be809d0e7e15bc2b6849d092e3eaca3b817507fe33947a48b5d03a207546f88d4313c630f428285071c3a38dc76d8f1b1d9a3bfc06a843d16a9278e2aa82671c5e47ac4f183d91d733c5c86f4ce5892e15bc7d59477093a1cfc079849f02fa03046a28d5f137e2efc4869337086e31cc6728e718a0a141c71b8ecd032a3ae2672ce711f2a3d547518ce51e2d3e56768850b204933969aa8c43284a33941ef8efe9d473e540ca8ea29f571d9461e4fa7961e1fe459e4e2d851a38b27d1c143029e3cd27bac14b027e3dd27cec25111ea36741884f939f5a068c7a14ed59df240ca320c6b5061a3b521c3d1270c821b5c1c34f8d82462484048824909c53dbe26683ef1c3a1daa7b0c3ef178f062c0858bc6878b0f148ab4f5788aa53e270ec4cf09920e2a706c455091d107620e8a1093871a044e189d8997f1a7456e47278e4e1c6c37249b9811226e23e0c7c1114651aa5f6c4710e7e1a744ab8a590c4a186456e8435270a1f8a52cc9570e7e19ec05c8d5f006a27a4adc946b0f8129263008bb2942732fc5f683bf1609102e50984e303e607e44938091081610a423049ab887e43c2408c6d50dc626ac8d0953b1146295a301c31d0246020412480908a4731cc0328dfd1fba401473582370a450ec61ec8711077653b463981250762075c045813b264a18b45b686031eae47ac7068f231022177444e8877108a2ecc8498a588c072c145248e0d2162180c86d4a499c1617745248a4f0bf6086a706ce0d1c3a09f48224f57a16241e41af8f829c1b09ec13b8e0c9ce339c407080d51d0539c67fe80d71ce13d560cb819b1ca53d361488886997f0f34582417588e224fc493856d02e92f1e0c593b3052924ce65f893285db27fc1768b0897032f1c5c0801f18952f360a78bcc9e9303cc6de4f4782823d02791ca1b0e993c4e50393ac9c2b09a41e88e149e1f115422783fe93d302049ff86e308ea15da138c65f013e09c207dc0bd01f5278e1e389e3076e27a2786cec517fd3c0e5438a6d0bba29144ec84ed0df2169c18c92989df314148134ef5a9da39ea776d0c50a0e3c22271d5fd0101137627184dd01213b960e88ee184923e7a76fc26100693b5e39f91ce9dab03cc4a64881910230e2767ce731d9306b47a14ec7975a07b45b34ec58126100406088409d8703cc5ae4ebd96a22f5275acb5118e134f669e8ebe9c3f038406d8e1e9d570574b2c4e0788ae381a6e9c093088a10e46e9430780a60164259430186020c1c0484ea78b723402403c46729ae201a71ac42d00690b0e15b82c30cbd34ae24f80a4999306a47354b9999922e62689c3f30872108a4f9c4732b990a662cb829913e606646894ce39f9e06347c94ca599c633a46528e351c721a846954e7f92ce2ffa1fac68107e9007605d801c9cf702dcacc4c9d81be02d263ec0dd18f9165e0b3859696a319a464e49b7828e2d4245ec667117908b6116937c816326dc0584d5b8892356a672c23b19c932460708c9098870514621472588aa1c9272dc22d1d6911a623496a48667166c1994e1b8c4e386a46ac46f11a9148e06985229c8b1a0c97b492f8cee24ba1bdc23706f5255e39f895692a700044a949418e7e250249cc65d1271348e69190b6973339fc72281a31cb5182673d8f5c8c07464430486031731122eb3b848b1c8a065c7324d27879e0f1c4994c3f9a4e30ec61f4e9da14256bc7fa4e9b9fe2051c762421984320b52327c64f0cb212ea673c4cf012108e667382389d273e6c7d085db1eb13a3e0608bfe9d0f10ec8c84e7988ce42b4258472188be1c842b24e7595160b8c57442d98d3a0b62737c4490c2923c63999330877b23c47378bef077a2ea2737c8f115ed3066a7c8413226d305660a8c189cbf100404982d1059655fa72bc1ed1709393e8d691b108093926871960f2141391e321864b05a9390e53082e3159138e681b8fff0d4240ba71acfa31f5e1a847d54cdf99be038c07090a899bf))) (q (q (ReplayFast.packedGroup 6 0xa3401593b885330a640c8818d1f150a667e481971e5507463578640822f06440c68f8e815303c46a2894c80db317c71d405f80da017c0498a0f0b1a14146ed406d92ce017e036805f1256283a02fc06d00be02a48f18185030e53b4a518298815301b449580a903a205f40918bff00be0ce408b8a7726160c6ca76816d0e82119c1a2849127564edcb04434582460c9c26484cf019e024473d876b07021c447c680812b2e0714637824d04f631944158e00867324acb1e8bfe861338046298dea83a3017c036892b015253b40e88c55165a29dc1db90131f0a065c86383d1264e2b5a16bce9f1f1e065480f41d1815205f402f827303a243648098e23029a036c163c1bd0f561e1c98d41d1815205f40368263263a24ac3a081d123b619e416f8d4122d612f43a18c551c1e31420e8c06d12562ffa062c74107a20be495d83ef052a325c63f8add14d102a602f80c50152074486c40c580da0c6c8938c3c815301b449580a914ee0edc59640a9831601b44958e8e80db017c03680a92c26283a054c05f0152404c0368fc5030a53b40c68f848153017c03680a92c260b5a054c05f00da584c062406d858e01b402f8fab01521dac1c288c7262e3bd4aa740a9815201b416bca77076a2f22163c0a900da059c31a8bc9165a29dc18b825b073a1ffc449911683a3141c78841178cf203046a084c9099e241404881f526c102a60368d331a3e02a45ff80c10cf224dc0c5801d021600d2054c06d1a3e283c02f8c3d0eca2ffc06092ed0cf2062c08581772a9202a425e91d905be075c1ec8387218d01b602f953d1f560b1c08b8c3d070a11c42b886e327ce449c04093a308e215c43718081049a24fc0be812303e60744036867b09221174673406d88e221f4949869507b2320c03641179f560b1c02f82d7187a18d4a9e893f068a0c2433a9293067205f408b85548673017c7d582c705ae24fc1a28635187a0c2433a929303165884a7684cf252a39ea08bc7252946045a184c93f08e215c4a9e83090aaa13dc36a86e308e204940be808d0116056c247849127ce20448ba8f6f11460f62184d45f082a022426494de85af30f431a953d21b2404c16b8507029a3c440b5817d29da04947118f85011a056c06d8411037a4b043d693e7106a4ddc4ce90d4858f017c61e82c7070a05ac4a9893a858f017c61e830908e215c4367893f04c20ce41638345982615f45f9430980be11c42b886cf187a24fc1308309067307c406a899310ba56b2184c4710ae20b1ca6c8b5d05af433c28290d8858f0304a9d94c9031506e630388ba836f181c34096bb068a22741b4885728060fba08eca8b148a0f0452a405f80be24ac2c640d58cee34b2062ce8f030d017e02f8187030a15ec2c694c3174253b42b584f703ae30f408e80c5037206dc1c280d4836f13d427b8187017600d405f8c3d030a1d9436a86e307de4f9c12885f906224a4c33086750f8227a430181dd0c3a06dc138d00f1ef606347e041b9a70a0292062cc3d298613dc3b281d709ea1b5437183d907be1a749f389570bf2031405f80bb0cea00d43e0812313d207748bf8a190bee06e41388f2317ba1aa45cb4271913a226442287732a865a5c5ea41b995163c0c52a41b7836e16f441f91011e465abc5ee41b797aa0ed42ee40c5818a2fb208ec18509ee30f427a856b030e595c05e80b9006a098408e80a5093e12bc2558f4d15a20fbca6c8460823b1d9427a84f70dc60f641ef869d15ba29649f340d5871a0492062c45d177d01b618883ee80bf163406a818b021638bc0db81670af615bc0b794ed00be0c9c0918fab187a0e1408e806d07de0b7c0dc81d7025a03141638bd5177a2f745ac8bd90cd21be409781b51c9e3dc46fb80db105506e64a7867512421232036c3e31c5e0eec2bd81671f5601b4062c0c517ba0fd45ec40c587aa1fe4545406d9c5e1cfc0c594ed1f560f6434e83bb0af6059c61e8385024605bc085827109224edc64a840b00da0b1c6ce8bbd17ba2d645ec80c5037109c62bd8167093e125c26784c9038a31cc048822b04e20b1c5de8bdd12da2d645ec84ed0df21a040da88a90a9a1524a1242c7876a3c0c54542718c4e253a08ec11d03af280c5428bdc823b298c1ea8bae80bf03540c594ed021638bc0db857b0c6a049409d83092c7a017c08e900f218a388455980db037a127c3d790c31032111c260411d9426280c5ee827116b1017e1f183bb1c5e15ecb1e863502ce12140c58a0b0ada15bc39f811d00be075cb10405f9c5e0eec2bd963d0c6a059c2428a0b187a062c08e849f1aa6017c24781d78cc219d416b405f87b21a7424b810b093e075c9928727097a0eec2bd863502ce1214505812502b6022c0468401061a11fc12b82c7152637d41d884fb26321d141cc888f00be2d62186c47f23d10c260b38d4285af0ce41cc933b07ea2f720dbc58d01aa062c2918123266e00040b3857b0e7e15bc2b6830905f21a7465f951104be4f5414a8f61178e0a6c0ee81ef067e07d41dd876b0cc2249c37287270dda1c1411282d716da031424f84ab019632e462083ff0122304c20084370e9a227444f88450f5216fc0db89d518da0c2e68c9424861303540c58523024638bc293890506121324965430981420c2c18683090ade059c2bd8c13119a1d0c1f4876b13fa225454f840b0e9e) (ReplayFast.packedGroup 6 0x16646d487f31309002600183ed0032000c1f380f708b616743228093080200240bf80258eca3282004c01912d200241f380030b3a195c370834d0eca384c8ec81fe8033191400183e701ee024c200864d0cae1b8400c89690012149c4329171115e1174123824d194202040bf94af07ca1d7416a82ed291d00661f385a1000500261f58003812600fc37085af0b6a0f8400184c50e66006403d80550092015c02c807700222f341b58dd3004a02049a391f704e608a42cd888d001232a2114c003098a1b84012808123ee09cc2d785b5268e0f84399801900ae0dac02c8dd3012600fc024805500222f343be87ad00a606f43c74025800613141f087330032015c1b580591ba6024c01f804900aa00445e687790f2e35fc02c805700aa1b842d785b1152a0d3ca578907123a24943d88c591b3236cc4d18cec803319141f0802502ba1d9c001809308020f9c22d80f906661af4650817d160e006411443e792ce1d9c1d7c093080236a45ff436b86d608fc1198d6286d736641188d728453242c067836a804b1d9c2628003152a1b841a780250cae0f84199885d12d207fe31a80930a163372012c0030ece024c2008da912ce3c344a440038dc200942628003069a020404984010b5e16d47628b07024207fc03c88fa800700942d785b507ce024c200802510820ebc0be91f907c236a42cd86450cae0a5c53b8c5b098a0ebc0128093080236a442080f307c22c1c00c8bcd00221ccc0be91f90d9a08e42cd803f0b62558462794c504aa081c1f7875d077608a48e586e9113a1114426800328490ebe01285af0b6a0ebc1f3cec504050ebe04983e7004a131404984010d9a0f8439982390eba08a41f783bb295e36a42cd88410e2200fc2d883af187606143ca8c57040e015c4b38c4f23961ba444e8445109a248c6bd850b19b1315e1d7809308021b3411c8c37012600fc2d78ca31669131639b83e0804b1d9c01283e10eca21fc2629138804b19141f087370ece1ccc04984010dc216d40128c570102320c7cf80791cfd320e65b817d23f22ffa62bc0250ece35fc73f402587c21cdc3b386e10b5e0d3462b80251cfd315e1f0864518ad316e8f98d2e98af062c32b8297270a02c261dc145029633621f0c093080216d42d987671876149c1f08c5718b621946d48991124e2ffa62dc6e10116093404095c298af0f8461d85270ece1b842da85b3069a5214a578919124e2cb261dc4d902b630ec1f0c18709b2315c09083e122f20daa62bc76709b2310c6bf91950eba521c02f4c438ece024c2008da91885314e1ef91109887264473f4c3b870a570a61bc04f009a33d2467c69d119d2fee03d807509d12fb611d8cc297d3157c02f4a8f80f601e45474bcd979a34d40a08cf0979b04fc0a58cf8978f428c28b8f6697634b645824ba3847e08c411b903c92db111c4b64b6597d21faa5afc03917992d460a58b5096bb1cfc8af420198fe0a5464b91a704012d460a0814f1e8106460c881a3032e3e920c8cf3503223c925a7cd511b1e3cca5a0cfb1031a3d72568cde9201909c61388ad11a2a3cda586d00506be3fa2571cea11876408256ec08d011e0e3a568c19703223c9a551c03308212a36224844719152a164e18f751e8e4022541c295240a0a6a102ca932356081252cc54928a5288616586b28d5f1bd43574849909235847bd835f20e5282e53f82e315bd0abe34482ae940710ec7b249f5847e373a424cd6106ba0d6c7a948479d663b8c1b08efc8d5f1bc45d145eb846a08ec11790388287310c0a14531806a243c42344c78a62494a0a4c8491661050e0a486af02863ab2229c6a1098d0d9622985eb06c9278e13c81e693ab3ff4389900093973e043508f86938705347d1499d945628e400f8a28932743148558713219125b621e844321d515763508e968ab715742ad80908c3b18746e3491b9a123cd2486cb4121a241dc66b90d691eb2d7c76c832b1df923364a893129177111c2a9486fa1b2145c7c24859a9162842424cb0d003e2bfa3f2c68904b221623a8cd81096d144e289851b1f050f2e10783cb0d0a16a418a86f90ea221bc42487e50a360d9a454c6fd0e022e8a3a8c68907960c5497e875091472a8c88b8a20913f181c2ee489598d2007c5c642838cce0b8c12c828290fb181c6b64873a756124487c92308c3f1a54215861d2bfd087610e861f2ad920fe72b8c5a8aff15fc612483da1aa434c28a8f7e90232fec0f68b648ff31a5c10f85f68fc307ec61b47c18796393a3d4c83d0d451a4634a956c81071a4493a80828e9f180462b47438cca1a0457594331122223c42688430c0221cc28987148e5f1c1437394088e4f0364ab247238e020c6443843c5a2360f12246c9cb2165045e2468117203d1bb61a28fa903623c82357cc4302923b42354c03b25aa0402320c00128b1114e22994d1141102b613780ac8c07246c2bb45bf9f86430c0d18f808b7b092c0fe4299853237022aad581153515364688d331b49133e2678485034639522a4cadd04be51ca293c6cd0da61cea291c4552579136e22a9568899f069c242448d822e3e4a242ce9f1f9606847c7446189624dcc259441588b22822205cf5509b50f561ea819115190f567e5819b1cc1045e08b8cfd1e5a067c79443b181f21aec48643878e5e1c8c3724345834a06ac79c433996de)) (q (ReplayFast.packedGroup 6 0x14a43b485508a5314a443c815726664f0c34a93332392091c294887902ae1cb42ac896f0c9e14d22acc4b10cb21b92294d333174a14a427986db23921c3434a95f7010a156425884b30c9211cc10f80a68ab349a499986b70db61b3c99991c90d2a572c4df84670cea12ec30182c912651546999845f2392091c38686952bee155c91885592662134404884b10966308c32480cb0aa2500436785d6944303cc061491fa1f2247a439c4cb10e527ce23389f29127224c6bc4a0580a601641838c1117f527de21992b293e719e4301492da2f2062242ec3b51451150e18c86fb17bd09965988b1f0a860bf4a09943b1652059c0b891df162a15f41e3917d04ca28e22a1c58105f909962a1892d08d6071c4f9953b0182595c1fd84f7124e56ac13281f110b927ce2359617258127be1f385051377409c75281951f2d1e9e6578d570f4d25fe34e897e936708ec11f86a486030f8418049a59f22068475046579f763dc40d08e888a6b195c29a92da8b0f161c3a249a38636375219ec8d102f24bea084c109026a4e4c19e499b8f661fb41bb468f8d1e51da1a0c34128a5261616681cf254125d6196954113450cf6294833c92d3117450443738c220dcc9a54211819e00d415082108cdf1ed433793ba8d9b528c24a86cd270924e606d80d31ce5103620691db07c6513a206c0c10cf2259c131936b12724bfc0b6840d0069259e19181692515253612c82e31c891ea634186010f525afa499c6952392180c8e28de28bff17fca2a873a925f45340e791972bfd1f2e09788be8caf195c916466d8246275a23fc24308fd100e22d840284ff19b49a987cb04fd249602a92709247195c09c491f89762f94258474f8cfe1d3a48ec81117fa1d8c5f941b98dde06e4a33481190222eac4c2892b17e120465f987671021237e18e88de88ff50044d2426584ca3b7a23cc47f08f2180a483cc1726fe48c21e1c2452aad0ebe633857d18590c061e18932822f045c1d7830091f711cc566803491c713cc10f8332899f0f3c2674465878e119246fc1ef010120f641e8af691970f448f192bb289e05a40b68e3511c122fe37a8ad2915f1c1c48786b88b631c042d847d38bf218043e9486f86d221d241ecac7003e2ada289c83d0a2621ba430d66310c120fe41f8bca915b1a74030400380062d72454c003144108160018204898f000c26340a9800602a21c3c003070d21960018b7a8c83000c320430d80060c320e8c00303a121060018d44905b000c76b482780065102403c003100d0b0e00182c29047000c76147f3800627ba3f4c00317c11f960018d5e8fb7000c64747c38006247a2f2c0030bc91ed6001894c821b000c08647b1800625d21a5c00306951e56001957e8d67000c359478f8006237a378c003117d1bb60018bda8dd3000c41646e580064772251c00309451b8600191c68d37000c34d46df80064f52369c00321c11b3600195108d7f000c96746b98006232a04fc003013d1abe00194d68d57000c8a744a580061292354c00329c10cee001833a867b000c19e465f800650f232bc00327ad195600193de8c9b000c355464580064dc2053c003014d14b6001852c8c07000c32f45fd80061b922dac66d0fc916ce3c994248b6316a43f488e28b5f0394ab344c5898a28422cfc1b11e69163e98081fb0e6a0d22093c825024d149e23895cc89bf0f34a1b44d983363dc2267c3cd155d13166338b8903da2f3a229c6f108a501b6036959288a719fcb5e43e787ce56740ce81991ca50f9e754903287c31d1c6934301822e0c043768cfd1e510f5669e8ed2875f067c376419383260ebc0d5819f036639621d7c19307aa3eb40d38e7283270ebc0c98cc91f51064e0c9819d1cb90ebe1ea901e86d711242294175876605d2041c26901050d3e0b384ce868b180c8954333860e27ca187c73f125d0c060c9834485e30c649f142ed8dde1aba114c6f91151087634b821c83ff11e426d40b18e7e2bd2049c6d71a19009634a8dc2802319b41784003800600940088093080226444de884102f647e2001c1ff002202c40b08025000630820ffc967004a0eba058c4d912ce0094008809308021f0a012c1c7002300440018c3c802308a400880250c9a016432a80530b1e12ea012c02509be02c2012c003151e016402b80930da6193401281ff104e14146b789ba845340d400840b180b2000c54787db130a015c2d889a11336152c6b7401185da166c1768093007e100432686450b6216cc6d48a971bb20ccc622936508a222b41a78559002202c41b58d4f1a8e33c411484c1009a1afc1878301104603ac3da877d12622f321b5c093080236a40588011007e1934322836b04521a7c35f830f06021ae407587b5186e24c45e692df1bae0664683436b9bbe06646884333a9221644176c7690666165404984010c8a47c432a86df0ae2000c2d885af0c520bb21a7c6df22410cce04984011b52000c2d885af0c52259c176c1ff0453000c2d78c1d180107fe04985051bb900963ed8003151e016402a85af0b6226cc4fb8a050bfa2bca00cc0f908b624c2004c1470d51000e04984010c8a000c004807b00ea00642cf8c43004a002400c80030b3e08a200cc009000600640ff822982f647e44de41ff8126100400c80090caa19142478990803300243ed805900aa000c04984010b42) (q (ReplayFast.packedGroup 6 0x2ae43b48ac3078a232c55d854b09da234c0e386f3157a191c1a88ac10a22139420781230706295c0c2834d0ec60e8413a44e580020e040fc8757289202040b784f8881f165c2729621081e02fc02d4351a54a21f49fb831303ba10041a8808109ca048c1c085968c8f1da456183c511962aec2a586f30cea2b04a10887b2202191c46448d38ec62b1c4658abb0afa1d8c563876915861a043328aa1078a536c1db8a1f2a1e2ae2467c4cb2709232e55f8abd28262ae2464c763158d0f165628767157d09761e2825c84c30984acf4463805a00a405c8462915f2cfc13248abab66061a3f9c0ed0fe5229e1e3801084b70ed412d827e867b0fac1f2833c8417082c20648a58b0614a2450c6ef114114a62198528910f387c7ff80dd1c0121e6223844b21e5029e329864b01da029a344c1570e11097634489fa8423342c353417584ba05d2010c02104211036010840c9023008447d47fd804222ba3f1c02111950066010801882bf00840af47c3804235aa3d4c02117d11876010861c8ab700842ad4531804214c21a2c02106891536010854c8f3f0084a37405f8042017a26ec02109b91d5e01089e885ef008417b4755804255223a9c0211b4902c601080b08e8700843e141c180420702396c0211229134601084d08e2f00844e04709804223b2375c02129c51b8601087fc8d3700845774475804211d2345c0210d151a66010895e841700841054693804222aa251c02109451a36010895c8d0b00844ad46318042255a2e2c02112a516d6010894e8b2f00844a2458b804225022c4c021127d150e010893a8a23008449b44f9804224d226ac02112610c3e010830e8973008449544778042249a239c0211241118e01089168823008448843f9804247ba1ebc021121d0e2e010890a86af008448243558042240a1a1c02112010bc6010888681230084239407b804223fa03bc021230900d6010803480b70084048405980420e2a02bc05716262c3202bc91b1e710156333894c80a7311c1f74049a8561d12013c1ad1e59008e0cc8e6a8043016c0118021004e01dc4bc895503da011e3b38a1080470bc403d805300ae012425e8021008e008c37c866500f20b7c16983d100b21a043a4889d10ae48ec2fc93c1004e01542cd85950ece144c1ab86011d2604bc4ac42f1809212f4010804700461be4332807905be01ec02b80530d3a2fd203cc68111d5016e03d805900a60f4403c805b226d01ee03d8027038e012402980550b2a165a03dc049004e132c03d86c1131901ee010874707b2009c1aa8581008e009c0e3802100a601543cf82d68047009c0248595004501e6024805700a60f44134849d05b901de02484d5004d011e010857d0af6008c013c9bd128e008402389ad0afa30f401389dd00ee05c44b883c712f6226488c816700f2015c029854305e223dc12b869d169501de0108047135a15f461e802713ba13b403b8947261a0c5418c891912e20f94b27407780a6015405283bb128e30f401389dd008e26b4010857d12f6226cb0a8313113a1f4418c897125765a3447b88c92be21d944f0407583ba25ca023c07700b2015403d80750a7a011c2e289bd008f011c024407993ba2324346897a80eb012402385851379011e2cd85951249009e34a805900ae4c3a011c049099600844c6872d10210086011802109960122011c0490042166c2d08595004e014c02a807b07ce1044282855913dd00864f6805900ae008c010805300aa01e403d869300ea1d8c3b0875d140a18c42c4875702ee02941f682d3008e0bf203ac7630686012403a8023004e01ec3b083d309d228142c58b4d0ea613e435c43438ec20d0c3498049097a01dc03a805900ae014c02a807900f613a450285890d321d5c370875d071e0f5c4aa892911ae0edc42443d78cca27144a188f30f52273a1a1c3d700b6280434d42b3a97a4e0446c404980920acc1a1875d05f90c1e1d982648567012418382b30e221dac3aa805900a612d4233899086af3734469404793c227744a3804711ed0d564b589430f1623ca159c0490ec20aca1a1c2b300930c1c1a183f90ece15ec8fd889b1086227442b884d0dee17642cc859100b2015c024805300aa01e403d84630d3e199431885810b06273c1aa85df2bd21804ac38b510e2a0b7c64888cf06ae10f447788a508ee006a1abc8430dee180438a95e90d0a1d0c28883570652145c25c8f4488c70c1c2c085b508c60164029925b139116d6183834307f215ec37b85a9131a016402987092a1e367446b85b511f90fe63b183f9060d0d0e3b48767060e21e4349834307f316044e94343860e0fe4377834287f316044e74343860e16642bd807700ea016402b8023004e014c02a807900f6244c2c08a890fc6283434a85f3279a12d449e85f90cba227444d83f910ae210c20886eb121229941a187150e2e25b49d989c3180a014c65980490d0248ec4d988a72ac9244e2bd805900ae160434a85f30bf224f444d88431266244a49ed6bb26720f344aa4933a9ee250a43cc581138917162e285688e5b016402a8cff124a57bca098beb134207b449e46ffa39216320dbc663036d011e300805700aa083cac480471eb51a1e1c38ad48c9f1bfc343463b89de1cfc38389948b9f19d42e745d7830e18ec0c545599cda06740cc8e4c8aa31bbca0f94668a53) (ReplayFast.packedGroup 6 0x35546d8833f10ca14b4390413581d24702073c0ef022a028c0748d3900e636ac03f8d9f008233ec64680e7032e06640678d9b1b5a397c4548dbd0cee58a208ac0e91a7201040f48cfa81df03a469c8041022633ea074cda7008233ec02685ad0b5603a468e810701de327c01c80df012e1db43c2951881df03bc0bf8cda81df01fc6cf80731b56115c0748d1d01de364495e857717fe164c08a40ef807601fc6cf80731b56115c375822b01de03a468e81611b4e010467d804d021216a42d3847d022a164c5388569029a4f842958711189e4ae410e861d28a229dc56b8db11aea0b849d04115808233ec0d28dac81d301fc6cf80731b5605e466d803b02c2115c6d3804119f6013408485a90b4e03a42c9817b0ad2327c38880df0e6e2e9414f8d8881d301fc6cf80731b56115c0208cfb191a36b40d781b11982366c074943f05961a74442811507ee537a039cda700e634e40d0813506aa111c0208cfb021205e468e81a51b5a013c4198599068d0d5601d803911ae336a0d0c0731a72010467d83551982068468e817902690d560208cfb0a2a108c6d640739b4e111c0208cfb06aa336c0398387833236b2039c03b008233ec0ca8073198220741a0838686ab369c0208cfb031a34740be8355193d108e0208cfb0a2e0e1e2558da286ab038c22380392a4e01ca1a0c5ab0b52145c211407f80fe14146d5433b828a34e214fcdb1047e4e8203fc07f0a16336a089c18d1a3901fe03f85ab0b4e044c6d88445080d08be30a87110805054e42a87c6829b49ec2b0411380fe16ac2d3840702ba16b42d38071088210e46d38da308e635d40a28d39022603dc3df8a190f6635540f3827911ad05160208cfb032a06640a68cc080ff01fc69c8145088210e46d381531b4507a60ca8cc082a7010467d819502ad051e0208cfb0b5a16a40ae869b141236245eb8d64828b01fc69c8805007e01ca07ac5ab0b521082039c04119f60134084818d032a065c68e8cc11b361e846ba80e100e608bc11e82351aca36c44c28d5480ff202401f807f1b5614240278cda80ff203c3e28113101a1e244028809007e010467d804d021216b42d5807f1b4e051c06880f501d203bc0398d751982327c0a2823b046a539c04a8d651b123554139876d068203fc66d414780fe369c0b0880f0f8a044c4048813007e16ac2d488ed100a203c0208cfb009a04242d485a708a2258c115807301b203946608d751b02334426a82491b6235946c484d31aa901fe0b0880f0f8a044c40488131076010467d85a90b4e03dc22d859d00b615a4538822b0e22143c30a8d131b62368c0af8a0900fd044e0208cfb0b52110c2208445087236ac6d38db11b46058407b896902be01fe50c80519aca36241168d54809f010467d804d0b5a16ac0bf8179193e347404b81070ed9010602780410a16367a020d179028e369c0208d750b52169c1aa8153268a466c0898051104a1edc03f8db1047a1124350861280ff00a4017803119b6323403f8d890ea608ec0f4829f1aa901461aa919b022600a40178031268a054c2268d1d22f2336c646879b00a236c403f8d890ea60a7ca698d5480ff13cc1c3868700fe0cec386938c80a30d549a2917919b600ec0208d75028e369c072823d00a20cba1aac0411aea042469c83550f5e20821aac1471b4e16ac40b835525b6143c29995171b4511368bc8cdb298e0cbe2838daa828f051c6d5832f1a7201f4916917900621c940c4432f828e36ac0dd94c7245a45e401887250301053624f8dac828f45e409a404fa2f2336a020c04f008236240a394ed19b60cbc6d5868929ca08ac1248d1d029a3552197c14729da04d20abc49b1981051e02780411b12115419780f902ae1a242398cd1045609246d88d65028e3552020c24f00810cbe0278455065e143c07c810902a21e7c239805b19a236246d8822b049235946aa81471b56049e389844b024e23ba027c04f06ab45e4197cdab026b141c66d404f809e34e41f48d891b4e32340ab8457065e36c46c08cc106aa04d432a856486ab14bc475432f82ae038c08485ad0b5608fc224832f1aaa092402d8a1701e2330464f804b00724ef404a80510eda03f409a432f847e00f402894e529da347466d814d8a7207a2027c3e91b12013c6d584570dc20d540a68db113ea09246b28d5525b6051e01e85a90b4e051c02884d31035013e07a815307d236246d381090b5a16a4223832f19a2016c6b2822b04a209240278db11aaa23bc01e884f10aa20ec03987bd0c2e03641098c9f19820a84a50432f888e054c2d585a908b211346d88da311de171c427404188aa03e402041e98b5a169c19781e891df16a42d38713047e112c30a48ed8842368a475c19d1b590536121835480a314cc6d180510212051c21f9524828f16ac2d4850f0a66368c21f8422828b08bc1198d750dc236c2084c1471a7204fc67d814519b6052c6c4814d1b5604ec6468108828f0fac6c481470282336c8bc8cfa91af05fc64f48d3a9862852465cbc11d95232615e80a090fb45e40bf80a4890b12140d4c87d03520694725487d9cba06bc794487b90f60f341e48ae890f72ac41e78b968233444c08c88208aaf155c2d147dd803e2c223e0c31707661f72323c23f1c310f162c188a5284d015634a805487430b8c3e0435184de05b41d54275957e))))) (q (q (q (ReplayFast.packedGroup 6 0x570c04292952b2e2c6c5b3836d180d073e1978c088263098c09883ab07ca061a098c42722f2259c131969f12ca0a5463f81cf06a618343148131068e05e4062876b2ac2168cb448c64839f109c1a382632d3e325c63f82950e820004a9781f503de1ae4355812302f205b401a876b07fa110c21c413184c65a7c63f8965052a1d042fc842b0c1a17bc1a981cf000254bc35c86ab07fa04c221ed30b280110ae213834704c65a7c64b8c7f12ca0a543a0842b081e0004a9781f503de1ae4355812302f205b401a83d707fa1ea421e84438b3612c221ec7a9087313442d1442b868e098cb4f89651a0a1054213876b064e259c0e39179018a061cab085a32d12305452f9596884f098cb4f818b068e108e0e3876a882b098c4b2829514d2314a1e9d33128c217ca1a3cc7f07a60d1a207c8af10b10fee043803304010e1e03e917903150dae94a96891b16168a036d59318be38c40cc806c86ab12e45ff4347ace64b1a1a0c35718e90cee06f8e86865f15f448e400382d605c495f8002861b02840c342e985c2141459042e19f123a640ca9016853f379c6fb81951bf90a766188a0f0af61da43b383af185e1a04377891d08ce132c385841b053a1d2c44e889b1132211442688430ee6114c615965d0d2a10aca878c292b0a1224142867529465a5c3c78bba853b0f345ba4285950215f45354241859a530211ec70f0d7108be2fd8e4e845b169c18b84ed0f021f02115c5190c9d088627a83fe83d346cc5d190ba820f030408341cd8cea103a0d2c46706190536257814c8343090449740838ce2020a0c0c43d10f1029e32d80a682bf4ccc8e48247086614a434a84bb059a08843869181010a52fa0acc4731f3902c600080b082af1bc42a4414d81d61fa20a3c6f505d1051639487b0826b3c4428590ce826305b401a412796b20ed4522410982120edc1d98a3c822b29141db8b0082272bfc1db8a428213217457c41078cf201ec70692b881e701f407940ff879a0efc58b40fd877e0f2413a40f7908e03dc773835f1d6d03de1ae835b1d5d03d61e783c9175103ce1d48323233503be47a89da81d3030414a829d039a11541ab40e789421fca06dc09b08d902be11881cb0656266c4334097a946060204ac6ab02ed01fe7be9381278d01ce14482910d5101c61ad94970c5e2362028c78710a1013e12685c90b99010622d859d14e100c6240845501e61a3c3379476802f00c466d832f00e6005c66080ed015e368c0288c9f008233ec0188cdb01fe03a403f8d9f08aa01342d685ab0b52127c6d6851b084e205440d876f0f8a025c0cc8d1d036234e4b448d9b02c20a84166805b12fa359200bc0af1b46014464f804119f600c466d80ff01d201cc03f8d9f009a16b42d585a9012a005c3b787c5102a109c0278421028a04bc6d880711a7208540b080f7082a3592057c073092e36b40208cfb00e6126c0d78cc080a301fc6cf8073090211543928419005a02640a28d3902c216743758e1b0ad1013e21f80f4806301fc6cf807308aa16b42d380af02ba03bc0278c9f090203cc07387250832016c6aa803129d65584139930103ce4e040a3404f80fe367c057815d00e611540208cfb0212169c06d804f1aea006407c84730e12334412480511b1236c46b28d550f7e1f1421f835f0f661e946d194bd10d20c9c287812501fa04c2027c0db01d201cc0208cfb020e36c421f8da3092e36b40898785009e066469c411380e61e8c0ab410781de02bc0ae807f1b3e01cc22a85ad0b4e041c02d8147049a1efc6aa87b313c5041e089807281b703bc05780e900fe367c0398455008233ec026810901b61ef40288d7501ba1dec41d81071b62051c089c0f70675041e07780af02ba01cc2d485a7045d0146057815d00fe367c0398455008233ec2d4801901f21c24668824900a1036e07780af01d201cc03f8d9f008233ec02681090b52169c427877101b6037469c8d750b3a1b847558db10e221852077c07f1b3e02bc0ae807304561c246ba823b047a08d46c48db11aaa17242a740af9b5603bc0578c9e81df010467d817f02fa044c69c40af80e601fc6cf80af020e3554077824b022903be05781071aaa04d403f8d9f008233ec64685ad0b5236240778db12746172401983fb07ee35a44618da30bfa10f41a085e9103635943e28bd681df03bc0848126826b01cc03f8d9f191a08ac08a8d89047e08ec1188db11aea35949d180310bc904560ad93b3021654240c3410780fe367c0398455020e08d411b8d751b1203e43cf410781de01cc0208cfb0212041c6d8844b024e362408a8837068e16842ca83871a710456074807f1b3e01cc22a804119f60134084877f133e03443cf8d74820f03a4039807f1b3e010467d804d0b5a16ac2d481151b1204d469c80f702b205e420a8d1d1aca041c04b95e3045904d60a28072822b01cc0af833a81df01cc0208cfb0a2a145c6d684971b4503a603f8d9f00e600ec66d803d1aaa00e464f80e71b5603cc24085a9050a11540208cfb2722239c29184190c42368c03b8b191b62145c6c4872f0e2626d2073c0f308aa0574473805a80e7045407780e91a72010467d81971b361e846ba80731b5601fc6cf81991b5a14940738c9f021204d466d810b2ac2208400080731b5605746d380e91a72038c64687ab0f5e1e1c40c8c7d06d6) (ReplayFast.packedGroup 6 0xd6c1af901f1e86320446d424d80e240dc033806b00d208543e387bd103a1fac212837d14ea143c38885672065085e0578e0101be40bc4438f130267221c70080df0d7a40ba057ce0101be40bc49c888700e240dc035806901a2353415082c1057a0b1415c86af203e3fb432f849b205a2cec0578af1204e186ca7485b7103620ec0968614815f380406f902f1a9a11e433a9027015e116c1fd40af9c0224e406f902f093640b41f980711676221c81b806929d2205440d880b0f8a36e49e382171fc207240aa834080e33534182845d015e04cc0388e01110e24e42f386bb04a20ec415e82c50572126c24a961b279901c609980af060a3534038901f049a3ffc06b8e7303d6528a126d4d50bce0ec424182c280e302bc6a683050266535403885e704a20ec424186af1ce609343448ec8849b0c1405781331a9a00c476a4071860a02bc6a68fff01ae39cc9b186a9014e0c1435b830508ba3ffc06b8e7300ce02bc1dd82a100e2329c6a6828b1fda055409993630d52194c018902700d6126c81693cd07e616dc203880f0f8a23641268fe08517026c16782c91045093665383bb1a9a00c4813824d0246142c769424da8a60a2c0ab4133815e0c140998fff110e035c4678e7280e3407c1238253049a3fb48058fe1035201c20f5c09b05a20b2c41141a99fc2402c195901282ab0d841ad8f4302aa402a099c0af060a019c03485e708e61aec150876705b604cc2ec8e0112720af41608fed203e0fa496b900b20260d6c10b87bd0fd6525c1778fe10f1a3be2099c305015e1aec2f382a108e635349da82db0b6e17640998fed02a21e34813850525ad05467f08d0105de404a099c5e705b61a5ca6a86bb00c60ad41b28c1b0c0502be182806700d203446a68273015e24e47398e0101ae3ffc23986bb051a3f8480982ef0266402c1f881a907c61d9c80f93b50b6e07ac3d987ed06ee566c1ae8ed302a23d0a0d4c28905220a3435d845d177e51dc8b581a887e3166c0608dca826702bc73980d707d23ffa057c415110e528c20a88871ffe09cc18280d11a9a097c213900b0dbe128424a86a90fca19347f0901307e2019c04582471fda02bc1af8f4322f204cc0888184884f117434d8ed314f2566a20ac3051a9a105433c86a9084e0c1220acd4d060a1054213c25f014d10561d882510d520fc63b386b0860b0fc4182841385f2337a182c3e719be0fc481780df1c020ae49c28305082610542d18c3c882b09446a688f10c463682209c3e719be0fc4162902f01be38046a682b90f2a409c39983fb8a0a40ca1f8d02f01be3804a5183e685eb0c4435f938485df0cc41958ed302b6402a154cfed0396035c73982df110e337c81b82a9204e0bd417782a129450bd616f888719be035c739809b013209cc240806b0f7e1f1c3d9881d1cb616dca3e841307e240b459d842085df4f1c24d902c85533fb415483fb206e01a47be87b30faa0bba154d0370b7211147f6823505be0aa473983fb1efa1eec3d988550c262cec24d87d519be0fec11a82f487f709dc80943e79c6640bc06c8e7287bb0fa466f43d3843e00d21d7c03f1af50eb67e68fc90d423ed2101cb2704050e267638c0686ab2e3c1c48b9b06aa1d7c5cf4389971e0eb43b18b9e86ab2e141e9835507120eba1e9c57d170a448c5bc43af929617740b38a1d16b50eb65c286810712252c2ee88a716b50e265c7950f16d50d56aef8b8e868f160c197c433114a59e429e93d10b4506ae09e81aa85a70e0c1c0805a8547127c24d853c84030e2409188d08383093c4c441ab809a00ec51d41a9a1fa12b48d0415f835206c40d981ab1c7d055e169948105a903160e780c50bae098c68280c52d3e384c64b8c7f052a1d040e783e502ae4434a1f84b6823305c444540c584c6259414a80c514d207044b28295018a153c0c540c5818a04641318d0502be0f942d1835482bf0a54a2792c3258e080412695fc818b0464131815f018a0a8cafe83e522210a8e14a896504c6031453481c187ba4442062c15f023210549f380c50e0e1ae429f91950315031608c8c7f02be0a544b2841527ce0a8cab682632bfa0eb4b4f8d05192e07040e780c52d1212ec227843507f613a2151c3530d720a6e382914c83831d9c08c415f92ca0a54126845d04c65a7c3168119068e341464b81cf273e44440af81c10bc5057e3b3815f00bd073e08c8347192e31fc14a952f03de479c98581cf0ece0a6c0b687fd00bd0a6e085871d0d7205b401a87fd07fa44e469841cf8232479c0bc952e826308ec118906682330a54197843d082a23441a3826302621b5c88883ad084e45e463f8c9703de042c98582a32d3e0a6c6828965072204640bc86d5192e15c40e742a381465a24215803522ba12c20e7c1c50ed645e414a81f5064e31fc151870d039e334c1d785a30d6231941f38b5f06110ebe0ae83d2854745e43148c1518c9073e38681ce82330a540f78327192e31fc1398a11160a0dbc08c8579075e10ac1f281c518de0a8c73d442b81465a245668034823328441b883e508560d7c7a181191ed510ae7f6811920cd109e20a832f11a20a540f7826302621b5c1d683472d3e325c63f8179261623448bc810b0ed6565c05192952d1200d404284b1085a51842d1432f84c604c436b83ad0daa10546828c972576109c0bc91790ae2)) (q (ReplayFast.packedGroup 6 0x3dc48028199217101c685e86790182165c1308754809319940244027869e12140138e6080d7117c22e85a280d30bec0348d230d4242ec0cb8f7880d33d740cb9088806706447dd958f200900be74e802f0366067c732402f9d0a066c7ff402b999a065426c4021807604f493b401980320f7400c83e7015e337c015828d01362dbc033806901a23534805802f064e528c15e82c1100e3fb480f867506b631d4a4b88c700661fac3de8020805f02bc00c83e70136337c0158b6f04920a340688d4d234a2a4c0fe867505ea00bc357918d204e1414819850b2ac23b4a01bc8c70b6900ae00c83e7015e026c06880cf00560064209402b80320f9c66f82c1203e0af47f682b9058a0a847f080af00e240dc6a693850f2a409c2dc83e920160d6c10b4019815e034401b8073017200647ff80d7019e39ca00ccd4d006e02bc060828905221bb4816828d1fc200647f6824300e609cc038903700d601fc420802b09b6409c1f9840700d601a440788090f72204c0f3842103921764111407f80323fb41218037015e0304039807f204e115434a8aa3044501fe6a68037015e0a2414886ed205a01cc00c8fed04860a347f0827300e240dc03580690b720fcc34a82230392079c3dd8805080d01ce01b80af018200647f68d4d00e605f4769807f1ffe0a4415f80a90a1607fa03fc0af00e605f476980370182353406b8e73092a32fc2859637204d01ce0398fff01ae39cc0c280191fda0b348bc811680e70be401bc0731ce6035c7ff80191fda02bc01b824311f20aec6a682bf056a208c04e819280e700647f680af01a2353404d828b019d00de05786bd1ffe035c739809b006e13345104037815e1af47ff80d71ce6353406086cc805716dc2dc8f57204d00660398e7301ae3ffc35e802b1a9a01c405780731ce6035c7ff8019006e3f840e5903701a2026480f82ab0266113c22a8a07205a409c139807e813301cc73980d707c63ffa015c0731ce6035c7ff802b05560f8c80f4037851a0924a6a88f903a2197c35a84811dc900ae00c80731ce6035c7ff80af01a200ac01b828d13c900de015801900e639cc06b8fff015e01c481b8fe111b21efc3d98037204e16e47be94bd04e619440d440379fc223643e3881d0f7e1ecc015801900e639cc06b8fff015e03442408455006e0a4432893bb0b6e085a01bc0d1015e11542408fe100e639cc06b8fff00e201ac6a68037093240b459d8503084100de3da80a904e653e42db8e5a805701cc73980d70d7a3ffa00cc69d003200ac15080731ce6035c7ff80af006e113c22a902701320a34a6a84ba806f01cc73980d71ffe3534057801900560a8403880d1006e409c04c8249198e016c3228339051a2fe204cc071206e3f840d48ea6806f01cc73980d71ffe3534057801900560a840688481183216dc01b87b50b963f840d48d00806f0a84146815105ed006601582a100e639cc06b8fff015e03441278019204e120422a879f00b630644a485b7051a054200cc40100e639cc06b8fff003240cc01582a100e240dc03480d1006e084c3e3881d29d240b4227879f0a123b4a01bc0731ce6035c7ff8207015e01c40e481cb1fc20a341ed8ee0805701c459d84990bb201c459d8493089e0a840398e7301ae3ffc10380af206e019c03580d11a9a210404c802d005609ac04f80bb086a197c28783db201605541258fe10352085ca5e835f0f763d0c41c803720661c4c2a9424b84924ee45fc805a842f3f840d482b282ab16dc3ed409980e639cc06b8fff00e22cec24980af1a9a2104227903701a2288404c88230906409c13382b72266407c9a38fe10b720d54099c35b02aa402c127805a80e701cc038849b167501ce05794a300e6402c25080af013635340998fff05720b04411901f04e60a341ad8fe103520d62099c2a100e61284057809b00d23534099882304e61aa41498fe10352072c9c481e482670a84039900b094202bc038903700ce01a46a6865d04be0b2c9c2901f06b604cc26190330f7a1fac8b0837d064e06a438882050116100a039cd4d01a202bc0398fff0942081c10b848309021914a51807104be0a1c1258cc6850f409c03890371fc2174c15485b905d6177210bcd4d01a202bc03984a10136081c061821704be0f7c16a4217a94602ba039c09b049e085c12680732b450936241847b01821abc1884217899a0742099c71306b62d941be40af815e04cc3b180af0ece085a0ffc1ff204d085e4438e011272085c0318fed01be40bc05780dd00e240dc033806b00d20fa496b83e32016407c389835b14220df43fa88390aa62ea437c866500f1085e7008939110e034417c9295030d02be099824d0ed609340388e011272037c81780af0266085c44395c5206e353424a84a10de20a1c36493c507d2404c7f0900b27fe0cac207428787c62df2126c7110499094638285f4849b02bc4438e011272037c81782171fda09cc0338d4d202609347f08287051e1aa2126c1cb07d20f8c805901f06560d6c1bd42179c0224e406f902f0266126c443807101a2093410b876a849b0af412187592981085e4438e011272037c8178071057a126c25095ff228902be7008939015e037c24a902e815f380406f902f1272221c03880d1015e085c266831114ae281c031849b049e09247f6902d20163f8459d81cb049a) (q (ReplayFast.packedGroup 6 0x53e1db8d5c8273169c0f841378d2a2f8a07cc60128ce21d42a8889b09f60ca49914061909a215c2ef9587040e0b7c03040f5872e22641d9863d23fe4472017ca0b001e289425c8a5b0c561a0c332819124020b440b9887702ce577c17e400f85a2003c1718af7156a1a04554826b04e9004e16883bd0cce2bdc5d48bef076a0c642c3400f85a203d434f8013026e053c01783e9001e0196a51830c801f04e41398a57140e0c9c23f8ba7014a00ac0078311049232ec0a9827d02fa0a7a007c0d101f203c43d381df02a60a7c01c800f00ca3ce47f480b38462084a007c14b105606f457187ab0f1a4e943c3880b05c216dc0598441001e101a0efc27d046e38446fb84171bf9054e7ee8f4b032a39da017c14f026e004c16880f507de00bca518223076e1ab4132414f85a21a7c211413787ca0f8c16883d900260f7c09b917911a204e61db8264826f0b4434f876b07be0f6400981371fe23ccc09c85950b223fec7fe8447029e528c52383b702fa2344132414f8282013465c8dfb007209f47eb94011fca2fb491241399e6605040268c6f19d2528cb448dfb1ff600e413e8fd728023f945f6835f06762dc47fc84672b6d04de168869f0ed60f7c1ec8741026e31bc674958329464a54b4483a3029632e40438d290b4606f43d687af0fde206409c84c129f6580c2208f651eda3d8c25285c111e104e60a581990bc25004833813106be0df209bc3df05a21a7c3b583d90b2a16445428137214e3d9c0ca8e810956160c5e382c2826f0b4434f876b0b22038c0de87af103204dc7b481951d0612aca7d90a4826f0b4407181bd0f5a20d400980f5117604dc0978f5d037a1eb43f783b7050e20ac1bf82090f9904de25c8b8a80270b4407a82730d3e04dc0ef876b0b2a16442cc83df07c6425c84c908700263fcc071814f037a1eb43f788351176143c09c8f5f025e2ea455a815306f104de34f8136805f1a7c017848b0ed616448bc8eee826f1dac8488a5707da063c050828904e2160c09b418fa01e3a44559818f230e3f0207acb9501ea2bda0efc3e507c63fcc6da909b0e621b2c0ce8e7c82a7096434182e30cce445c939889104fe597c3e8885703be078437b82ad117a1a9c73781530429014612c868305c6199c88b92731122139c13f87c90fa2215c37b81e105060abc45e86a70f46014473742c3859e2f141688c4b05920b0c50882db8d02229a164c2d118960b3c5e282c904ca277c5bf42d18ec60bf2167c2fd0d8230ba164ca7305fa30bc34c891c85871da417e42c1a52245dc947428b8dc60c8c4bb803483032a34145818121ed0afe3b18703187909461288b528487090c1a3425184a22edc3b38bae84a31c4412842a98df6154443a81d11c9e0dbc0a785ae84a32eb4891891d04a22ee42ba8bb684a31d8c5d741af83fe1cea0d0c9810d1905fe2fc8192821f2ccc1d983b717a6103454040418386071c2af875d02fe263c020855f0e661c743b283eb29da05e41f683e50a8e372c0d784eb0dc6043cab08a71010211440d0825117fe0afc15482c1095e0b0c72386308587304c4d88b6916862472160c4b50cfa068c5828c35168631ea15fd61317fd06be4698573141e31546078e4903460f1c2aa8bae808301042484023835e008a15dc1c703090ade2188b18856b263c02f41ad82ba1c22025c04b0e4d069e4fe829c834737245cc86a1056a069c73181a319ed069e0d681a71e5d0ad65cc8dc90d4226941d642b38ab226ea155c58115310aa62b58474845b31dc5ee8c3918e22cf437e822c853b3ae428285071e290a46191803483ff0fac39b87670eba1cfc1c6872b0dca07fc02f428f93be2ef2146c73f09ea345a145c449089626aa144c11722f20612122c2451b050a1e20f824b04d615d413cc6c115c109ae25c8ade84971a7c3b5422f82560c5c1d984ed045e1bcc13c824b04d509e631c863f25d109ae3bb839d0c6e44ea125cc3d2bc2107c11786f302560c5c1d984ed04d6092c89e426b845e1bcc09583b309da005c974424b878e2252117cc3d0ec604ac18b83b309da08bc5d486f908ca1b1a117c12b062e0ecc4ef84ed0e020efc04c913d0732059c054920e825730f4132812b0ec608ba0a4d1d526ea15ca095c26502562be40a48575161504ae0958149a2460522095c74704ca08bc0f68afd078e0524276854b0dde15f43a6889b113220a441788430ee6148444b95632d2e04ac11f899d15f64f24a9d84010a1908be3ee8b16832308bc5208a450ec61da43b38a4f1496293437c8681049609ac332874929b6177444d882f10864c1444b9563148628fc30884b90cea28f4084805d000204ac0c8426b949a1474125c22f0afa2902121c3c5239210cc2c188e2845f448c5214223844608bc70b82771c1108be13e827b2085088e829909104f2388210fc1790aed085e0b6928a842701340a08c9883ff16149af41f7904e0d320f8c4ed0e45079e238869d0c61078e37b822e805700ac79a8e67035a40120e8c68110c21a8a0d4c57d0539064e4d48799043e25420c8d3c92c0901fe03f90250a0e3b320aac89f14fd05460f889af0da24f12049c0930bdd04ce46a8034815f0f440f140a98cf203040c38189037e0fb40e180e92bae325c247845500b607d40fb94ca813f0e1c496409997522a744cb8bee80ff14142858ed080e7) (ReplayFast.packedGroup 6 0xd1e5ee8b97132e2a2a024c67f0c0201221a2c34522b10bf62e8909f0baa57ec32482fc868b10bc1e943418d02286c26b433b95660ce66e294311e6d06ce011819f03663902194cc132c2605c43b3920e8413048c2cb40d990ae1a9c22487d105621f24140885f139a003c10480d9037a3fc41b8956486431a04008819103da08a43b38a22862f007c0c8431182da089a187c035085212cc19980ce82af29bc054413d84be391c0ab932080a71a7c0294047827a011a126c69f04990c3634f860c860b1a7c71442fd8d3e247a041c083008d0bde70a804685eb1a7c4dc41598d3e0562179c82d008d0bc698e804685df137402342e18d3e368216cc69f27490b4634f8650859f1a7c64942c98d3e2a7a163c69f14ad0afe34f8a0680c71a7c03142b78d3e18ca15ac69f221d0abe34f887e852b1a7c87e42918d3e4682145c765008d0a1e34f831085071da402342798d3e19ea127c00f14cd090eae196c9024903fe07f8190847b10b42a040538416014a096c23d049e09e409682790cca15ecaf781d115b61804267935108361c2c56441d184864ccc25e84cf0bf2074213cc57b04f259fc56b427984f2448c56442798996504c56f81c70aad093e105823d15d257bc570423d841608f413c8ae8847b068c36096a88473119c265870b2b6e528c25b869521f242b2117c7410a6a513c1d5911106a205a436b85308453003c512422786420a42110cc3f15c508664db853b27b1082e3ae841e83cf05e415a4173872205ca0f1c66303c5024e36b809283b3093c1e140238362008a0d4c4f1056d068e3a381a88117022c33641a18cea07cc0d0419b885e17da0b0c70709de4b4c98085110b1e548439982f2828f200c1dc404783462c14023816103b2066a08dc3c701e9011e0a38c2d09720584582819b028e046c0238bc30ece07662ba8a10808f046c582801f008d066e63384b902361d9c20e41478236071c891819b0e82051c000831b180a160c38584c725c5051e0cd811b22462c1459781a3142230141058a7d076e005c0a341a38ece046a0cdc11b224605843b384c482c31d8c08dcc5109722e4c08d83bb181e31445ec831928322a1c0b08c352c9a309a0b0cc0f02360eec5c9831928322a1c060867918a211ac1f192ed18fe2b9434982f118da059c09c84be82373144607846b02c22f6408d8a87076a5a5c4449101226a05d463d819b186a0e6c9f0419b878e15f431e41758eba30f208dcc3d03363144607953b08d64ae422a816117b24bb4572811b07662ce428887d702ea44a208dd2ed15ca11ac95c816117b20e4c3348c6d061e1a4c25083ed093a046a0cdc75d18f505d60b3878b160905860b88344828304e444d411b8282046c74a819b218d05068078e690366404a09fc03713ad04f63b48faa826b528c0c3412f84a208bc48e411b833e5ac207ec8d107b103b67458f73032a401a068c3cb1765031673d9597065a01b205ac15d12c5025e2398750801b00346df873d0e820c02006c00d153603ac1f78289012e028ca5180c501da0344a2786cb01fa064407f8e25203e3e3c09f80b481ff0f341e48a2681fb17842de83a7070a194c32e84b101ef05a401a881101bb10bc1fe823c812f0afc5be400d812e528c144968901424a5444383ef011205d404d800d1f1e389480f90a1027e09ec05ac2c7203d003607e83010ec24ebc5d89289259a38e40cb8df91eb200347b5409b9f0a431c0cb9012812f45e43658096811f028c088944f1022475202ec7952b4500160e38161000a1582020c0dd190d002632586430431001614183e5038601040e383ed07d6023c21b845f08b6115c228855f0e2200240bd87d91c0e1c74394800517422854058856d0ade1aac0b882210c3e17f423b8a3529fa076414a9557060203bc1118a2c800b01745ff816f2a7a1d4c11c809b026a00148468f6b1dee05044ba409b9bda142c7154005800a037413d888d016a04f43c48ebf1f423ddc5488f9a80bb283c238846080130fb40e381c308b6157c3b2845105060f9402083eb050e002496d82d908be11442af871d255a5604394845708b610dc04d948101ee068c2bd8a1511a6129c0f386e309ee13d47239127006a081c52c82390392175407f8b77160a2e5c1aa82290d021d2444e884d23762ecc02e8b0281ff03fc31a827303ae03bc591812f1e523d2c7b885451d6d03fe6b385bf01ca089c509811b01fd089e0778f7b03563c220d1c45108b6584ca6f8bfe81ef19645d08be680130a1c0e3855f07d60f9422d876508a2115c22f804129460a2c96d83ed18e610dc04781a31b922e64072861f1a92089c58280f710920f3432b80090a163f1a145c2872946071c2af83e507da116c3b2845f05064d140d18c7a850f01040c44283838e1d742af427f94a20ecc5174131a11a3bdc7b5909b20ce04c41968a36823315ec08c8a0e83ff0c84145413d828204f478241c5889206aa0bac1ff06964c5a04cccb9093e0712009cc2504d6004c976809880271da45088665038e09ac5f78af700262a7461295950182061c0b3810b02ea099485e807103ea03a2135c4b918d1092618180cb12fd04ce0bc805e81ab0354099423788ee44a2118d00717ee3ef210ad52f11ba3cec27f421382d254b20f8c4e103c302fc3aa41dfa9760b720dec7931a1505ce8f581ed0211)))) (q (q (ReplayFast.packedGroup 6 0xeeca51929511ca0e9c9db806b95562b3c1e48b7280c347f4030809d01064aec37186d70da20eeca2783e906060bfc0238269041601ac125858d0ab64cbc2a0869d0956077a035c0610af6027404192bb06461b5c1dd944f07d20be402382df04161d9c2ca806b0d3a1f0c0318025013602be3328745109222248808b870e9e47ec135409b81064aec8f1806b06460eeca2780610b2a082c34e87c30146089c02382f926161d9c2bd82ff25561b441f6809b181251240ad409b81064c2c17c83cd022501ae03091e3077612ac0574061813a020c8f182f926164aec19186d70776513c1f6820b02da14c4030876700d60f348fe8a0f0226026a035c08305f2011c8f183ed077602740118743058a4aec191816d0dae513c29882ff26164aac030822700c6066c03586d10ece0bf413c820b23fa0eec507810f013501861dd808305fe0be48f192bb013a0fb40b682270046513c19186d70a62011c03182c5033601ac98592ab0da2082c1258009036e126ca7885d5019a168c2a38060819b0eec0d180cd01350186332826b2abe0bb438a888300c2318a0dbc04704960024332830305be0ccc48384bd1812068c707406b808e0fb410581b70ece01ac14a41b784961ccc02f409d81064aec36b86d10776478c1f4804704d2082c3a0809d05e206dc125873b03b223840b6842d044d07668f18269013a4aec29b831122f2075401682f92b460fb40c541d5805a478c8c3808d05fe0be498592bb25561b4402382690e8251240ff82910d2e1e5404f41b781064aec3a082f1077609a404e917905f20fb4971894882b7043c066c3bb079a06441aa83b7036e099204ed1d52681020e1dd815b010601de9858767008a513c13481c707de02740ec89a71b062b743a185a300ee4d8c0c5408382b64aec1dd82690416020c06683ef05821cdc9a7805e819b4aec0e181bf115a033402d861f22090336456944f04d24aec36b86d1043a17fc117800481074aec8f181710416092c04180cc82b70eec13491e312fe032c0e7930b0e821acc330857b041605c453b815b076e2e0ca858c5482b72cf41e68b00819b31541e68b68810f09a43a08795010d032e95d83230dc6513c98582690e821d9c2cc804507de027434e8249019a12ac25381d9071e00d41ff815b0195074e24d80b50b45032e0c58795121102be134869d05ba25fc05782f702d205b495d944f0e8600d404886e31aee10bc04983ff15ce0b3a02cc0591e1e0c3a061c3bb24ce0f540cb8cce813b032c1f74087813a09a406195a3270a021ca278672829f1a74134874105ee25fc25a81a505910526a2791e302d205b495d86d72616062c01a83d722f2558411e412f8b96074a086c0352c020892065c1d90ce501fe0509187067501261c4920e801311c4aef916523aa071c08691210daa1b8c2c0953d2bbe05bc0b5847122ca1c5c3b3828300460dac34e858b025e0024024859b0a4e4d941a2916d2b720adc2e1830c809316043b395df08e245940e3810d00464484141836b0d3a04bc06587170b16002402d82670cc21b543b186c10b4612f424d87f9009205941f4807f05a9002617f80088093008c0b3805b00ee048c1f782df042e23240a18049033e026c70791ea809304ac0a780488287015c084809b201e06c479b412f838e11c42c08be7055501feaef810d0b02071c01188c90e2e07544cc847122ca05aca9e876705061d8c0b7873f07de062c6308add048a528ca4088850b46050c150858b27a612f42658f4922a219841398cbf025e01fc2d2860b046a352c830412f9a760ca41a0819f1c1d04363b186c107b20f7c0e391210daa1b8c2c0953d2bbe05bc23891650e2e1b0414187670e7e1a742c5814903b605f40868543010207cc15b887304f10436aef873f0b0211c43b386c10e2e45940b7953d22421b8c0e383df0d3a162c0a481db0daa1b3c08685a3099604ba0a7d1eb029e05cc524821a809304ac28982c3009220c45d941db84ce062c3a9812b018a0b340ed91670526168c9c28d0304090676050802281f756441848199033a3782011c02301f50b2e16592948487090c0c442f18da214d20d9c57b241a283a053c6530cba029c25840238366008a16bc40b1641057e5e08d248047008c725819d1e71009e0af8026842f0be405042158e3a0c142fe41cf839e0f8c8ed817117fd07be507858d01f5073e13183a702e20d4a0a3d1d5289e462c1a88323085a00d207dc34d05ad03e62bd8073033e167a044cad10d421822022c0f9042e4c2c13183a707c60854a0081f503de476c18d8967116e082ca97816d2be6207c193839104e6092c02283e50a9a048c0be8c7f039e16442ca8099150a03ec067808905ea12ac20c8181188233bc0a340fb992e00d407d805b085212d20a3cb6d0616361c0a38caa842f0c6ca97826305e205f402288d081f3085c07c826305e60d4e2068bfe842f0a0c07cc40d01f2082c12586c1180d03e625c80f882a327fc58483c9154d03e607c840d16360db45b340f986a610344b38b1b16ce0f3426f8315239a21b443a889b01f230042fc9229180619dc1b187cb06b2081c48e821702a223321acc6d10dae475a1a9c20b081a30221a7c7a709161a84110434d8eb63b3a1a5c02b047e0cec3d38c79119625d479c80e3105504468bc81850222553a186c3530619) (ReplayFast.packedGroup 6 0x277c0248b1c811f2da40048b66811b02345b480498ece1d1c0048048811b023412881ed0ece0024603408d84a20f0418c86fb187a0a2c34091ad0022226c531808d25fa21c460685a70fc2302a046c251187a0e144638bff07820a2c340801114c6171437d91ad113a211433284eb09da14042bb891d02c2059c0b78c0b0f16424c2dd8acb02fe3032043c3df0e75021637d83a080ff0cd413d82771c0901ce03981971eed01f6a40938509561e544bb40778416092a030c0610c3a091c8a68a351ba9018639d829b09c501661e8802680a70f94013c02706a2014c035944f02f2479c0b48035051605ec0e1817100fa0fb401c800d04161d040e783eb00b21c1c1eb80770ab61ccc10a8305074a018499988d500fe1acc097822301de28c203fd44f12fe46a412a820317fd018601c8351004e05c4a27816900d6014c0bc80590e0e01f42984059801a082c50a800502322c92029c06b0072009c006820b00b2014c1a8817102d2513c1f78035039e1c7c94887350e6e018403b8a150232407c86390a120ba3e3c87390e901c208d422581331e320cc40d5407787ae08f2029c053051501660358039004e082c023944f00b24c2c1d392c3014209bc04e87fd2c9e07ba02cc039289e01dc5a48059008e01ac3888027001a082c3a0835102e205a401a80850b1a1bfc1eb88d50e0e021c9dc82c7057e027403f823d2b8625241f4808d060a14b2046c15302be0cc4a27816906a200d43a086d1074a51240d2829106960882043c039039e009a042c07700b2011c0138023298e02740a392c680ef016401c944f00d64aec17f86e306460d4411382690d3a024416e810d297644dc0a783fe80b3513c0238027042e018c07580a127721d0c324802701464aec11383230dc60a84a27806b0e2200e4006820b00ee1f8c8ea81191f1e420482e81cb0d8601640394077804e05c434e8039041612ac2c683ff010e0522035cc3d0073009c006806b00720d440b88169038e0a0ca27803500ee0fbc3b385950b224a44022808529464a5447283a70d5a026c1118a60810b1e9c24586a104420214237869513a1021612982b505d101de03b80838ece011203bc02700720284a27835102d200d414181c700d6003415f809d00ee020c030876707d21644015808d05ae06a413282950e260882041c0770072071c1418027013a0afc16380a1289e05a4035874100020c6c1d3876703821a2c296864b00b60a5416b81f107d208841278713005501de1418039058e009c050944f06a205a401a820b08de01dc18d83a70ece070432984d101ba12d203bc06b004e00e40e38283013a0b1c050944f06a20034030807702fa568c16880f101de00ac0ac87670b220884132871305ad01de01380390142071c141809d001a513c030815302e20b1c0c7829f04fa0fa40468a30807301ac06582ff05f24c2c95d92ab06461b8c1f68283289e15ec013800d04161d041a891fd006a1d9c2ca859107d201dc041817d010a2c6c542808d094e12ac0a6806307fe3104167818103d200e401e808f0656264c603408fa00a005485b40399fba382482d80e300725092046c15306760cac0154085a89e0c8c01a86d70da20b7c0928343164e023416c95b703024ab46bb8c41010a22bc05783b702a9021687290212176417c71380df16a9020ea2792bb06460d4401a82f906060fb4006896112120e2c204829c80ef01ac06583e90ece513c95d832306a200d417f82f926164aac371830307da0b7c1418027001a082c8bc91d5176a027c077890904ca11a44bb81d51c16100404381930cfa0bb445795791c9e2d12035c027001a071c0358023230e45e4a638767010a168c022809f1212120414e406b804e082c051876700d601dc067944f11ca0e9c32980f7014d01de03b930b004e071c03585a3298e1d9c02282830146003403180eb058a0fa417f944f00c24aec36886d70646089c0cd833305c20fdc0e985d501de22bc8108d4b21d101ae01387410b365a2424d92bb00ee1b4436b918b1246009c2cd82a30ece011414196890d3a028c24d820b00c6513c95d86d70646089c0cd81b6804f009c041806b23c6071c09a4083804e45e415d406b804e003424285990149009e97d826d221a082c3a091e306a20ea41d582270646194c03581bf10b603cc013922b0b1a235421687c30062090a035d1e3030e0614a51887c80c316f49dc83ee801b082c030887b038e0a0c035806107760a2400685a32d121d9c0118045013900361dd806b05120184047819d07de0eec035802300c20a240ce82830106513c006955b033e06c40968f31054e34ea047c3bb00d6531c144408385060eec041806b00c2082c3b383eb07d20114144808f2522008a047c3bb051200240069689033e06c40968695065e023c79982e30509020e0e383bb0ece0114141806b00c20fbc16382bf0106033436b8097075602740ce40cd85061d9c0228061057e0b1c1dd806b0752444404b870d266e067204bc65d0ca6025c2f8408387760184975406b8ece01142ca8283038e01841dd820b01fe01ac0a883b7010606148bc82708107011403083bb0106027419c406b877601ac97d409da522461c16383ee80d716541dd944f06a205a401a820b00c20e9c035809b8cba192c0b493b7090e07c40be840905a62342041c20b00c2)) (q (ReplayFast.packedGroup 6 0x15840ae913905160abc4f8875d0e66023c037803d0b1a127c04e95950c6a0cea01ec0330042008c0ce88c92782062c12686db0e7e06cc6278dd10bb635c2019c49b092e008a010cd2b022d002e0358767227227c43ae80050e66023c04a858d174211c400584ab095e008401982990ada01341f7829901464a5401395ff042e232415c818b1212348402e804b040a173c084890c80670084002808f0066158c01e40338042009c04a800b095e12ac03587670eba16342388ba122720a2c0028733011e00cc034856d252a028c026821703160ae46de807d00ba012c2e786351df500f6010806b0ece02545d080050e661c4401e80e3007e35f40c28145064e20aa01fc03d0296038c04a800b095e12ac03587670eba16342388ba1227227c40028733011e15b494a80a3009a00fc10b88c90572062c6de8c4100ba012c102831f17464d54a12403f804201ba01ec021000a023c01e83ef00d61d9c04a875d0b1a2e8400584ab009a028c89c92950ada00840138733095e57fc238857b051600140478217029a232415c818b0cc2015c0258b9702121a0450d9432807b023c002806b0ece0a2c04a8ba1001612bc0108027169e09c40a6864b009227cc0318057024d008604a800b095601ac39984af2bfe1d9c3ae858d174244e44f8828b000a1c4404783e304823104010818502ba263c0a28561064e10dc01e803f01c603940248cab05f6271caeb84b9024d00fe01f86a1011220ac7998fe500ce364a044cb4105f500fe5b6803f05f63efc0c68f78807f00fc0448fee807f35ec01f8fd1031a3e62044d02900ce3d1201ecc4116da332c118803d012602247f54093875e338a044cf3f2046019e01f80b2807b019c64280e106fe40ac7f590230e721faa010c095001612ac035876713e21ccc25795ff22720904620808f07c62db43ae858d08e22e8414580050e521c74388856d252a028c165816b02e20854150804d18f2062c025832529fa072401e808901261a8401080a51dd21b0c04f40a5814a3d3c7c38277043102964ba86c320f5008685f8f7920a242d4783843b04ee0082049cb6d196a024c1bf8eeb211e07147ae409398821fac3f687f10f7a1e5c459803b0fce280c3bf408998f2038c0728cab05f633844ba8f32807b11c4257818b00960c940e494fd18f200f46ac808906fe1fb43d9809305d603840f28fde8127425c7b389751de50226942908a809b1c744c780b1028900f625784ab08e231e40c5803d00971d4c6ca807c807b0a34a7e8d59007a012c3bf87f106fe3c040d58f72807b00ec01e8edc809710dc4428d5b21de142c78e400b809601ac3b3875d012a1634238800b0d8a12e41ec404b80d61d9c3ae80950b1a11c400586c5227227c414580050e660d3c14392cb0091002e03587670eba02542c68ba1227227c414580050e661c4404780b5095231e400580a500561e9c110815f0ada05ac0b78449047e00ec19d821512ea024c28590f900963932005c28b000a1ccc1f1800b01da022417d400b87c60014399800b047608fc6ff400b800a0f8c5888c790952106c3b38ba10eba16342bd828b0e661c442a3800b155a291c6ff856d02d605bc10a809321f201347588f33065a20aa026c04d12ea3bc47798cd519c1002e1f18b1118f2002c053897519c2326c0ca86a11c79029e6558df3032a1572005ccf7013e002c4e5409f9d821a8475d400b87760cb41bf87eb0fda1e443cb8801294e04040058103020a032415082e3054a03f41dc825d073e2cac3fd882f0a3d02560358767227227c414580050e661c440478095004612ccacb8c6507c602d411f8c6f1cf631e403686a112ea32c468d8e50812b01ac3b391390516001439987290e3a02541f18ca5252a029c02c82cd08a2027a053d29508c2016429380aa812b01ac3b39139000a1ca438e8117004e4a5405180a70a4e2e7404a40a780d6001408b80270e661c74228806f1192027e679916c80df001404783ee80d7157c2c8806b00b201ba035c55f0b2201ac037c239009101ae024806b25b61a7415083e30abe166c2c88cad0012362c681808f2a1e119cac2923117ce036c1669461016a04ec0c28d1f0a9a07f40958cb50306356441085eb01c616943d783b710321234260819900dd01ae2af8d8b1a06023c002809f00d61644011406b801201ac05380a302ee4a54085859101860124a8791f10cea275c60f812b015e060a061c00900d6029c69980a30b2205dc0858d1f2b82543c1f7854d27720af40958143015f03bc0cf80c2814f164408b409f8abe0014a72859105110276463816f0b6a02741a48e2d031502764c781ad1b75026e19d827111922122047c737011d025e0048bd081230504a1b408f8092058c2b2938f08ae51842af85911cf1020e7038a710bad0126041808d0ec6094402487670afd02360ba80491825020e105804918261b0460440498092020c25c828317fd020e041804900b200340468c0117fe1d9c0228c071c864fa2046c4b90091020e024800d0cca0124041857b0afa2474046898713162ffc02c876716ce301c15481d11b6d02360b88009082218ec61e4083809227641fa84b900b223a45ff889b1086227401c808d16360edc0418a60811b0f8c0248b670df601645ff81c70cca1a043b3881f14c2390c04283df01b101260468251011e) (q (ReplayFast.packedGroup 6 0x82c1c883e113f1004661e84b9041600145ee8b590df6004414584df113617b489184ed17790046024820b161e0a2c1c28b5917ba00142db801114aa006416f83e307da00840ee8dd527fe1d5c04583490dc6461c0be92c103ae026c0f1827d17660a7c01280a08043082c0028bdd16b20a2c1c2801114aa16dc0104019841600145ee8b59161e0a2c1c2801114aa16dc00c8021804245fc1058bdd05161a040008b590df6001439f85a703ae137c8e6889d1136211445889730bf217ec282850117662d1c43887050bea2ef418984c7035d008637d85a71baa0c4c26f889d11362114438850112e50066105828b0d020e14002871103ba37543ab83490dc605f40bc92c103ae026426f91cd113a09dc13e807f116220ac6fd40118df619a4a9d92cb0d0a100425e857b09be01e444e82df108a01d49b04005987a0064010820b002219dc002826312ce014c01383e3052e259405e80b9039e4a2c36b802d0063000c02f402d9c361b9c2ad80d50b92021a002c02d000a00c48918bc913be2e0a018d12316590016145802d000a2c04587831915da226c5918b0100222cb439f847109da32fc97e8137166d00160168005051e2dda002c02d002219dc01884ed000900c6105825f0da6283c08d8bc8800b082c01686f900220a2c43d81372cbe0ecc00280d116b100b61058c5504161cfc0168c39172e2cf418a801108e213b465f8ae9026e16c463b402da24600ca008c02d002200c4b3f80328063082c0088b3d15160a2c5ee8031280e1ffc449403384163152018c20b03ad00461058011051600c431a81d7239900c6008802d0516003402c9437113a22643e88773006228cc55295f113ee2cda018d117006d0046105828b0e222e5c0c8811516020044006805900a22ac2008c20b05162e5c3408b5903ae0042016c20b051600b45cb819116ee2c0437c8030805b00b40198a3313be295401bc4b914ed00ce14586810df619945548031161e003402c9437154a227412c82e3010a1f4415685f92be2081c3488b368063082c1db965f001a075a016c02d0e0a186402194ee805b082c61c8701167a0c54545828b18ee00b45ee800d00b22ba4af8820f0f9e48a4425930904560d9a016c20b18ee2a2c59e831518720e44b0a87fb03ae501a010c01906aa0a2c105802d18e22cd48e689df076e2f542ee840d1815006610580010516006463883550d021bec0108707189a012437484b927c244241898bd502ce15ec5548bdf2d6900b61058c71001a0f045ea402184160e141458c3309da313401080032bfa4f9c89381332985008661980210e6600b2010c1c3004100b6105805e8043082c63881bb037e06d430e83cd00a615f463591cd17aa0e54986401980620a2c01086810032002c1c280492bf600dc0f9802d006608dc9f384ef000500ce53b8b8315522f22018c01900160e1446387411346009c0f980490cea068401b931500f600c4073816d01590086105801900160e141458001151600cc0108c7725661cbc84f81dd04b62f743a0831b098e000a010c20b05160e140198a8b172e00841f1802717ba0c64a0c969704b627f444781dd06060bfcb0a84e30ab630e2010c20b05162a2c33f8385006600843028b9713ce27ac332803b001a01644d18201067a50045748ba72be2083c3ba8f511fca21ac09482108077082c1a34033841639d402c83468043082c33286a510c61dcc62a969709722f7200cc20b00160e1414585f90c3200641008123224e0d24399871b0dba170c1a3820b037e048c0b281d70416199401082df07de19041ec84a302210066312862700160e14463805b03861ccc02480bf031600640f9804f0e59008672786fb0dee2e4200cc20b1baa0c7437181c3070a231c8bc805f00921e74abd8675092e0782005c38503f64c0470d83490c4a048c02d83571305001e1458c3c800b1e0c13a4003a5b601ac3b3913913e20a2c3ae80050e661c44047800b055e116c2b0813b02ba001c01e803b004200cc6c680190b1a2e8424e849f0ada57fc0af8221042a08fc01f8e411e7a10fc0208e1901a6035c6f7848b090602740014041946a015a01fc23f02be25d419d401980663634388803f07aa00647a1902d203e40dc21f835d0c8d00fe01080232d124bb405184a1141e1cfc2c482671046062a01dc03d0eba1d9c00287330e220f8c0269189007e01040368c6f1cf60314662803b12ea0dfc72087f101ae1dfc222818b09020aca020c18507c6010201ec0051a6e00f402681852b2e5a24aca804a807b00ac07c849f2015001e03587670016116c2b0815d22720a2c15789f1000a023c003803d005603e424f8072807b1d743b38005009a0614746968925da062c0f586db0366365a003c06b0ece002c22d856102ba04ec89c828b055e27c43ae80050e661c44047803d07c60614026803f000e0106b4492ed03160b340f586db036636146b88ceb1a1e1b646d74007847e01b463780b7018a00ec070837f0fda1e1c3cb8041023e03ec00384811af61114159404d800a0614145875d0ece1ccc2c68ba1093a15b425c816b02de56540c58215027e4afc411403f830a0f8c6329689059a4bb401f8a0f0e7e012e0f5818a807f04c47d08f1f21ba1b64842403d801601ac0028733007a08846a5849f1a7d00f6002800b0042009c035876708b6) (ReplayFast.packedGroup 6 0x4700021d9c0024001800600c40018059000e01dc00586ef0026003c44e889b108600540008009107d0006003807700060164005801100261994007889d11321dcc575800d079a215c00081c700aa0124026867506d20e0c1c088750b2e17e44c0929b02220f7c1f488ab194e0d3a00ac8452cb9003642b86810cca2d4c0c8866b06aa00345ab400f89be003a009c00b000e1a0445380528023001c005800300ee004444c877315d6010403b80070006002c00888990ee62bac44d92290dde01643408109079a004c2fc860117660054515836d0f963124930827e802b22840954013800e01dc001800b0022016444c877315d6226c421810929ee04aa008c05909be519c1e3800f80122d5a005c0070d02002c453800300b2025c03b400d89ca01341c181cc8017000c02c800700ee296c1e3801111321dcc57580090025000e005800300ee0f8c01c81c70012044403b8009038e002c0018007079e004444c877315d6019416f8665113a215c20283e300720fa401580230b220b5c389800f0025002e0038077001a004444e889910ae1dcc575800b00720114360822900920f7c45186c1001a199418d804d03722b62005c007001a09d419082750766002c00a8264801b00341e38274802b001c3408275114e07b400e81908007005400e8002802b001c1e7801111321dcc57580170dde226c421889d10ae1f443e486810cca01dc0e3911705020b8c42f89cd117a0ac43538233018e183c0de8ff507be00f47f894cf01663a6c8bc8f328007001c1e7801111321dcc57580171136210c44e88570cca01dc0018019064e5a4c52988b9116a00542fc92af021100561e7801f05ca0b9c19386ef038e008491d88750aa20dd41958447002a1df47f1878928a6327400d94a31c0500863078035009d007e3778681038e393c35383730bf212f40de8ff507be014200cc003000e0f3c00888990ee62bac00b80770032181c2ee85f9003e01dc0048a30803f001c1e78011113a215c3328077038e0004024804d00864a6c1c1838100520b4c0e680bf115500661e781c710ea0da401a83ee8007001c1e7801111321dcc57580171136210c91487df113a215c03b86c10322000c00c82e505ce0f3c46288c114624abc45f871928360db418a860f02520d8c3bc820d0a0e1ecc19b40198cca071c18d8213037201242ee8043009a17e44374003800e0f3c00888990ee62bac00b889d109a0644b5f80770d8200e4377889b1086215c3e886810cca071c72782b10d4e0f7c2fc8611118229ec0de8ff113aa16442948002802f001c1e780111132446444e87d10d0201dc0e3800f002e007401780190d8229fa00cc03514b63fd49a68852802f0644022800b060e2d82009ca7f17a2002c1834011800e01dc26f946700122e2a003c077002600e400b86c1008a016401980250022008437a868305c60f7c46388dd11a2048c02487f7000e07e42cb81a08027004c03b80090059004e009801900ed004e03b801f0025005e00b80590256005c0138031a5da0122013c01700b201dc009803b15d6223c4448843226a00dc013803129ee1c642a5803e806f0c5c01b4027a5e200660048020802f01dc009807700321b0400b8026807b01dc17186f50d0619940e3885701b222f200bc07700321b040228017076e004200bcaeb111e005c91380208033012c018803d0032015c575888f2452210c3e594f7007f1f4c01f40578076007600e804880970e4409583910cca5a4c0254055801201da029c1ed0321014671c82fb0b222752027c611038e0b9c35085b32036165480f404d918e00040e38675008617e491d84bd03422604040944909f1010e33a80010b6a174405d898103f208240c5401daa1e0012005c00b009242f400e80e9024207d4038400b809a002c5ff80c10cf2098400e8123024203a43aa81f500ee0bba00ec679018232f40c581bf03860fb402d95d7192e3832005c04d070a002c5ff80c10cf20074021854d0311010e1c288df118e041c0058679018201ec24787d70002048c0748357067e07d48ec805b0cb6070c2fe81870e0e010a026c0090009012e105883c8027082c00940438416079a020c20b02e500fe1058b80807b082c180403b841647aa01bc20b14b900d610583d88067082c634403184162d8a016c20b17a5009e1058b32804b082c570402184162e3200cc20b162d00461058a80800f082c62e400584160064008800518aa2f24006805917062b5c0039437113a2134a818c4f00a6008438680308043082c008801917922e0c002800700b22b5c62a800d286e22744269503189e023401383e323b6015453b4019811a082c008801918aa008427e8a768043082c008801918aa4bb40ab8ad680332e0c008c20b187a006489180110722001414580211516064408e809114d900861058c3d0516004401082db172d00861058011076a0014891802102722202010c88f2d2d006600c86790091006610591230006006461e8385118e171446f800100220e4439f805f037e070c1f6806108c60f9409e803509ea4de410f81f503ee069c1fc95fc8033001c61e820b000a448c00883910e7e16dc02492ed0cf254ec96580c128be132404180a90fae017c00c8167258206cc0df83ed093a06940748a832bfe095c0ee822d0d0203d443b8b008033)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35587 : (runProg 6 (evenMask 217) (s35587,get4 s35587 0) p35587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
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
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h64 h78 h91 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35587 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3599,Z7432,(R u1 Z4 1)⟩,⟨Z914,Z4693,Z914,Z914⟩,⟨Z1712,(R (R Z5681 u38 38) u45 45),Z1712,Z1712⟩,⟨Z2671,Z6790,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z166 68),Z3861,Z7602,(R u68 Z166 68)⟩,⟨Z1099,(R Z5171 u45 45),Z1099,Z1099⟩,⟨Z1963,Z5856,Z1963,Z1963⟩,⟨(R u53 Z2808 53),Z6976,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4250,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1215,(R (R Z5320 u48 48) u91 91),Z1215,Z1215⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6198,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u57 Z3015 57),Z7122,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4419,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1431 96),(R Z5480 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u103 Z2429 103),Z6474,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3357,(R Z7251 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3689,Z7459,(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R Z5065 u45 45),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1788 u39 39),(R Z5702 u38 38),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2703,(R Z6839 u94 94),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z208 65),Z3886,Z7657,(R u65 Z208 65)⟩,⟨Z1129,Z5194,Z1129,Z1129⟩,⟨(R u103 Z2013 103),(R Z5990 u94 94),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2878,Z7007,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z472 78),Z4294,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1279 121),(R Z5362 u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6258,Z2212,Z2212⟩,⟨Z3086,Z7173,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z716 15),(R Z4504 u38 38),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1485,(R Z5500 u91 91),Z1485,Z1485⟩,⟨(R u128 Z2500 128),(R Z6538 u94 94),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3424,Z7290,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3776,(R Z7502 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R Z5093 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z5806,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6902,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4157 u45 45),Z7725,(R u78 Z274 78)⟩,⟨Z1163,Z5229,Z1163,Z1163⟩,⟨(R (R (R Z2052 u38 38) u39 39) u48 48),(R Z6061 u94 94),(R (R (R Z2052 u38 38) u39 39) u48 48),(R (R (R Z2052 u38 38) u39 39) u48 48)⟩,⟨(R u57 Z2920 57),Z7051,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4338 u45 45) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1328,Z5404,Z1328,Z1328⟩,⟨Z2239,Z6316,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7197,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4628 u45 45),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1566,Z5554,Z1566,Z1566⟩,⟨Z2598,Z6594,Z2598,Z2598⟩,⟨Z3501,(R Z7353 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3826,Z7564,(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),(R (R Z5130 u38 38) u45 45),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1865,(R Z5829 u45 45),Z1865,Z1865⟩,⟨Z2753,Z6929,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z4188,Z7782,(R u4 Z351 4)⟩,⟨Z1185,(R Z5291 u45 45),Z1185,Z1185⟩,⟨Z2071,Z6138,Z2071,Z2071⟩,⟨(R u121 Z2943 121),Z7095,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4385,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1358,(R Z5428 u91 91),Z1358,Z1358⟩,⟨(R Z2290 u106 106),Z6402,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7229,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z875,(R Z4660 u48 48),Z875,Z875⟩,⟨(R u96 Z1640 96),Z5573,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2639,Z6714,Z2639,Z2639⟩,⟨Z3570,Z7408,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3632,Z7439,(R u1 Z10 1)⟩,⟨Z922,Z4700,Z922,Z922⟩,⟨Z1739,(R (R Z5686 u38 38) u45 45),Z1739,Z1739⟩,⟨Z2678,Z6797,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z170 68),Z3873,Z7634,(R u68 Z170 68)⟩,⟨Z1105,(R Z5175 u48 48),Z1105,Z1105⟩,⟨(R Z1972 u110 110),Z5867,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2821 53),Z6983,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4258,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1219 96),(R Z5326 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u42 Z2151 42),Z6213,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z3036 121),(R Z7128 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z4482 u38 38) u45 45),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1436,(R (R Z5484 u45 45) u91 91),Z1436,Z1436⟩,⟨(R u103 Z2441 103),(R Z6493 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3375,Z7257,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,Z7466,(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R Z5073 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z1792 103),(R Z5790 u45 45),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2713,Z6857,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z218 65),Z3954,Z7675,(R u65 Z218 65)⟩,⟨Z1135,(R Z5208 u91 91),Z1135,Z1135⟩,⟨(R u103 Z2020 103),Z6002,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2885 u64 64),Z7028,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z499 15),Z4300,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1289,Z5387,Z1289,Z1289⟩,⟨Z2219,Z6274,Z2219,Z2219⟩,⟨(R u128 Z3090 128),Z7179,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4592 u45 45),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1496 u94 94),(R Z5507 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6546 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3465,Z7298,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3786,Z7510,Z88⟩,⟨(R u68 Z1008 68),(R Z5097 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z5813,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z6907 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4164 u48 48),(R Z7739 u94 94),(R Z304 u39 39)⟩,⟨Z1167,(R (R Z5250 u38 38) u45 45),Z1167,Z1167⟩,⟨(R u103 Z2057 103),Z6078,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2930 121),(R Z7072 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4346 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1335 u94 94),Z5409,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u42 Z2244 42),Z6330,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7205 u94 94),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z811,(R Z4636 u45 45),Z811,Z811⟩,⟨(R u15 Z1570 15),(R (R Z5559 u45 45) u48 48),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2602,Z6618,Z2602,Z2602⟩,⟨Z3531,Z7364,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,Z7576,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R Z5137 u38 38),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R Z5836 u45 45),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6936 u94 94),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4206 u38 38),Z7794,(R u68 Z365 68)⟩,⟨Z1195,(R Z5297 u48 48),Z1195,Z1195⟩,⟨Z2082,Z6158,Z2082,Z2082⟩,⟨(R u121 Z2976 121),Z7105,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4390 u45 45),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1394,(R (R (R Z5447 u38 38) u48 48) u91 91),Z1394,Z1394⟩,⟨(R Z2294 u106 106),Z6414,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7233,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z888,(R Z4670 u48 48),Z888,Z888⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5580,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2648,Z6725,Z2648,Z2648⟩,⟨Z3579,Z7414,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R Z7447 u94 94),(R u1 Z15 1)⟩,⟨Z938,Z4710,Z938,Z938⟩,⟨(R Z1760 u106 106),(R (R Z5690 u38 38) u48 48),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2684,Z6809,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z174 68),Z3877,(R Z7643 u94 94),(R u68 Z174 68)⟩,⟨Z1118,Z5180,Z1118,Z1118⟩,⟨(R Z1976 u110 110),Z5958,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2836 117),(R Z6992 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4282 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1231,Z5334,Z1231,Z1231⟩,⟨Z2191,Z6226,Z2191,Z2191⟩,⟨Z3052,(R Z7134 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4488 u38 38) u48 48),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1447,(R (R Z5489 u48 48) u91 91),Z1447,Z1447⟩,⟨(R u128 Z2486 128),Z6502,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3382,Z7263,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7477,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z5080 u45 45),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,(R Z5795 u45 45),Z1805,Z1805⟩,⟨Z2717,Z6884,Z2717,Z2717⟩⟩,⟨⟨(R Z249 u14 14),(R Z4130 u91 91),(R Z7692 u94 94),(R Z249 u14 14)⟩,⟨Z1154,(R (R Z5215 u48 48) u91 91),Z1154,Z1154⟩,⟨(R u103 Z2024 103),Z6030,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2897,Z7041,Z2897,Z2897⟩⟩,⟨⟨Z517,Z4310,Z517,Z517⟩,⟨Z1305,(R Z5394 u45 45),Z1305,Z1305⟩,⟨Z2223,Z6298,Z2223,Z2223⟩,⟨Z3094,Z7189,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z724 15),Z4606,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1505,(R Z5526 u38 38),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6561 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,Z7332,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3794,Z7520,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z5106,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R (R Z5819 u45 45) u48 48),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z6911,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,Z4171,(R Z7748 u94 94),Z334⟩,⟨Z1175,(R Z5277 u45 45),Z1175,Z1175⟩,⟨(R u103 Z2061 103),Z6102,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2934 121),Z7077,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4354 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1339 u94 94),Z5416,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2258 42),Z6350,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3237 u61 61),Z7215,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4646 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1581 96),(R Z5563 u45 45),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2608,Z6644,Z2608,Z2608⟩,⟨Z3540,Z7375,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3837,Z7586,(R u4 Z157 4)⟩,⟨Z1070,Z5161,Z1070,Z1070⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5842 u48 48),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2782 117),Z6941,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4222 u45 45),Z7818,(R u68 Z372 68)⟩,⟨Z1205,Z5303,Z1205,Z1205⟩,⟨(R u121 Z2123 121),Z6174,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),Z7110,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4396 u48 48),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1404,(R (R Z5451 u38 38) u91 91),Z1404,Z1404⟩,⟨(R Z2342 u110 110),Z6440,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3325,Z7239,Z3325,Z3325⟩⟩,⟨⟨Z897,Z4674,Z897,Z897⟩,⟨Z1659,(R (R Z5672 u38 38) u45 45),Z1659,Z1659⟩,⟨Z2661,Z6750,Z2661,Z2661⟩,⟨Z3585,Z7423,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7454,(R u65 Z20 65)⟩,⟨Z944,Z4720,Z944,Z944⟩,⟨(R Z1764 u106 106),(R Z5695 u38 38),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2694,Z6821,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z186 1),Z3882,(R Z7647 u94 94),(R u1 Z186 1)⟩,⟨Z1125,Z5187,Z1125,Z1125⟩,⟨(R u103 Z2009 103),Z5974,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7001,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4288 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5354 u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,Z6246,Z2204,Z2204⟩,⟨(R (R Z3075 u58 58) u64 64),Z7142,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4493 u38 38),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1470 u61 61),(R Z5494 u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u128 Z2490 128),Z6526,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3415,Z7270,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,Z7490,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z5085,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),(R Z5801 u48 48),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z6895,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4135,Z7702,(R u78 Z262 78)⟩,⟨Z1158,(R Z5223 u38 38),Z1158,Z1158⟩,⟨(R u103 Z2028 103),Z6046,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u128 Z2903 128),Z7045,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4316 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1313 u58 58),(R Z5399 u48 48),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2234,(R Z6309 u94 94),Z2234,Z2234⟩,⟨Z3098,Z7193,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z731 15),Z4620,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5531 u38 38),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2576,Z6581,Z2576,Z2576⟩,⟨Z3495,Z7340,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,(R Z7529 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z5111,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),(R Z5824 u45 45),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),Z6917,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4178,(R Z7760 u94 94),(R u4 Z341 4)⟩,⟨Z1179,(R Z5286 u45 45),Z1179,Z1179⟩,⟨(R u103 Z2066 103),Z6126,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2939 121),Z7086,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4360 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1344,(R (R Z5424 u48 48) u91 91),Z1344,Z1344⟩,⟨Z2275,Z6366,Z2275,Z2275⟩,⟨Z3257,Z7224,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z854 65),(R Z4652 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5568 u48 48),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2613,Z6666,Z2613,Z2613⟩,⟨Z3548,Z7400,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R Z7592 u94 94),(R u68 Z162 68)⟩,⟨Z1088,(R Z5166 u45 45),Z1088,Z1088⟩,⟨Z1951,(R Z5847 u48 48),Z1951,Z1951⟩,⟨(R u117 Z2789 117),Z6964,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4233,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1210 96),(R Z5313 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2131 u106 106),Z6190,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3011 57),Z7116,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4408,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1417 u32 32),(R Z5475 u91 91),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2347,(R Z6456 u94 94),Z2347,Z2347⟩,⟨Z3351,Z7246,Z3351,Z3351⟩⟩,⟨⟨Z905,Z4682,Z905,Z905⟩,⟨(R u65 Z1692 65),(R Z5676 u38 38),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6761,Z2666,Z2666⟩,⟨Z3591,Z7427,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3601,(R Z7434 u94 94),(R u1 Z7 1)⟩,⟨Z915,Z4694,Z915,Z915⟩,⟨Z1715,(R (R Z5682 u38 38) u45 45),Z1715,Z1715⟩,⟨Z2672,Z6791,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z167 68),Z3862,Z7603,(R u68 Z167 68)⟩,⟨Z1100,(R Z5172 u48 48),Z1100,Z1100⟩,⟨Z1966,Z5859,Z1966,Z1966⟩,⟨(R u53 Z2810 53),Z6977,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4252,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1216 96),(R Z5322 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u42 Z2145 42),Z6202,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z3026 121),Z7123,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4420,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u96 Z1432 96),(R (R (R Z5481 u45 45) u48 48) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u103 Z2432 103),Z6482,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3359,(R Z7252 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,Z7462,(R u65 Z25 65)⟩,⟨Z966,(R Z5066 u48 48),Z966,Z966⟩,⟨Z1789,(R Z5704 u38 38),Z1789,Z1789⟩,⟨Z2704,(R Z6845 u94 94),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z212 65),(R Z3915 u91 91),Z7667,(R u65 Z212 65)⟩,⟨Z1130,(R Z5200 u45 45),Z1130,Z1130⟩,⟨(R u103 Z2014 103),Z5993,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R Z2880 u64 64),Z7011,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4295,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1280 121),(R Z5383 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,Z6262,Z2213,Z2213⟩,⟨Z3087,Z7176,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z717 15),(R Z4510 u38 38),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1487,(R Z5502 u91 91),Z1487,Z1487⟩,⟨(R Z2502 u110 110),(R Z6541 u94 94),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3427,Z7295,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3778,Z7503,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5094 u45 45) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z5807,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z6904,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,(R Z4158 u45 45),(R Z7735 u94 94),Z277⟩,⟨Z1164,Z5231,Z1164,Z1164⟩,⟨(R (R (R Z2054 u38 38) u39 39) u48 48),(R Z6062 u94 94),(R (R (R Z2054 u38 38) u39 39) u48 48),(R (R (R Z2054 u38 38) u39 39) u48 48)⟩,⟨(R u57 Z2922 57),Z7068,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4340 u45 45) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1329,Z5405,Z1329,Z1329⟩,⟨Z2240,Z6318,Z2240,Z2240⟩,⟨(R u62 (R u46 Z3178 46) 62),Z7199,(R u62 (R u46 Z3178 46) 62),(R u62 (R u46 Z3178 46) 62)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4629 u45 45),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u15 Z1567 15),Z5555,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2599,Z6602,Z2599,Z2599⟩,⟨Z3503,(R Z7356 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3827,Z7567,(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),(R (R Z5131 u38 38) u48 48),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R Z5831 u45 45),Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z6930,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4190,Z7784,(R u4 Z352 4)⟩,⟨Z1186,(R Z5292 u48 48),Z1186,Z1186⟩,⟨Z2072,Z6142,Z2072,Z2072⟩,⟨(R u121 Z2944 121),Z7096,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4386,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1363,(R Z5430 u91 91),Z1363,Z1363⟩,⟨(R Z2291 u106 106),Z6406,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7230,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z882,(R Z4662 u48 48),Z882,Z882⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5574,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2645,Z6716,Z2645,Z2645⟩,⟨Z3572,Z7409,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,Z7441,(R u1 Z12 1)⟩,⟨Z924,Z4705,Z924,Z924⟩,⟨Z1741,(R (R Z5687 u38 38) u48 48),Z1741,Z1741⟩,⟨Z2679,Z6799,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z171 68),Z3874,Z7637,(R u68 Z171 68)⟩,⟨Z1108,(R Z5177 u48 48),Z1108,Z1108⟩,⟨Z1973,Z5870,Z1973,Z1973⟩,⟨(R u117 Z2833 117),Z6986,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4266 u38 38),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1222 96),Z5331,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6214,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u121 Z3037 121),(R Z7129 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z4483 u38 38) u45 45),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u96 Z1438 96),(R (R Z5485 u45 45) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u103 Z2444 103),(R Z6494 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3376,Z7259,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,Z7468,(R u65 Z29 65)⟩,⟨Z970,Z5074,Z970,Z970⟩,⟨(R u103 Z1797 103),(R Z5791 u45 45),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2714,Z6860,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z219 65),Z4122,(R Z7688 u94 94),(R u65 Z219 65)⟩,⟨Z1146,(R (R Z5210 u38 38) u91 91),Z1146,Z1146⟩,⟨(R u103 Z2021 103),Z6006,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2891,Z7034,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z506 15),Z4302,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1299,Z5389,Z1299,Z1299⟩,⟨Z2220,Z6282,Z2220,Z2220⟩,⟨(R u128 Z3091 128),Z7182,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4594 u48 48),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1497 u94 94),(R Z5523 u38 38),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6549 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3470,Z7301,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R Z7512 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5098 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z5815,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z6908,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4167,(R Z7742 u94 94),(R u103 Z317 103)⟩,⟨Z1169,(R (R Z5251 u38 38) u48 48),Z1169,Z1169⟩,⟨(R u103 Z2058 103),Z6082,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2931 121),Z7073,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4348 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1336 u94 94),Z5411,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u42 Z2245 42),Z6338,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7206,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4638 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1571,(R Z5560 u45 45),Z1571,Z1571⟩,⟨Z2605,Z6622,Z2605,Z2605⟩,⟨Z3534,Z7367,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3832,(R Z7578 u94 94),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z5157 u45 45),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),(R Z5838 u48 48),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2760 53),Z6937,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4208 u38 38),Z7797,(R u68 Z366 68)⟩,⟨Z1198,Z5299,Z1198,Z1198⟩,⟨Z2083,Z6160,Z2083,Z2083⟩,⟨(R u121 Z2981 121),Z7107,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4392 u45 45),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1396,(R (R Z5448 u38 38) u91 91),Z1396,Z1396⟩,⟨Z2332,Z6418,Z2332,Z2332⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7235,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨Z890,(R Z4671 u48 48),Z890,Z890⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5581,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2649,Z6728,Z2649,Z2649⟩,⟨Z3581,Z7417,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R Z7450 u94 94),(R u1 Z16 1)⟩,⟨Z940,Z4712,Z940,Z940⟩,⟨Z1761,(R (R Z5692 u38 38) u48 48),Z1761,Z1761⟩,⟨Z2689,Z6818,Z2689,Z2689⟩⟩,⟨⟨Z175,Z3879,(R Z7644 u94 94),Z175⟩,⟨Z1121,Z5182,Z1121,Z1121⟩,⟨(R u103 Z2004 103),Z5962,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2843 117),(R Z6995 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4284 u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5336,Z1235,Z1235⟩,⟨Z2194,Z6234,Z2194,Z2194⟩,⟨Z3072,(R Z7135 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z709 15),(R Z4490 u38 38),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1450,(R (R Z5490 u48 48) u91 91),Z1450,Z1450⟩,⟨Z2487,Z6506,Z2487,Z2487⟩,⟨Z3384,Z7266,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,Z7480,(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z5081 u48 48),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1808 103),(R Z5796 u48 48),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2718,Z6886,Z2718,Z2718⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4132 u91 91),(R Z7694 u94 94),(R (R Z250 u14 14) u38 38)⟩,⟨Z1155,(R Z5217 u91 91),Z1155,Z1155⟩,⟨(R u103 Z2025 103),Z6034,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2898,Z7042,Z2898,Z2898⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4311,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1310 u58 58),(R Z5396 u45 45),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2224,Z6302,Z2224,Z2224⟩,⟨(R u128 Z3095 128),Z7190,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u15 Z725 15),Z4608,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u62 Z1507 62),(R Z5527 u38 38),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6562 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R Z7333 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3797,(R Z7522 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5107 u45 45),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R (R Z5820 u45 45) u48 48),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z6912,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4172,(R Z7749 u94 94),(R u4 Z335 4)⟩,⟨Z1176,(R Z5278 u48 48),Z1176,Z1176⟩,⟨(R u103 Z2062 103),Z6110,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2936 121),Z7079,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4355 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1340 u94 94),(R (R Z5419 u38 38) u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2267 u48 48),Z6358,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u128 Z3243 128),(R Z7217 u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4648 u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1583 96),(R Z5565 u45 45),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2609,Z6646,Z2609,Z2609⟩,⟨Z3543,Z7385,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3839,(R Z7588 u94 94),(R u4 Z158 4)⟩,⟨Z1076,Z5162,Z1076,Z1076⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5843 u48 48),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2783 117),Z6943,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4224 u45 45),Z7821,(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),Z5306,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),Z6178,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),Z7112,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z644,Z4398,Z644,Z644⟩,⟨Z1409,(R (R Z5453 u38 38) u91 91),Z1409,Z1409⟩,⟨(R Z2344 u110 110),Z6442,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3331,Z7242,Z3331,Z3331⟩⟩,⟨⟨Z899,Z4676,Z899,Z899⟩,⟨(R u1 Z1663 1),(R (R Z5673 u38 38) u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z6753,Z2662,Z2662⟩,⟨Z3586,(R Z7424 u94 94),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7455,(R u65 Z21 65)⟩,⟨Z947,Z4726,Z947,Z947⟩,⟨Z1765,(R Z5697 u38 38),Z1765,Z1765⟩,⟨Z2696,Z6823,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z202 65),Z3883,(R Z7649 u94 94),(R u65 Z202 65)⟩,⟨(R Z1126 u94 94),Z5189,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2010 103),Z5978,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2847 117),Z7003,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z436,Z4290,Z436,Z436⟩,⟨(R u121 Z1268 121),(R (R Z5355 u38 38) u45 45),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6250,Z2207,Z2207⟩,⟨(R u128 Z3083 128),Z7145,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4496 u38 38),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1471 u61 61),(R Z5495 u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u128 Z2497 128),(R Z6533 u94 94),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3417,Z7275,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3756,(R Z7491 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z5087,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5802,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z6898,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4143 u38 38),Z7703,(R u78 Z263 78)⟩,⟨Z1160,Z5226,Z1160,Z1160⟩,⟨(R u103 Z2029 103),Z6050,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2904,Z7047,Z2904,Z2904⟩⟩,⟨⟨Z546,(R (R Z4322 u38 38) u91 91),Z546,Z546⟩,⟨Z1316,(R Z5400 u48 48),Z1316,Z1316⟩,⟨Z2236,(R Z6310 u94 94),Z2236,Z2236⟩,⟨Z3102,Z7194,Z3102,Z3102⟩⟩,⟨⟨Z758,(R (R Z4622 u45 45) u48 48),Z758,Z758⟩,⟨Z1553,(R Z5551 u45 45),Z1553,Z1553⟩,⟨(R Z2581 u58 58),Z6582,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3496,Z7344,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3806,Z7533,(R u4 Z143 4)⟩,⟨(R u53 Z1032 53),Z5112,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R Z5825 u45 45),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),Z6920,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4179,(R Z7761 u94 94),(R u4 Z345 4)⟩,⟨Z1180,(R Z5287 u45 45),Z1180,Z1180⟩,⟨Z2067,(R Z6129 u94 94),Z2067,Z2067⟩,⟨(R u121 Z2940 121),Z7087,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4366 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1346,(R Z5425 u91 91),Z1346,Z1346⟩,⟨Z2276,Z6370,Z2276,Z2276⟩,⟨Z3263,Z7225,Z3263,Z3263⟩⟩,⟨⟨Z859,(R Z4653 u48 48),Z859,Z859⟩,⟨(R u96 Z1637 96),(R Z5569 u48 48),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2623,Z6678,Z2623,Z2623⟩,⟨Z3550,(R Z7401 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3858,(R Z7595 u94 94),(R u68 Z163 68)⟩,⟨Z1090,(R Z5167 u45 45),Z1090,Z1090⟩,⟨Z1954,(R Z5849 u48 48),Z1954,Z1954⟩,⟨(R Z2805 u126 126),Z6971,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z384,Z4238,Z384,Z384⟩,⟨Z1211,(R (R Z5315 u38 38) u91 91),Z1211,Z1211⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z6193 u94 94),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u57 Z3012 57),(R Z7118 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4410,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1418,(R Z5476 u91 91),Z1418,Z1418⟩,⟨Z2401,Z6462,Z2401,Z2401⟩,⟨Z3352,(R Z7248 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z908,Z4684,Z908,Z908⟩,⟨(R u65 Z1694 65),(R Z5677 u38 38),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z6781,Z2667,Z2667⟩,⟨Z3593,Z7428,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,Z7435,(R u1 Z8 1)⟩,⟨Z916,Z4696,Z916,Z916⟩,⟨(R u42 Z1726 42),(R (R Z5683 u38 38) u45 45),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2673,Z6795,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z168 68),Z3866,Z7630,(R u68 Z168 68)⟩,⟨Z1101,(R Z5173 u48 48),Z1101,Z1101⟩,⟨Z1969,Z5861,Z1969,Z1969⟩,⟨(R u53 Z2817 53),Z6979,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4254 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1217 96),(R Z5323 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6206,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u121 Z3027 121),Z7125,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z4480 u38 38),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u96 Z1433 96),(R (R Z5482 u45 45) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u103 Z2438 103),Z6484,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3372,(R Z7254 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,Z7463,(R u65 Z26 65)⟩,⟨(R Z967 u91 91),Z5070,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1790 u39 39),(R Z5706 u38 38),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2706,Z6853,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z213 65),Z3938,Z7668,(R u65 Z213 65)⟩,⟨Z1132,(R Z5201 u48 48),Z1132,Z1132⟩,⟨(R u103 Z2016 103),Z5994,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2881 u64 64),Z7013,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4296,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1282 u91 91),Z5384,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2216,Z6266,Z2216,Z2216⟩,⟨Z3088,Z7177,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z718 15),(R Z4512 u38 38),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1490,(R Z5503 u91 91),Z1490,Z1490⟩,⟨Z2507,(R Z6542 u94 94),Z2507,Z2507⟩,⟨Z3428,Z7296,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3780,Z7507,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5095 u48 48) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z5808,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z6905,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,(R Z4159 u45 45),(R Z7736 u94 94),Z281⟩,⟨Z1165,Z5232,Z1165,Z1165⟩,⟨(R (R Z2055 u39 39) u48 48),Z6070,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u57 Z2927 57),Z7070,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4342 u48 48) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1330,Z5407,Z1330,Z1330⟩,⟨Z2241,Z6322,Z2241,Z2241⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7200,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4632 u45 45),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1568,Z5556,Z1568,Z1568⟩,⟨Z2600,Z6606,Z2600,Z2600⟩,⟨Z3505,(R Z7359 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3828,(R Z7568 u94 94),(R u4 Z151 4)⟩,⟨(R u117 Z1059 117),(R Z5134 u38 38),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R (R Z1893 u38 38) u39 39) u45 45),(R Z5832 u45 45),(R (R (R Z1893 u38 38) u39 39) u45 45),(R (R (R Z1893 u38 38) u39 39) u45 45)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6934,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4194 u91 91),Z7785,(R u4 Z353 4)⟩,⟨Z1189,(R Z5294 u48 48),Z1189,Z1189⟩,⟨Z2073,Z6146,Z2073,Z2073⟩,⟨(R u121 Z2945 121),(R Z7097 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z595,Z4387,Z595,Z595⟩,⟨Z1364,(R (R Z5445 u38 38) u91 91),Z1364,Z1364⟩,⟨(R Z2292 u106 106),(R Z6409 u94 94),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7231,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨Z885,(R Z4664 u48 48),Z885,Z885⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5576,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2646,Z6719,Z2646,Z2646⟩,⟨Z3574,Z7411,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,Z7442,(R u1 Z13 1)⟩,⟨Z928,Z4706,Z928,Z928⟩,⟨Z1744,(R (R Z5688 u38 38) u48 48),Z1744,Z1744⟩,⟨Z2680,Z6801,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z172 68),Z3875,Z7640,(R u68 Z172 68)⟩,⟨Z1114,Z5178,Z1114,Z1114⟩,⟨(R Z1974 u110 110),(R Z5914 u94 94),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2834 117),Z6989,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4277,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1223 96),(R Z5332 u45 45),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6222,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z3039 121),(R Z7131 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4484 u38 38) u45 45),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1439 96),(R (R Z5487 u45 45) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2450 u79 79),Z6498,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3378,Z7260,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,Z7471,(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z5076 u38 38),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1802 103),(R Z5792 u45 45),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2715,Z6861,Z2715,Z2715⟩⟩,⟨⟨Z225,Z4126,(R Z7689 u94 94),Z225⟩,⟨Z1151,(R Z5213 u91 91),Z1151,Z1151⟩,⟨(R u103 Z2022 103),Z6018,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u128 Z2893 128),Z7038,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z509,Z4304,Z509,Z509⟩,⟨Z1300,(R (R Z5390 u45 45) u48 48),Z1300,Z1300⟩,⟨Z2221,Z6286,Z2221,Z2221⟩,⟨Z3092,Z7185,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z722 15),(R Z4596 u48 48),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1498 u94 94),(R (R Z5524 u38 38) u45 45),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6557 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3471,Z7304,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,Z7513,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5099 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R (R Z5817 u45 45) u48 48),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z6909,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4168,(R Z7743 u94 94),(R u103 Z323 103)⟩,⟨Z1172,(R Z5252 u38 38),Z1172,Z1172⟩,⟨(R u103 Z2059 103),Z6090,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2932 121),Z7074,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4349 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1337 u94 94),Z5412,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2246 42),Z6340,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7212,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4639 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u15 Z1572 15),(R Z5561 u45 45),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2606,Z6634,Z2606,Z2606⟩,⟨Z3536,Z7368,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3833,Z7579,(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R Z5158 u48 48),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),(R Z5839 u48 48),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6938,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z367 68),Z4218,Z7801,(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),Z5300,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6162,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2999,(R Z7108 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z633 78),(R Z4393 u48 48),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1398,(R (R Z5449 u38 38) u91 91),Z1398,Z1398⟩,⟨Z2334,Z6426,Z2334,Z2334⟩,⟨Z3317,Z7236,Z3317,Z3317⟩⟩,⟨⟨Z892,(R Z4672 u48 48),Z892,Z892⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5583,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2658,Z6745,Z2658,Z2658⟩,⟨Z3582,Z7420,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R Z7451 u94 94),(R u1 Z17 1)⟩,⟨Z941,Z4718,Z941,Z941⟩,⟨(R Z1762 u106 106),(R Z5693 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2690,(R Z6819 u94 94),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z176 1),Z3880,(R Z7645 u94 94),(R u1 Z176 1)⟩,⟨(R Z1123 u94 94),Z5183,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2007 103),Z5966,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6998 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4286 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5337,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6238,Z2196,Z2196⟩,⟨(R (R Z3073 u58 58) u64 64),Z7137,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4491 u38 38),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1453,(R (R Z5491 u48 48) u91 91),Z1453,Z1453⟩,⟨(R u128 Z2488 128),Z6510,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3412,Z7267,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,Z7481,(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z5082,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,(R Z5798 u48 48),Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z6892,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4133,(R Z7695 u94 94),(R (R Z254 u14 14) u38 38)⟩,⟨Z1156,(R Z5219 u91 91),Z1156,Z1156⟩,⟨(R u103 Z2026 103),Z6038,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2901,(R Z7043 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R Z543 u91 91),Z4312,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1311 u58 58),(R Z5397 u48 48),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2225,Z6306,Z2225,Z2225⟩,⟨(R u128 Z3096 128),Z7191,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u15 Z728 15),Z4609,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u62 Z1509 62),(R Z5528 u38 38),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6570,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,Z7334,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R Z7525 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,(R Z5108 u48 48),Z1018,Z1018⟩,⟨(R u68 Z1857 68),(R (R Z5822 u45 45) u48 48),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z6914,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4175,(R Z7751 u94 94),(R u4 Z339 4)⟩,⟨Z1177,Z5281,Z1177,Z1177⟩,⟨(R u103 Z2064 103),Z6114,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2937 121),Z7080,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4356 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1342,(R Z5422 u91 91),Z1342,Z1342⟩,⟨Z2273,(R Z6361 u94 94),Z2273,Z2273⟩,⟨(R u128 Z3245 128),Z7220,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4649 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1588 96),(R Z5566 u48 48),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2610,Z6654,Z2610,Z2610⟩,⟨Z3546,Z7395,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3840,(R Z7589 u94 94),(R u68 Z160 68)⟩,⟨Z1078,Z5164,Z1078,Z1078⟩,⟨(R u117 Z1914 117),(R Z5844 u48 48),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2785 117),Z6944,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4226 u48 48),Z7825,(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),Z5309,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2126 121),Z6182,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3003 57),Z7113,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z645,Z4404,Z645,Z645⟩,⟨Z1410,(R (R Z5473 u45 45) u91 91),Z1410,Z1410⟩,⟨(R Z2345 u110 110),(R Z6453 u94 94),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3339,Z7243,Z3339,Z3339⟩⟩,⟨⟨Z901,Z4678,Z901,Z901⟩,⟨(R u1 Z1672 1),(R Z5674 u38 38),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,(R Z6754 u94 94),Z2663,Z2663⟩,⟨Z3587,Z7425,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7456,(R u65 Z22 65)⟩,⟨Z950,Z4728,Z950,Z950⟩,⟨Z1773,(R Z5698 u38 38),Z1773,Z1773⟩,⟨Z2700,Z6824,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z206 65),Z3884,(R Z7650 u94 94),(R u65 Z206 65)⟩,⟨(R Z1127 u94 94),Z5191,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2011 103),Z5982,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7004,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z440,Z4292,Z440,Z440⟩,⟨(R u121 Z1270 121),(R (R Z5356 u38 38) u48 48),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,(R Z6253 u94 94),Z2210,Z2210⟩,⟨(R u128 Z3084 128),Z7161,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4499 u38 38),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1472 u61 61),(R Z5496 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2498,(R Z6534 u94 94),Z2498,Z2498⟩,⟨Z3418,Z7280,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3763,Z7499,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R Z5088 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z5803,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z6899,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4153,Z7707,(R u78 Z268 78)⟩,⟨Z1161,(R Z5227 u45 45),Z1161,Z1161⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨(R u128 Z2905 128),Z7048,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4324 u38 38) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,(R Z5402 u48 48),Z1317,Z1317⟩,⟨Z2237,Z6313,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7195,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4624 u45 45) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1564,(R Z5552 u48 48),Z1564,Z1564⟩,⟨(R Z2582 u58 58),Z6590,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3498,Z7347,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3809,Z7536,(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),Z5114,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1863 68),(R Z5827 u45 45),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),Z6923,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4186,(R Z7766 u94 94),(R u4 Z346 4)⟩,⟨Z1181,(R Z5288 u45 45),Z1181,Z1181⟩,⟨Z2068,(R Z6130 u94 94),Z2068,Z2068⟩,⟨(R u121 Z2941 121),Z7089,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4368 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1347,(R Z5426 u91 91),Z1347,Z1347⟩,⟨Z2278,Z6378,Z2278,Z2278⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7227,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨Z864,(R Z4656 u48 48),Z864,Z864⟩,⟨(R u96 Z1638 96),(R Z5571 u48 48),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2634,Z6682,Z2634,Z2634⟩,⟨Z3563,Z7402,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3859,Z7599,(R u68 Z164 68)⟩,⟨Z1093,(R Z5168 u45 45),Z1093,Z1093⟩,⟨Z1957,(R Z5851 u48 48),Z1957,Z1957⟩,⟨Z2806,(R Z6972 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z387,Z4240,Z387,Z387⟩,⟨Z1212,(R Z5318 u91 91),Z1212,Z1212⟩,⟨(R u42 Z2138 42),(R Z6194 u94 94),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z3013 57),Z7119,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4417,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1419 u32 32),(R Z5477 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2420 15),Z6470,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3353,(R Z7249 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z911,Z4690,Z911,Z911⟩,⟨(R u65 Z1700 65),(R Z5679 u38 38),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,Z6784,Z2668,Z2668⟩,⟨Z3594,Z7429,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z7438,(R u1 Z9 1)⟩,⟨Z917,Z4698,Z917,Z917⟩,⟨(R Z1735 u38 38),(R (R Z5684 u38 38) u45 45),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2677,(R Z6796 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z169 68),Z3868,(R Z7633 u94 94),(R u68 Z169 68)⟩,⟨Z1103,(R Z5174 u48 48),Z1103,Z1103⟩,⟨(R Z1971 u110 110),Z5865,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2819 53),Z6980,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4256 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1218,(R Z5324 u91 91),Z1218,Z1218⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6210,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u121 Z3028 121),Z7126,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z4481 u38 38) u45 45),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1435,(R (R Z5483 u45 45) u91 91),Z1435,Z1435⟩,⟨Z2439,Z6486,Z2439,Z2439⟩,⟨Z3373,(R Z7255 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,Z7465,(R u65 Z27 65)⟩,⟨(R Z968 u91 91),Z5072,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1791 u39 39),(R (R Z5789 u45 45) u48 48),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2707,Z6854,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z214 65),(R Z3942 u45 45),Z7673,(R u65 Z214 65)⟩,⟨Z1134,Z5207,Z1134,Z1134⟩,⟨(R u103 Z2018 103),Z5998,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R Z2883 u64 64),Z7024,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,Z4298,Z493,Z493⟩,⟨Z1288,Z5386,Z1288,Z1288⟩,⟨Z2217,Z6270,Z2217,Z2217⟩,⟨(R u128 Z3089 128),(R Z7178 u94 94),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4590 u45 45),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1495 u94 94),(R Z5505 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6545 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,(R Z7297 u94 94),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3784,Z7509,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5096 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z5811,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),Z6906,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4162 u48 48),(R Z7738 u94 94),(R u15 Z289 15)⟩,⟨Z1166,Z5234,Z1166,Z1166⟩,⟨(R (R Z2056 u38 38) u48 48),Z6074,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7071,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4344 u48 48) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1334,Z5408,Z1334,Z1334⟩,⟨Z2242,Z6326,Z2242,Z2242⟩,⟨Z3211,Z7204,Z3211,Z3211⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4634 u45 45),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u15 Z1569 15),Z5558,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2601,Z6610,Z2601,Z2601⟩,⟨Z3506,Z7362,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3829,Z7575,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R Z5135 u38 38),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5834 u45 45),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2757 53),Z6935,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4198,Z7788,(R u68 Z361 68)⟩,⟨Z1192,(R Z5295 u48 48),Z1192,Z1192⟩,⟨Z2076,Z6150,Z2076,Z2076⟩,⟨(R u121 Z2974 121),Z7098,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z599,Z4388,Z599,Z599⟩,⟨Z1367,(R (R (R Z5446 u38 38) u45 45) u91 91),Z1367,Z1367⟩,⟨Z2293,(R Z6410 u94 94),Z2293,Z2293⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7232,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨Z887,(R Z4669 u48 48),Z887,Z887⟩,⟨(R u96 Z1649 96),Z5578,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2647,Z6722,Z2647,Z2647⟩,⟨Z3575,Z7412,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,(R Z7444 u94 94),(R u1 Z14 1)⟩,⟨Z935,Z4708,Z935,Z935⟩,⟨Z1750,(R (R Z5689 u38 38) u48 48),Z1750,Z1750⟩,⟨Z2683,Z6803,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z173 68),Z3876,Z7641,(R u68 Z173 68)⟩,⟨Z1115,Z5179,Z1115,Z1115⟩,⟨(R Z1975 u110 110),Z5954,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6990,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4278,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R Z5333 u48 48),Z1224,Z1224⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨(R Z3050 u91 91),(R Z7132 u94 94),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4486 u38 38) u48 48),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1444 u91 91),(R (R Z5488 u48 48) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2485,Z6501,Z2485,Z2485⟩,⟨Z3380,Z7262,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7476,(R u65 Z31 65)⟩,⟨(R u4 Z976 4),Z5079,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1803 103),(R Z5793 u45 45),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2716,Z6876,Z2716,Z2716⟩⟩,⟨⟨Z228,Z4128,(R Z7691 u94 94),Z228⟩,⟨Z1153,(R (R Z5214 u45 45) u91 91),Z1153,Z1153⟩,⟨(R u103 Z2023 103),Z6022,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2895,Z7040,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z512 15),Z4309,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1302,(R Z5393 u45 45),Z1302,Z1302⟩,⟨Z2222,Z6294,Z2222,Z2222⟩,⟨Z3093,Z7186,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z723 15),Z4602,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1499,(R (R Z5525 u38 38) u48 48),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6560 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3472,Z7305,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3793,Z7516,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5101 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R (R Z5818 u45 45) u48 48),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),Z6910,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4169,(R Z7745 u94 94),(R Z328 u79 79)⟩,⟨Z1174,(R Z5257 u38 38),Z1174,Z1174⟩,⟨(R u103 Z2060 103),Z6094,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2933 121),Z7076,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4350 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1338,Z5414,Z1338,Z1338⟩,⟨(R u42 Z2256 42),Z6342,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7213,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4640 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1573 15),(R Z5562 u45 45),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2607,Z6642,Z2607,Z2607⟩,⟨Z3539,Z7371,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3835,Z7582,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),Z5159,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5840 u48 48),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2780 117),Z6940,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4220,Z7806,(R u68 Z371 68)⟩,⟨(R Z1204 u32 32),Z5302,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u121 Z2121 121),Z6170,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3000 57),Z7109,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4394 u48 48),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1403,(R (R Z5450 u38 38) u91 91),Z1403,Z1403⟩,⟨Z2336,Z6430,Z2336,Z2336⟩,⟨Z3319,(R Z7238 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z895,Z4673,Z895,Z895⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5585,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2660,Z6749,Z2660,Z2660⟩,⟨Z3583,Z7421,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7453,(R u1 Z18 1)⟩,⟨Z942,Z4719,Z942,Z942⟩,⟨(R Z1763 u106 106),(R Z5694 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2693,Z6820,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z180 1),Z3881,(R Z7646 u94 94),(R u1 Z180 1)⟩,⟨(R Z1124 u94 94),Z5186,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2008 103),Z5970,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2845 117),(R Z6999 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4287 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5339,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6242,Z2198,Z2198⟩,⟨(R (R Z3074 u58 58) u64 64),Z7140,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4492 u38 38),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1469 u61 61),(R (R Z5493 u48 48) u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2489,Z6524,Z2489,Z2489⟩,⟨Z3413,Z7269,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3729,Z7486,Z35⟩,⟨(R u4 Z984 4),Z5083,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,(R Z5799 u48 48),Z1818,Z1818⟩,⟨(R u53 Z2722 53),Z6893,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z258,Z4134,Z7699,Z258⟩,⟨Z1157,(R Z5221 u91 91),Z1157,Z1157⟩,⟨(R u103 Z2027 103),Z6042,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u128 Z2902 128),Z7044,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4314 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1312 u58 58),(R Z5398 u48 48),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2233,Z6308,Z2233,Z2233⟩,⟨(R u128 Z3097 128),(R Z7192 u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u15 Z729 15),Z4618,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u62 Z1518 62),(R Z5529 u38 38),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2560,Z6578,Z2560,Z2560⟩,⟨Z3493,Z7337,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3800,(R Z7528 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z5109,Z1023,Z1023⟩,⟨(R u68 Z1859 68),(R Z5823 u45 45),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z6915,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4176,(R Z7757 u94 94),(R u4 Z340 4)⟩,⟨Z1178,(R (R Z5285 u45 45) u48 48),Z1178,Z1178⟩,⟨(R u103 Z2065 103),Z6118,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2938 121),Z7083,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4358 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1343,(R (R Z5423 u45 45) u91 91),Z1343,Z1343⟩,⟨Z2274,(R Z6362 u94 94),Z2274,Z2274⟩,⟨(R u128 Z3247 128),Z7221,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4650 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1594,(R Z5567 u48 48),Z1594,Z1594⟩,⟨Z2611,Z6662,Z2611,Z2611⟩,⟨Z3547,Z7399,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3841,(R Z7591 u94 94),(R u68 Z161 68)⟩,⟨Z1087,(R (R Z5165 u45 45) u48 48),Z1087,Z1087⟩,⟨(R u117 Z1917 117),(R Z5846 u48 48),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2786 117),Z6950,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4228 u48 48),Z7835,(R u68 Z378 68)⟩,⟨Z1209,Z5311,Z1209,Z1209⟩,⟨(R u121 Z2128 121),Z6186,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),Z7115,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4406,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1415 u32 32),(R (R Z5474 u48 48) u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2346 u110 110),(R Z6454 u94 94),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3341,Z7245,Z3341,Z3341⟩⟩,⟨⟨Z903,Z4680,Z903,Z903⟩,⟨(R u65 Z1689 65),(R Z5675 u38 38),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6755,Z2665,Z2665⟩,⟨Z3589,Z7426,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z7458,(R u65 Z23 65)⟩,⟨Z956,Z5059,Z956,Z956⟩,⟨(R Z1787 u39 39),(R Z5699 u38 38),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2701,Z6826,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z207 65),Z3885,Z7655,(R u65 Z207 65)⟩,⟨(R Z1128 u94 94),(R Z5193 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2012 103),(R Z5989 u94 94),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2859,Z7006,Z2859,Z2859⟩⟩,⟨⟨(R Z461 u14 14),Z4293,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5360 u38 38),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2211,(R Z6254 u94 94),Z2211,Z2211⟩,⟨(R u128 Z3085 128),Z7170,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4502 u38 38),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1473 u61 61),(R Z5498 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u128 Z2499 128),(R Z6537 u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3422,Z7284,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3775,Z7501,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5090 u38 38) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z5804,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),Z6901,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4156,Z7716,(R u78 Z269 78)⟩,⟨Z1162,(R Z5228 u48 48),Z1162,Z1162⟩,⟨(R (R (R Z2051 u38 38) u39 39) u48 48),Z6058,(R (R (R Z2051 u38 38) u39 39) u48 48),(R (R (R Z2051 u38 38) u39 39) u48 48)⟩,⟨Z2908,Z7050,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z551 4),(R Z4334 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1322,Z5403,Z1322,Z1322⟩,⟨Z2238,Z6314,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7196,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4626 u45 45),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u15 Z1565 15),Z5553,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2585 u58 58),Z6592,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3500,Z7351,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3823,Z7537,(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),(R Z5129 u38 38),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),(R Z5828 u45 45),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z6926,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4187,Z7771,(R u4 Z347 4)⟩,⟨Z1182,(R Z5289 u45 45),Z1182,Z1182⟩,⟨Z2070,Z6134,Z2070,Z2070⟩,⟨(R u121 Z2942 121),Z7093,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4374 u38 38),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1349,(R Z5427 u91 91),Z1349,Z1349⟩,⟨(R Z2289 u106 106),Z6394,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u128 Z3298 128),(R Z7228 u94 94),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z869,(R Z4658 u48 48),Z869,Z869⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5572,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2635,Z6702,Z2635,Z2635⟩,⟨Z3566,Z7405,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3860,Z7600,(R u68 Z165 68)⟩,⟨Z1098,(R Z5169 u45 45),Z1098,Z1098⟩,⟨Z1962,Z5854,Z1962,Z1962⟩,⟨(R u53 Z2807 53),Z6973,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4242,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),(R (R Z5319 u45 45) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u42 Z2140 42),(R Z6196 u94 94),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z3014 57),Z7120,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4418,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1420 u32 32),(R Z5478 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2428,Z6473,Z2428,Z2428⟩,⟨Z3355,(R Z7250 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z913,Z4692,Z913,Z913⟩,⟨Z1706,(R (R (R Z5680 u38 38) u45 45) u48 48),Z1706,Z1706⟩,⟨Z2669,Z6787,Z2669,Z2669⟩,⟨Z3596,Z7431,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35587 ok35587)
