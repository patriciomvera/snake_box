import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s30344 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326217) (lf 1153049062720471132) (lf 90117)) (node (lf 12148056227) (lf 1144034160575987717) (lf 12148056227) (lf 12148056227)) (node (lf 14295802051) (lf 1080980466318344268) (lf 14295802051) (lf 14295802051)) (node (lf 9445746396616225063072) (lf 1153022669206519822) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1384593) (lf 3457357) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 1144008871808434220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412365) (lf 8855419056655101018196) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056429) (lf 7969714098252183502870) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 8265096203806836424750) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 78071969841166) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 7969849211738563002400) (lf 974965) (lf 974965))) (node (node (lf 10805797013) (lf 1135009369000722437) (lf 10805797013) (lf 10805797013)) (node (lf 16711622825) (lf 8486511179185817124916) (lf 16711622825) (lf 16711622825)) (node (lf 53332555817037) (lf 792710504258076684) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775325369) (lf 1153029268558086192) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1204359) (lf 3277079) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1117019159478976517) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575395639430) (lf 1080987063388209228) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1153035863346249742) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3473755) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 9298122878036193493036) (lf 26941189349415) (lf 26941189349415)) (node (lf 131956429430928) (lf 9298140915524447191126) (lf 131956429430928) (lf 131956429430928)) (node (lf 16980517101) (lf 7969930271034297679894) (lf 16980517101) (lf 16980517101))) (node (node (lf 46732801155093) (lf 1144008871808172039) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 8486511175887282241582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 936838889090973732) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023635) (lf 792723698397610020) (lf 2023635) (lf 2023635))) (node (node (lf 2214813719) (lf 126450682920965) (lf 2214813719) (lf 2214813719)) (node (lf 33539064504365) (lf 1144016568389828666) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353237) (lf 8117504218126684389388) (lf 16980353237) (lf 16980353237)) (node (lf 1007675) (lf 8117504242315940200504) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1351813) (lf 3211569) (lf 1351813) (lf 1351813)) (node (lf 12416524455) (lf 7822203208151649861676) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 1144030862041055310) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642313) (lf 7010501419716539875348) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 9372080991117006307372) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 9150593986731289870426) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194343) (lf 855768595756974106) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429642899) (lf 1116988373152940039) (lf 14429642899) (lf 14429642899)) (node (lf 12416508055) (lf 8264979113515059462196) (lf 12416508055) (lf 12416508055)) (node (lf 136903762043093) (lf 108858295500860) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712114357) (lf 1153049058962374692) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228046863) (lf 126452763508814) (lf 4228046863) (lf 4228046863)) (node (lf 17114325167) (lf 8265105217603160948794) (lf 17114325167) (lf 17114325167)) (node (lf 745551) (lf 7010438366023221690382) (lf 745551) (lf 745551)) (node (lf 2089087) (lf 990906273405468732) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204817) (lf 3350935) (lf 204817) (lf 204817)) (node (lf 11611234467) (lf 9371756731943835041836) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 1135030259721961550) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016041) (lf 7674728321559367811092) (lf 16712016041) (lf 16712016041))) (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526737) (lf 95662746730542) (lf 97318524526737) (lf 97318524526737)) (node (lf 117112149942421) (lf 9371981940512506298464) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363505) (lf 7010555469509138186272) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14563877015) (lf 1035926877187244037) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119897) (lf 8043735278220454035508) (lf 66524279119897) (lf 66524279119897)) (node (lf 9150593986187843141784) (lf 7305550241306580729868) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2040055) (lf 7674674293757002055728) (lf 2040055) (lf 2040055))) (node (node (lf 11476967587) (lf 1144030862511161428) (lf 11476967587) (lf 11476967587)) (node (lf 140749837828256) (lf 9298239979323086733370) (lf 140749837828256) (lf 140749837828256)) (node (lf 53332287299617) (lf 7969714093854136991758) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249050849) (lf 7674737355146901635140) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 548871) (lf 3293453) (lf 548871) (lf 548871)) (node (lf 12148121765) (lf 1035951066443415557) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 1008923970718318668) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906709701) (lf 7231979438893234110478) (lf 15906709701) (lf 15906709701))) (node (node (lf 1646761) (lf 3211601) (lf 1646761) (lf 1646761)) (node (lf 97318390292645) (lf 1116987273641574444) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418185) (lf 8486511196778003169364) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958091) (lf 1153011674626949142) (lf 1958091) (lf 1958091))) (node (node (lf 10134659219) (lf 810742494416699399) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 9371900848231422787630) (lf 1466531) (lf 1466531)) (node (lf 5839052823) (lf 936830092997951508) (lf 5839052823) (lf 5839052823)) (node (lf 974947) (lf 1153029267484344352) (lf 974947) (lf 974947))) (node (node (lf 14832328853) (lf 1144016568860000314) (lf 14832328853) (lf 14832328853)) (node (lf 34638710399003) (lf 9371954894725486215220) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718605901) (lf 7674674273965792755724) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905641107641) (lf 1153035865627951152) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335435) (lf 3178789) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 1144040757645852677) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 1135033558256894028) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 1153049057485979662) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 9298140892434703007788) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 16980484269) (lf 6493974574551758274586) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182981059645284720644) (lf 95666571952174) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 99517816152213) (lf 9371954891426951331886) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 96763667513392) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 828752495416639524) (lf 1728691) (lf 1728691))) (node (node (lf 2214780943) (lf 139646903238732) (lf 2214780943) (lf 2214780943)) (node (lf 1564735) (lf 1008908577555464250) (lf 1564735) (lf 1564735)) (node (lf 8523620443) (lf 1153049057351761932) (lf 8523620443) (lf 8523620443)) (node (lf 2056379) (lf 891817184522125372) (lf 2056379) (lf 2056379)))) (node (node (node (lf 319495) (lf 3178809) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 9150368781461153497132) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 1117010363385823310) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205487591464) (lf 6789194534027151147028) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81605370723237347941498886) (lf 3457393) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 8043591159733843034158) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133264076821) (lf 9150621008329054142554) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040911023) (lf 1153025968546758682) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797335) (lf 1144009971790233646) (lf 2214797335) (lf 2214797335)) (node (lf 12819161239) (lf 963869282075770932) (lf 12819161239) (lf 12819161239)) (node (lf 123709622509721) (lf 138003473989692) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007253) (lf 8560081975002093977638) (lf 2007253) (lf 2007253))) (node (node (lf 1318945) (lf 136348368306254) (lf 1318945) (lf 1318945)) (node (lf 12819243169) (lf 9371909862027747311674) (lf 12819243169) (lf 12819243169)) (node (lf 1040471) (lf 8559964868217642598414) (lf 1040471) (lf 1040471)) (node (lf 9445881521099734106302) (lf 140751984590908) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598041) (lf 3227973) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 7896044227642150830124) (lf 12550791339) (lf 12550791339)) (node (lf 51132458639373) (lf 1135039055815114830) (lf 51132458639373) (lf 51132458639373)) (node (lf 909421) (lf 1153049057888632852) (lf 909421) (lf 909421))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 16174686383) (lf 1135002771931103278) (lf 16174686383) (lf 16174686383)) (node (lf 134704738771141) (lf 9298276029010826690656) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347121) (lf 1153018272367902752) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12416458905) (lf 1135006070465789957) (lf 12416458905) (lf 12416458905)) (node (lf 1405189058262794264) (lf 9298113875234985246772) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6107586635) (lf 7674512144379207122956) (lf 6107586635) (lf 6107586635)) (node (lf 16577781975) (lf 882802288551755824) (lf 16577781975) (lf 16577781975))) (node (node (lf 801734203301724323) (lf 1008923973201428566) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13624713411) (lf 9372080998813587701818) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 7674584203072756809742) (lf 123709890961569) (lf 123709890961569)) (node (lf 17248952545) (lf 1153042464039993412) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 286739) (lf 3178773) (lf 286739) (lf 286739)) (node (lf 10846892702916925472774) (lf 1117015861816655968) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821732469624815622) (lf 1135024762163740748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15637979301) (lf 1153025967741452302) (lf 15637979301) (lf 15637979301))) (node (node (lf 1812045835) (lf 3211609) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577741) (lf 8265096202707324796972) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 9371954912317672259668) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941613) (lf 1153022669743390742) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 963864887183458348) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 9298122879135705120814) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1130507970409906202) (lf 135804250415255) (lf 135804250415255)) (node (lf 811059) (lf 8117504229121800667168) (lf 811059) (lf 811059))) (node (node (lf 14832377997) (lf 5235113991) (lf 14832377997) (lf 14832377997)) (node (lf 94905178124558541550600218) (lf 9298276004821570879540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556749) (lf 140746884087820) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445854497302812360888) (lf 855785088431390776) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597603) (lf 3326245) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 1135043454465704056) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1135043453861691468) (lf 7047028805) (lf 7047028805)) (node (lf 135805189808295) (lf 1153006176934510612) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797105876965343236) (lf 3211625) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 9150593961442522431532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698586323) (lf 9150666042126304673878) (lf 14698586323) (lf 14698586323)) (node (lf 7584211023) (lf 1153009475872096282) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295441557) (lf 1008901982968873006) (lf 14295441557) (lf 14295441557)) (node (lf 1098979476296319140) (lf 9372026949020989390894) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426865689) (lf 140749300326448) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131093) (lf 855774093315112996) (lf 8121131093) (lf 8121131093))) (node (node (lf 270351) (lf 117656670355534) (lf 270351) (lf 270351)) (node (lf 8523341871) (lf 1135009369000886330) (lf 8523341871) (lf 8523341871)) (node (lf 794711) (lf 7231790287708884205582) (lf 794711) (lf 794711)) (node (lf 14020088513050675216444) (lf 1044939574134423612) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1368199) (lf 3309881) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 810742496161595436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107537483) (lf 1035947767908483150) (lf 6107537483) (lf 6107537483)) (node (lf 15638257833) (lf 1153018271562596372) (lf 15638257833) (lf 15638257833))) (node (node (lf 95667109314694) (lf 3391859) (lf 95667109314694) (lf 95667109314694)) (node (lf 62125695688749) (lf 9297969756748374245422) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762089264516544363790356) (lf 9298239996915272777818) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722499121) (lf 1153040262198132762) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825410069) (lf 98965106835508) (lf 3825410069) (lf 3825410069)) (node (lf 855785096216887446) (lf 1144013269854945332) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136904298930389) (lf 17181925436) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147495) (lf 936839987327369254) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813465) (lf 139646903238734) (lf 15100813465) (lf 15100813465)) (node (lf 17248493745) (lf 9298140900131284402234) (lf 17248493745) (lf 17248493745)) (node (lf 6510321745) (lf 7010456380421731205134) (lf 6510321745) (lf 6510321745)) (node (lf 17249067261) (lf 1153030369009254462) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1253511) (lf 3162439) (lf 1253511) (lf 1253511)) (node (lf 6862972516324592599178) (lf 9297996777246626889772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939107644646129676) (lf 1144052852273938510) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909411) (lf 7010456384819777716246) (lf 909411) (lf 909411))) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 981880382318821422) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206549) (lf 9372063008604333998182) (lf 134705007206549) (lf 134705007206549)) (node (lf 132506789224625) (lf 1153022670414479392) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269787) (lf 102263507484730) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 8855401024664405458996) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 7674566187574735667212) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440295481) (lf 990888681219260464) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88253503491431971867082756) (lf 1144031962022789206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 126450682937420) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441489) (lf 8117315068041846112270) (lf 141302345441489) (lf 141302345441489)) (node (lf 3416479) (lf 1153040265150922822) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 1144037459580928096) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044291) (lf 1117012562409111628) (lf 127008023044291) (lf 127008023044291)) (node (lf 134156258181284) (lf 8117459183229922230286) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 10403029131) (lf 3342681) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693907596) (lf 9371900847131911159852) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353681) (lf 9372081013107238862932) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389501005) (lf 7969849206241004863510) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 1116987274514333740) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 8855419035764380090414) (lf 31339638464533) (lf 31339638464533)) (node (lf 972895731106496662) (lf 1130507970812559392) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056437) (lf 1153042461624074272) (lf 2056437) (lf 2056437))) (node (node (lf 120957017735316) (lf 117656670355532) (lf 120957017735316) (lf 120957017735316)) (node (lf 1126004372998078618) (lf 963872580610654266) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353243) (lf 1153025967607234572) (lf 16980353243) (lf 16980353243)) (node (lf 9445854496202495295672) (lf 140749836877880) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 303109) (lf 3326247) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 1144052852877934716) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 1008922871206674510) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720617126) (lf 720657308266528788) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731940491) (lf 3359083) (lf 9731940491) (lf 9731940491)) (node (lf 105015240155303) (lf 9371981911925203976236) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 9372062999808240975958) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 7674638252865355120666) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 1035923580867362862) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 837768491972378676) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103972048137830297584074776) (lf 936849884207251512) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852433461) (lf 7674728330355460833316) (lf 7852433461) (lf 7852433461))) (node (node (lf 221207) (lf 123151745400837) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 8855392020763685584954) (lf 1564847) (lf 1564847)) (node (lf 6107619407) (lf 5903633721598635327502) (lf 6107619407) (lf 6107619407)) (node (lf 1153060609606975724) (lf 140750642249788) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 598023) (lf 3440955) (lf 598023) (lf 598023)) (node (lf 3959808043) (lf 8264952087519248678956) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 1144034160575987790) (lf 14698504331) (lf 14698504331)) (node (lf 16712081641) (lf 855765297222090772) (lf 16712081641) (lf 16712081641))) (node (node (lf 3288473615) (lf 3375481) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 8264979110216524578862) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237843) (lf 9372081016405773746266) (lf 121510599237843) (lf 121510599237843)) (node (lf 13577312605488510795824) (lf 1153011675298037792) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5973155865) (lf 981883683739484212) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287171734) (lf 1080962874132250676) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9150593986187843240136) (lf 140751447810128) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 7986798679) (lf 1153030367398641702) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813465) (lf 1035944471454072916) (lf 15100813465) (lf 15100813465)) (node (lf 140750240546992) (lf 9150593969139103825978) (lf 140750240546992) (lf 140750240546992)) (node (lf 6510223393) (lf 6789122473134578204686) (lf 6510223393) (lf 6510223393)) (node (lf 17249067249) (lf 8117540274411494113342) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1253509) (lf 3293511) (lf 1253509) (lf 1253509)) (node (lf 33538393350181) (lf 1008900880974053420) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465167) (lf 9298122900026426048596) (lf 5436465167) (lf 5436465167)) (node (lf 811051) (lf 6789122477532624715798) (lf 811051) (lf 811051))) (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 1116988373153202222) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 16845135932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8892402629997261095088) (lf 990879885126238240) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550627467) (lf 1008908577555300357) (lf 12550627467) (lf 12550627467)) (node (lf 16711622809) (lf 8486484157588052852788) (lf 16711622809) (lf 16711622809)) (node (lf 9224362949183415074970) (lf 7674584201973245181964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13872496543863466033208) (lf 8117423173124600873008) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10773132750418941878276) (lf 1008926172358901850) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 46734412161093) (lf 139646433083468) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013430876934635680) (lf 7010555459613533536270) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211529) (lf 1153040265822011472) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 90119) (lf 90119)) (node (lf 99517413531813) (lf 1144034161046044762) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295834821) (lf 1117009263874179148) (lf 14295834821) (lf 14295834821)) (node (lf 843875) (lf 855761998687207438) (lf 843875) (lf 843875))) (node (node (lf 1646737) (lf 3490125) (lf 1646737) (lf 1646737)) (node (lf 90673421184014633310388236) (lf 954857684640317484) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62127843434573) (lf 9150566961834990714964) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941707) (lf 8117288050842128351254) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 126452897726469) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 8855392014166615818286) (lf 12148170915) (lf 12148170915)) (node (lf 5973401671) (lf 936826794463068174) (lf 5973401671) (lf 5973401671)) (node (lf 958563) (lf 8117423164328507850784) (lf 958563) (lf 958563))) (node (node (lf 10805797005) (lf 1135009369605242938) (lf 10805797005) (lf 10805797005)) (node (lf 16711622809) (lf 8855446060660679245876) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057755) (lf 7010555458514021908492) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 1153030368069730352) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 1117019160351539302) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 1117015860944044108) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 8117540248023215046670) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3490139) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 8265123224305089069100) (lf 26941189349391) (lf 26941189349391)) (node (lf 1080987069898621072) (lf 9371927891819419615318) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175177901) (lf 8117504223624242528278) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182836929063844724740) (lf 837765197128482862) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 8855446057362144362542) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 140754334023716) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 7010555471708161441828) (lf 2023603) (lf 2023603))) (node (node (lf 2214813711) (lf 131950321729612) (lf 2214813711) (lf 2214813711)) (node (lf 68723570860085) (lf 954865381221711930) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520916) (lf 1153035863212032012) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2072827) (lf 1153035866164822072) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1613957) (lf 3260721) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 8043564137036567134252) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 981902372551442510) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642281) (lf 7674584206371291693076) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154255887) (lf 3375473) (lf 3154255887) (lf 3154255887)) (node (lf 105015105872015) (lf 6862999539014284247086) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 9298167939321234718810) (lf 1744981) (lf 1744981)) (node (lf 17114734831) (lf 140747823611930) (lf 17114734831) (lf 17114734831))) (node (node (lf 963853893275631750) (lf 1116988374160179246) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577405079) (lf 9150422829054728552500) (lf 16577405079) (lf 16577405079)) (node (lf 119311441764505) (lf 114355853721660) (lf 119311441764505) (lf 119311441764505)) (node (lf 2072821) (lf 6789194543922755797030) (lf 2072821) (lf 2072821))) (node (node (lf 188431) (lf 126452897726542) (lf 188431) (lf 188431)) (node (lf 12819308721) (lf 8855401027962940342330) (lf 12819308721) (lf 12819308721)) (node (lf 1040475) (lf 7305586271203111387150) (lf 1040475) (lf 1040475)) (node (lf 14093884496544902529086) (lf 1044949469739221052) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335889) (lf 3547567) (lf 335889) (lf 335889)) (node (lf 12550774955) (lf 837764093791649836) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140421) (lf 1144037459110920270) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803273) (lf 1153029266679037972) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 963865983540887598) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237829) (lf 9150666047623862812768) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507191877809) (lf 7674638256163890004000) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780629) (lf 1080962875541815348) (lf 10805780629) (lf 10805780629)) (node (lf 1405154423310975000) (lf 8265096207105371308084) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9150593986187708924056) (lf 7674485122781442850828) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17114783975) (lf 8560118009296671146032) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013838499) (lf 1144030862645379156) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 9372026955618059157562) (lf 4765294659) (lf 4765294659)) (node (lf 12986944727638820388896) (lf 8117288046444081840142) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 141303956250849) (lf 8560181070686570725444) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 155659) (lf 3326221) (lf 155659) (lf 155659)) (node (lf 6641602578041397330052) (lf 1080987063388209157) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 1035945568885194828) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906709669) (lf 7674701296663068655630) (lf 15906709669) (lf 15906709669))) (node (node (lf 7379454317793767374980) (lf 3244369) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 1135001672419491884) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 8855446078252865290324) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958059) (lf 792716001816215574) (lf 1958059) (lf 1958059))) (node (node (lf 10403094675) (lf 94566926090284) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 8043744282121173909550) (lf 1466515) (lf 1466515)) (node (lf 119311441748119) (lf 82470016352278) (lf 119311441748119) (lf 119311441748119)) (node (lf 974931) (lf 8117459193125526880288) (lf 974931) (lf 974931))) (node (node (lf 14832328845) (lf 1144016568389681159) (lf 14832328845) (lf 14832328845)) (node (lf 33539064487963) (lf 9298194940028278063156) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555767885) (lf 1153022669072302092) (lf 53332555767885) (lf 53332555767885)) (node (lf 141303956185305) (lf 1153040263674527792) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 1135039056419192944) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 1144040757645852748) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288199) (lf 5903633724897170210836) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 9371927868729675431980) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107603027) (lf 9298167937122211463254) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 720660606801412122) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 954858787440328750) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 8855473078959908634670) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 138000520937520) (lf 53332287332425) (lf 53332287332425)) (node (lf 1126035163149123762) (lf 7010591500505180471332) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 4228128791) (lf 139647037456460) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 1035930175722340410) (lf 4228341807) (lf 4228341807)) (node (lf 794715) (lf 5534689832924518449166) (lf 794715) (lf 794715)) (node (lf 2072701) (lf 936853181466918972) (lf 2072701) (lf 2072701)))) (node (node (node (lf 581639) (lf 3211577) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 9297942734051098345516) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 1135024762163740750) (lf 15638143177) (lf 15638143177)) (node (lf 16175145191) (lf 792714902304587796) (lf 16175145191) (lf 16175145191))) (node (node (lf 783705509597364358) (lf 3482023) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 8264952088618760306734) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 9298194960918998990938) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718383) (lf 7969930273233320935450) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410071) (lf 1144009971319816199) (lf 3825410071) (lf 3825410071)) (node (lf 16577454247) (lf 981883680853688372) (lf 16577454247) (lf 16577454247)) (node (lf 136903762043081) (lf 127550328954940) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007221) (lf 1153018272770555942) (lf 2007221) (lf 2007221))) (node (node (lf 6509830161) (lf 136348502523982) (lf 6509830161) (lf 6509830161)) (node (lf 17248542897) (lf 8265123232001670463546) (lf 17248542897) (lf 17248542897)) (node (lf 1040463) (lf 1153003977508569102) (lf 1040463) (lf 1040463)) (node (lf 1153061709118619838) (lf 140752253059132) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 598057) (lf 3260741) (lf 598057) (lf 598057)) (node (lf 11745452171) (lf 8043618180232095678508) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 1144046255204073550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893027) (lf 5903651740395191353366) (lf 893027) (lf 893027))) (node (node (lf 10805715087) (lf 3416479) (lf 10805715087) (lf 10805715087)) (node (lf 11879686313) (lf 1144009971320061998) (lf 11879686313) (lf 11879686313)) (node (lf 119311307415701) (lf 9372063005305799114848) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057660081) (lf 828750296393383968) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563942553) (lf 1135006071070359604) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 9371900851529957670964) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 50033349713947) (lf 1153002877862707212) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023655) (lf 891809487940714544) (lf 2023655) (lf 2023655))) (node (node (lf 1351717) (lf 1008923973335646294) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 116553870327884) (lf 14161584323) (lf 14161584323)) (node (lf 141302345474257) (lf 1153011674090078222) (lf 141302345474257) (lf 141302345474257)) (node (lf 9482770506747171700960) (lf 1153049061109858372) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 548883) (lf 3195157) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1117015861950873696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 1144031961552699468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906414757) (lf 7305793436785970806798) (lf 15906414757) (lf 15906414757))) (node (node (lf 1812062219) (lf 3227993) (lf 1812062219) (lf 1812062219)) (node (lf 792728653582860428) (lf 8486457131592242069548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901283135817486237712) (lf 9372026969911710318676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389533805) (lf 855766396733718550) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 1008900880973791237) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834773) (lf 9371909855430677545006) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 1130500274231050272) (lf 118211661586583) (lf 118211661586583)) (node (lf 679987) (lf 1153035864554209312) (lf 679987) (lf 679987))) (node (node (lf 14832279693) (lf 9060335692) (lf 14832279693) (lf 14832279693)) (node (lf 94905178115550791936065562) (lf 9372062981116543303732) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890978005) (lf 7231979437793722482700) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445854497302812229816) (lf 936849882932019256) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1144050653720461432) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 1144050653250650188) (lf 5973352521) (lf 5973352521)) (node (lf 1108016365787996358) (lf 6051252713483388846100) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 81000834017446539126980612) (lf 3260777) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 9298167914032467279916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916739) (lf 9298239994716249522262) (lf 14295916739) (lf 14295916739)) (node (lf 7584210991) (lf 1153011674895384602) (lf 7584210991) (lf 7584210991))) (node (node (lf 117110136316053) (lf 1008901983103090734) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098979476296319124) (lf 9298276001523035996206) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769417) (lf 140754334122032) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131061) (lf 936838887815741476) (lf 8121131061) (lf 8121131061))) (node (node (lf 516129) (lf 117656804573262) (lf 516129) (lf 516129)) (node (lf 1564859) (lf 1144016568389845050) (lf 1564859) (lf 1564859)) (node (lf 8523620431) (lf 7674512145478718750734) (lf 8523620431) (lf 8523620431)) (node (lf 14020088513050138345532) (lf 140750239547452) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1630343) (lf 3326265) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 7822230229749414133804) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 1080983764853276750) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803303) (lf 7010591491709087449108) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (node (lf 62125695688721) (lf 9371756733043346669614) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974726248130400632852) (lf 9372026973210245202010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 1153042461221421082) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 954862085975212084) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287270054) (lf 963869282075787316) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709622493337) (lf 936853182742134846) (lf 123709622493337) (lf 123709622493337)) (node (lf 8121147479) (lf 140748628918310) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319057) (lf 139647037456462) (lf 1319057) (lf 1319057)) (node (lf 17248493729) (lf 9371927876426256826426) (lf 17248493729) (lf 17248493729)) (node (lf 6510321697) (lf 8117261024846317568014) (lf 6510321697) (lf 6510321697)) (node (lf 141304358969585) (lf 7969930293024530235454) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1384583) (lf 3211591) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 9371783753541599313964) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 8043744303011894837332) (lf 44535523139655) (lf 44535523139655)) (node (lf 909387) (lf 7969687076654419230742) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (node (lf 16174686377) (lf 1008901980485697582) (lf 16174686377) (lf 16174686377)) (node (lf 134704470204565) (lf 9372063014101892137072) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419117745) (lf 855771894291857440) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6107389979) (lf 102263507501114) (lf 6107389979) (lf 6107389979)) (node (lf 1515689) (lf 9150548929844295155764) (lf 1515689) (lf 1515689)) (node (lf 1126020867820241098) (lf 8117288045344570212364) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 66527500640313) (lf 1044931877553012784) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10773096719422698307588) (lf 1144031962157006934) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 945866985711370435) (lf 131948912164940) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123709622460577) (lf 1153012773601722382) (lf 123709622460577) (lf 123709622460577)) (node (lf 3514795) (lf 1153042464174211142) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 1144037459715145824) (lf 15503532199) (lf 15503532199)) (node (lf 963880284776317062) (lf 1135026961187029068) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 129757942939812) (lf 1153030365788028942) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 11476770955) (lf 3359067) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 8043744281021662281772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131956429430984) (lf 8265123247394833252438) (lf 131956429430984) (lf 131956429430984)) (node (lf 8389500973) (lf 1153025968278323222) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 1135001673023848492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 9150566940944269787182) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270019068054) (lf 140754333990944) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2007251) (lf 1153049058693939232) (lf 2007251) (lf 2007251))) (node (node (lf 120957017735308) (lf 117653516156935) (lf 120957017735308) (lf 120957017735308)) (node (lf 1126004372998013082) (lf 981886979388571706) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103322218709) (lf 1153029266142167052) (lf 139103322218709) (lf 139103322218709)) (node (lf 1024123) (lf 1153025970560024632) (lf 1024123) (lf 1024123)))) (node (node (node (lf 565253) (lf 3457325) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 6641611587432091074604) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 1080980466318344270) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 7010483405318030360596) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 3391851) (lf 11610988683) (lf 11610988683)) (node (lf 97318524477583) (lf 9372026947921477763116) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 9372081014206750490710) (lf 14430134419) (lf 14430134419)) (node (lf 8523735119) (lf 8560081968405024210970) (lf 8523735119) (lf 8523735119))) (node (node (lf 10256777027746147745798) (lf 1080959577006932014) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416606359) (lf 7822257255745224917044) (lf 12416606359) (lf 12416606359)) (node (lf 103972048137830297449857048) (lf 140754334187576) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980582645) (lf 1153035864822644772) (lf 16980582645) (lf 16980582645))) (node (node (lf 4228079631) (lf 123154228576334) (lf 4228079631) (lf 4228079631)) (node (lf 2089151) (lf 9150539925943575281722) (lf 2089151) (lf 2089151)) (node (lf 8523571287) (lf 6493929531958414721038) (lf 8523571287) (lf 8523571287)) (node (lf 1153060609606975708) (lf 936857579513495612) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 139269) (lf 3473723) (lf 139269) (lf 139269)) (node (lf 3154468875) (lf 8486313016404165951532) (lf 3154468875) (lf 3154468875)) (node (lf 119860392116362) (lf 1035951066443415630) (lf 119860392116362) (lf 119860392116362)) (node (lf 16175145161) (lf 936830091722719252) (lf 16175145161) (lf 16175145161))) (node (node (lf 5435957263) (lf 3408249) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 8855274920576303972398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311307530437) (lf 8855473106447699329120) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577312604388730732592) (lf 1153012774809681952) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893333) (lf 1008905279020367877) (lf 10268893333) (lf 10268893333)) (node (lf 1107989973884518550) (lf 1116991671688085556) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8265118743802991411352) (lf 140754334384208) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 17114800375) (lf 1153035864956862502) (lf 17114800375) (lf 17114800375))) (node (node (lf 15100813457) (lf 1080980467727859796) (lf 15100813457) (lf 15100813457)) (node (lf 140750240546976) (lf 9298167921729048674362) (lf 140750240546976) (lf 140750240546976)) (node (lf 53332555800657) (lf 720654009731645454) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249067233) (lf 1153040264614051902) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1384581) (lf 3342663) (lf 1384581) (lf 1384581)) (node (lf 26941055082509) (lf 1080958476085723180) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181903) (lf 9371909876321398472788) (lf 5302181903) (lf 5302181903)) (node (lf 614443) (lf 720658407778156566) (lf 614443) (lf 614443))) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 1135002771931119662) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 76972458213388) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464107209818288) (lf 1044923081459990560) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14698111115) (lf 1080966174076698682) (lf 14698111115) (lf 14698111115)) (node (lf 12416622761) (lf 9150566944242804670516) (lf 12416622761) (lf 12416622761)) (node (lf 1126020317460381850) (lf 1153011673955860492) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 113643491687329514818043960) (lf 8560145030894435418160) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11342749859) (lf 1035947767908483077) (lf 11342749859) (lf 11342749859)) (node (lf 97926090784102505085681668) (lf 963886874261880908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214430691488) (lf 7674638246268285353998) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3227913) (lf 1153042464845299792) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 155655) (lf 155655)) (node (lf 11611218085) (lf 1144034160575987719) (lf 11611218085) (lf 11611218085)) (node (lf 954873085387358340) (lf 1135023662652096588) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 811075) (lf 936826793187835918) (lf 811075) (lf 811075))) (node (node (lf 1384601) (lf 3457359) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 1008900880974069804) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192783) (lf 9298140914424935563348) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941675) (lf 8560009908611962896406) (lf 1941675) (lf 1941675))) (node (node (lf 3422724115) (lf 783720902088310828) (lf 3422724115) (lf 3422724115)) (node (lf 12148170899) (lf 9150539919346505515054) (lf 12148170899) (lf 12148170899)) (node (lf 5973401623) (lf 140754333843470) (lf 5973401623) (lf 5973401623)) (node (lf 958547) (lf 8560145022098342395936) (lf 958547) (lf 958547))) (node (node (lf 14832378011) (lf 1135009369000722439) (lf 14832378011) (lf 14832378011)) (node (lf 1531963) (lf 9150593965840568942644) (lf 1531963) (lf 1531963)) (node (lf 51133398294605) (lf 7674638245168773726220) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905641238745) (lf 7969930285327948841008) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597575) (lf 3211553) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1135033558256893957) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1135030259721961548) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 1153040261392826382) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3539291) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994343) (lf 8855419034664868462636) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080987069898621072) (lf 8486511197877514797142) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2072813) (lf 1153035863883120662) (lf 2072813) (lf 2072813))) (node (node (lf 10182981044251920580612) (lf 95666437718062) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 9150593962542034059310) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 91266109374502) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 7674638258362913259556) (lf 2056403) (lf 2056403))) (node (node (lf 4228128795) (lf 136348368306252) (lf 4228128795) (lf 4228128795)) (node (lf 68723570860077) (lf 963872580610670650) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305367) (lf 1153040261258608652) (lf 6510305367) (lf 6510305367)) (node (lf 2089211) (lf 1153042463234687032) (lf 2089211) (lf 2089211)))) (node (node (node (lf 122887) (lf 3309873) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 8264925065921484406828) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1008923970718318670) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960348811304) (lf 1153011674492731412) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5301739535) (lf 3408241) (lf 5301739535) (lf 5301739535)) (node (lf 7010555477762724118670) (lf 810743595539005486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369429) (lf 9371954915616207143002) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194287) (lf 7969849208440028119066) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253401) (lf 1135002772535476270) (lf 1253401) (lf 1253401)) (node (lf 12819259543) (lf 9371783757939645825076) (lf 12819259543) (lf 12819259543)) (node (lf 123709622509769) (lf 118753900298300) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549845) (lf 792724797909237798) (lf 16980549845) (lf 16980549845))) (node (node (lf 516119) (lf 131950321729614) (lf 516119) (lf 516119)) (node (lf 12819308705) (lf 9150548933142830039098) (lf 12819308705) (lf 12819308705)) (node (lf 8523538511) (lf 7969669057857863204878) (lf 8523538511) (lf 8523538511)) (node (lf 141304358953151) (lf 140751447654460) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 598033) (lf 3178821) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 837764093925867564) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1135033558256894030) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 1153035863748902932) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 981880382318805038) (lf 11879702697) (lf 11879702697)) (node (lf 134705007239381) (lf 9298240000213807661152) (lf 134705007239381) (lf 134705007239381)) (node (lf 141303419347177) (lf 7969786161343779700768) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12416393365) (lf 1116991672560844852) (lf 12416393365) (lf 12416393365)) (node (lf 1405189058262892584) (lf 8855392017465150701620) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1794139) (lf 1152999579327774732) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 1153022671488221232) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476983971) (lf 981902375437156438) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 9298276008120105762874) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961617) (lf 8560009904213916385294) (lf 123709890961617) (lf 123709890961617)) (node (lf 17249018097) (lf 1153035866970128452) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 286731) (lf 3162383) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1080987064797626464) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 1080981565829988428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580613) (lf 7969849201842958352398) (lf 16443580613) (lf 16443580613))) (node (node (lf 1138699) (lf 3424597) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 1144008871808450604) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418129) (lf 9150593983432754987092) (lf 62127843418129) (lf 62127843418129)) (node (lf 1663147) (lf 7674638250666331865110) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 94566926106668) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 8265105211006091182126) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1130491477735243802) (lf 135804250415303) (lf 135804250415303)) (node (lf 974899) (lf 1153030366995988512) (lf 974899) (lf 974899))) (node (node (lf 10805747853) (lf 5235113989) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550665770) (lf 9371981916323250487348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057749) (lf 855760899175579660) (lf 68725987057749) (lf 68725987057749)) (node (lf 136904835801273) (lf 1153042462697816112) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335443) (lf 3260709) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 1144046255673950320) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 1135039055815114828) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 1153003977911222292) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42334217707533) (lf 3359079) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 8486511174787770613804) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586579) (lf 9371954913417183887446) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 7010483408616565243930) (lf 7584211047) (lf 7584211047))) (node (node (lf 14295408787) (lf 963865986695086126) (lf 14295408787) (lf 14295408787)) (node (lf 134702591025301) (lf 9371981913024715604014) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769429) (lf 936845486160740400) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007157) (lf 7674674287159932289060) (lf 2007157) (lf 2007157))) (node (node (lf 270359) (lf 116557158711374) (lf 270359) (lf 270359)) (node (lf 69823216705583) (lf 1080966172667134010) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510272591) (lf 5903624714399380570126) (lf 6510272591) (lf 6510272591)) (node (lf 14020088513050675347548) (lf 972881979022753852) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1171591) (lf 3227961) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 9371729710346070769708) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 1144031961552699470) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 7010555462912068419604) (lf 16712016103) (lf 16712016103))) (node (node (lf 79174434898054) (lf 3506545) (lf 79174434898054) (lf 79174434898054)) (node (lf 8781505959233624260750) (lf 8486313017503677579310) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 9371981937213971415130) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144046262788341934) (lf 8117504225823265783834) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5972893719) (lf 98964972601396) (lf 5972893719) (lf 5972893719)) (node (lf 16577454231) (lf 1008905279020564532) (lf 16577454231) (lf 16577454231)) (node (lf 136903762043033) (lf 138004279394364) (lf 136903762043033) (lf 136903762043033)) (node (lf 16443416757) (lf 8560118003799113007142) (lf 16443416757) (lf 16443416757))) (node (node (lf 1297089471455625232) (lf 138547391594574) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17248542881) (lf 8855419042361449857082) (lf 17248542881) (lf 17248542881)) (node (lf 1843297) (lf 5903651735997144842254) (lf 1843297) (lf 1843297)) (node (lf 1153061709118554302) (lf 140753058463804) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 79791760605869320014184452) (lf 3293509) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 8264979109117012951084) (lf 12550758563) (lf 12550758563)) (node (lf 100344827885064449117683724) (lf 1135043453861691470) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893003) (lf 6493947550754970746902) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 3441021) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833321) (lf 954858784151945262) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704738771093) (lf 9372081019704308629600) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419314385) (lf 7674674284960909033504) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14564139161) (lf 1135006070465789959) (lf 14564139161) (lf 14564139161)) (node (lf 1515701) (lf 8043744285419708792884) (lf 1515701) (lf 1515701)) (node (lf 104576584816600607743361050) (lf 7231799293808627335180) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2023639) (lf 936845484885508144) (lf 2023639) (lf 2023639))) (node (node (lf 29140078338083) (lf 1035945568885194757) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 117653516173388) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 7305658328797149446158) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162371) (lf 8117504250012521594950) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 1135030259721961477) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118210990497987) (lf 1008926169741606988) (lf 118210990497987) (lf 118210990497987)) (node (lf 16443285669) (lf 7674728318260832927758) (lf 16443285669) (lf 16443285669))) (node (node (lf 5033385995) (lf 3277145) (lf 5033385995) (lf 5033385995)) (node (lf 1062946280693907620) (lf 9150539918246993887276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298454544) (lf 9298276022413756923988) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194637) (lf 936831191234347030) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 1035922479140667397) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 8265123225404600696878) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 87967574491168) (lf 135804116066455) (lf 135804116066455)) (node (lf 111830139851395718072385586) (lf 8117540257918819696672) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87971266199692) (lf 116557158711372) (lf 87971266199692) (lf 87971266199692)) (node (lf 94905178124557991190806554) (lf 9372080995515052818484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305051) (lf 7674701295563557027852) (lf 15101305051) (lf 15101305051)) (node (lf 9187586568371679461560) (lf 972878680487854136) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 106501) (lf 3211559) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 1144050653250650119) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 1144052852273938508) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365787996326) (lf 6493974571253223391252) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9887797121270128132100) (lf 3309929) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318524510375) (lf 9371954890327439704108) (lf 97318524510375) (lf 97318524510375)) (node (lf 14295916691) (lf 9372026971011221946454) (lf 14295916691) (lf 14295916691)) (node (lf 8523735143) (lf 6789194537325686030362) (lf 8523735143) (lf 8523735143))) (node (node (lf 14295670933) (lf 1035923578652311557) (lf 14295670933) (lf 14295670933)) (node (lf 9002839869819446395028) (lf 9372062977818008420398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 101161714024504) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566549) (lf 140748494700580) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812127759) (lf 119855693643854) (lf 1812127759) (lf 1812127759)) (node (lf 12819325103) (lf 8043735281518988918842) (lf 12819325103) (lf 12819325103)) (node (lf 794703) (lf 1153002877996924942) (lf 794703) (lf 794703)) (node (lf 114852565098911132447113276) (lf 936856480001851452) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 204807) (lf 3359035) (lf 204807) (lf 204807)) (node (lf 3154485291) (lf 7896017206044386557996) (lf 3154485291) (lf 3154485291)) (node (lf 99739700883462732043010058) (lf 1117012562409111630) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404873) (lf 7674674278363839266836) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140973581) (lf 3506547) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672361) (lf 837765193437495342) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726246480931749908) (lf 9298276025712291807322) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488510992464) (lf 6789140497428692369440) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825475609) (lf 954862082686615559) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974287270038) (lf 981883680853704756) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136904298930377) (lf 972881979761164350) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800679) (lf 8117423167627042734118) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813457) (lf 981901276059746388) (lf 15100813457) (lf 15100813457)) (node (lf 17248428193) (lf 8486511182484352008250) (lf 17248428193) (lf 17248428193)) (node (lf 6510288977) (lf 1153006176531857422) (lf 6510288977) (lf 6510288977)) (node (lf 17249067257) (lf 8117504245614475083838) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1646727) (lf 3227975) (lf 1646727) (lf 1646727)) (node (lf 26941055131661) (lf 94563235102764) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 8265105231896812109908) (lf 5436465223) (lf 5436465223)) (node (lf 909355) (lf 1153006177068728342) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 3359103) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 1035923578652573742) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406084) (lf 9372081028500401651824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107210014928) (lf 936836688792485920) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550627475) (lf 102263641718842) (lf 12550627475) (lf 12550627475)) (node (lf 1515673) (lf 9371909858729212428340) (lf 1515673) (lf 1515673)) (node (lf 1126020867820241050) (lf 1153009474932572172) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 13872496543863466164312) (lf 140749300006960) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10773132748219717271556) (lf 1008926169741606917) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 136347495546956) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 6789194530728616263694) (lf 141302345441441) (lf 141302345441441)) (node (lf 3383707) (lf 1153049061244076102) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 1080990361923141637) (lf 11745419427) (lf 11745419427)) (node (lf 1035937878814244998) (lf 1144034160575987788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 134155989450916) (lf 7969930266636251168782) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693858444) (lf 8265105209906579554348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123159329702032) (lf 8855419057754612645974) (lf 123159329702032) (lf 123159329702032)) (node (lf 7315497005) (lf 8117459187627968741398) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 1144008871808172037) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 9298140893534214635566) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 792723701014855716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007219) (lf 1153012775078117412) (lf 2007219) (lf 2007219))) (node (node (lf 120956615032972) (lf 123151745384453) (lf 120956615032972) (lf 120956615032972)) (node (lf 1126002723126591642) (lf 1008908577555447866) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305045) (lf 7674737324360576057356) (lf 15101305045) (lf 15101305045)) (node (lf 1040507) (lf 7674728341350577111096) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1155205) (lf 3522861) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 6862972516317008347180) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 1117009263874179150) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 1153009475469443092) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11611021453) (lf 3457387) (lf 11611021453) (lf 11611021453)) (node (lf 131403519221927) (lf 9298276000423524368428) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569923) (lf 8486511200076538052698) (lf 14698569923) (lf 14698569923)) (node (lf 8523735087) (lf 1153018271965249562) (lf 8523735087) (lf 8523735087))) (node (node (lf 118207768879251) (lf 1080959577141149742) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819308711) (lf 7896044232040197341236) (lf 12819308711) (lf 12819308711)) (node (lf 123709622509781) (lf 104460248924220) (lf 123709622509781) (lf 123709622509781)) (node (lf 2040053) (lf 1153040262869221412) (lf 2040053) (lf 2040053))) (node (node (lf 221199) (lf 123154362794062) (lf 221199) (lf 221199)) (node (lf 17114325167) (lf 9371900854828492554298) (lf 17114325167) (lf 17114325167)) (node (lf 745559) (lf 6789077437138304417806) (lf 745559) (lf 745559)) (node (lf 1153060609606910172) (lf 140750776483900) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 204805) (lf 3506491) (lf 204805) (lf 204805)) (node (lf 3959775267) (lf 9150395803058917769260) (lf 3959775267) (lf 3959775267)) (node (lf 51132727140427) (lf 1080987063388209230) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175145129) (lf 140747420958740) (lf 16175145129) (lf 16175145129))) (node (node (lf 2214731789) (lf 3424633) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 9297996778346138517550) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311307530389) (lf 9150621011627589025888) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419363561) (lf 6789194540624220913696) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805780631) (lf 1008905281503756340) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 1135006070466002996) (lf 1515577) (lf 1515577)) (node (lf 9150593986187843240088) (lf 5903597691702104670220) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16712130791) (lf 1153049059096592422) (lf 16712130791) (lf 16712130791))) (node (node (lf 2617548835) (lf 1117009264746889300) (lf 2617548835) (lf 2617548835)) (node (lf 140750240481440) (lf 9371954898024021098554) (lf 140750240481440) (lf 140750240481440)) (node (lf 53332555800609) (lf 7010483402019495477262) (lf 53332555800609) (lf 53332555800609)) (node (lf 17249050873) (lf 1153042463637340222) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1646725) (lf 3342667) (lf 1646725) (lf 1646725)) (node (lf 33538393350157) (lf 1116987273641558060) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364581849158054887438) (lf 8265123246295321624660) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 109412288176133264657432618) (lf 7010483406417541988374) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7674638256168252850316) (lf 3473791) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959840787) (lf 1144009971320078382) (lf 3959840787) (lf 3959840787)) (node (lf 9003002017000365523092) (lf 1130511268005314572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464106941382832) (lf 140748226265120) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698373275) (lf 1080966174210916410) (lf 14698373275) (lf 14698373275)) (node (lf 12416622745) (lf 9298140896832749518900) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 7674593209172499939340) (lf 1810525) (lf 1810525)) (node (lf 141303956300009) (lf 1153025970023153712) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 99517413499043) (lf 1080983766262743130) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 981901273039798348) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1153045214430625952) (lf 8117360104038119899150) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3260681) (lf 1153049061915164752) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286727) (lf 3260685) (lf 286727) (lf 286727)) (node (lf 12148088997) (lf 1144034161180262490) (lf 12148088997) (lf 12148088997)) (node (lf 1630279) (lf 1144030862041055308) (lf 1630279) (lf 1630279)) (node (lf 811043) (lf 140747018305550) (lf 811043) (lf 811043))) (node (node (lf 1646745) (lf 3178833) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 1080958476085739564) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434513) (lf 9371927890719907987540) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056431) (lf 1153009475603660822) (lf 2056431) (lf 2056431))) (node (node (lf 1812127763) (lf 810742494416699397) (lf 1812127763) (lf 1812127763)) (node (lf 1532083) (lf 9298113871936450363438) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 81370504724500) (lf 48934106488855) (lf 48934106488855)) (node (lf 958515) (lf 1153025968949411872) (lf 958515) (lf 958515))) (node (node (lf 10403094669) (lf 1144016568389681157) (lf 10403094669) (lf 10403094669)) (node (lf 34638710399027) (lf 9298167918430513791028) (lf 34638710399027) (lf 34638710399027)) (node (lf 68725718605909) (lf 1153018271025725452) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905641238713) (lf 8117504237917893689392) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1204363) (lf 3244321) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 1135033558256893959) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1144037459110920268) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 1153042460416114702) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3318163) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 9150566939844758159404) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 1941677) (lf 1153040261929697302) (lf 1941677) (lf 1941677))) (node (node (lf 83418980840614172431630340) (lf 95666437734446) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 9298167915131978907694) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 936839988602601510) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056371) (lf 1153018272636338212) (lf 2056371) (lf 2056371))) (node (node (lf 270363) (lf 138547391594572) (lf 270363) (lf 270363)) (node (lf 68723570810925) (lf 981886979388588090) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510305359) (lf 1153042460281896972) (lf 6510305359) (lf 6510305359)) (node (lf 2056411) (lf 1153049060304551992) (lf 2056411) (lf 2056411)))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 8486285994806401679404) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 1080981565829988430) (lf 14564335817) (lf 14564335817)) (node (lf 13282196222757367775272) (lf 1153012774004375572) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5301985295) (lf 3441009) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959783715651750) (lf 810743595673223214) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076869) (lf 8855473103149164445786) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114718439) (lf 8117423161029972967450) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 1144009971319816197) (lf 1677910037) (lf 1677910037)) (node (lf 12013854871) (lf 98961281613876) (lf 12013854871) (lf 12013854871)) (node (lf 136904298930391) (lf 120952923586620) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549813) (lf 8117360117232259432486) (lf 16980549813) (lf 16980549813))) (node (node (lf 516111) (lf 131950455947342) (lf 516111) (lf 516111)) (node (lf 17248542905) (lf 9298122885732774887482) (lf 17248542905) (lf 17248542905)) (node (lf 712783) (lf 8117243010447808053262) (lf 712783) (lf 712783)) (node (lf 1153061709118619886) (lf 990910671452045372) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 335897) (lf 3195205) (lf 335897) (lf 335897)) (node (lf 11745452195) (lf 7822257251347178405932) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140365) (lf 1117024657037197390) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579047833768) (lf 1153042460818767892) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 1008901980485681198) (lf 11879702673) (lf 11879702673)) (node (lf 121510599237781) (lf 9372026976508780085344) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057856689) (lf 8560081971703559094304) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877013) (lf 1116991671687872519) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 9150539922645040398388) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6241869851) (lf 666609714691473420) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 855780690384879664) (lf 2089207) (lf 2089207))) (node (node (lf 12013854883) (lf 1008923970718318597) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 9372062984415078187066) (lf 13356277955) (lf 13356277955)) (node (lf 141302345474265) (lf 1153009475066789902) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249018081) (lf 1153040265016705092) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548875) (lf 3244303) (lf 548875) (lf 548875)) (node (lf 56628003282983) (lf 1080987064931844192) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217785703672605851654) (lf 1117010363385823308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580581) (lf 8117423154432903200782) (lf 16443580581) (lf 16443580581))) (node (node (lf 1006739467) (lf 3473749) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 8043735273822407524396) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 9298167936022699835476) (lf 62128917192777) (lf 62128917192777)) (node (lf 1126030764565676202) (lf 1153018271696814102) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 14161191059) (lf 954857687928700972) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 9150548926545760272430) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 84669039607834) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 7969930276531855818784) (lf 811091) (lf 811091))) (node (node (lf 14832378005) (lf 8926117964) (lf 14832378005) (lf 14832378005)) (node (lf 94905178124558541550665754) (lf 9372026952319524274228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057741) (lf 936825693676208140) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445854497302812360920) (lf 1153049059767681072) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 1144046255808168048) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1144046255204073548) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 6493947549655459119124) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887652990688889487364) (lf 3457383) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957880799342247591950) (lf 8855446056262632734764) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430150867) (lf 9150621006130030886998) (lf 14430150867) (lf 14430150867)) (node (lf 8523751535) (lf 7969714100451206758426) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 981880385204600878) (lf 12147957909) (lf 12147957909)) (node (lf 828761849185206420) (lf 9298239972726016966702) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426865737) (lf 936845487771353136) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389599349) (lf 1153022670682914852) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228128783) (lf 116557292929102) (lf 4228128783) (lf 4228128783)) (node (lf 8523341883) (lf 1116994970222968890) (lf 8523341883) (lf 8523341883)) (node (lf 8523620439) (lf 6493920524759159963662) (lf 8523620439) (lf 8523620439)) (node (lf 14020088513050675347516) (lf 990896377800671292) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1237127) (lf 3277113) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 810742496027377708) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 1008926169741606990) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 7674638249566820237332) (lf 15638257865) (lf 15638257865))) (node (node (lf 95667176464518) (lf 3359091) (lf 95667176464518) (lf 95667176464518)) (node (lf 1450033) (lf 9150395804158429397038) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 9150666044325327929434) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 1153035864151556122) (lf 1974385) (lf 1974385))) (node (node (lf 2214797333) (lf 98964972617780) (lf 2214797333) (lf 2214797333)) (node (lf 16577257623) (lf 1135006070465986612) (lf 16577257623) (lf 16577257623)) (node (lf 123709622493385) (lf 17180680252) (lf 123709622493385) (lf 123709622493385)) (node (lf 8523817079) (lf 1153022670817132582) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319065) (lf 138547525812302) (lf 1319065) (lf 1319065)) (node (lf 12416589985) (lf 9150566947541339553850) (lf 12416589985) (lf 12416589985)) (node (lf 6510321753) (lf 693632411967373326) (lf 6510321753) (lf 6510321753)) (node (lf 1148555360443678910) (lf 8117459209618201296958) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1187975) (lf 3342661) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 9150422824656682041388) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 1144050653250650190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892971) (lf 693636810013884438) (lf 892971) (lf 892971))) (node (node (lf 14026940559) (lf 3473789) (lf 14026940559) (lf 14026940559)) (node (lf 11879686289) (lf 963865983540903982) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 9298276032309361573990) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419314353) (lf 8560118000500578123808) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7969822190145161576596) (lf 1144013270325116980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 8265105214304626065460) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439131) (lf 1153003977374351372) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 972874282441343024) (lf 2039929) (lf 2039929))) (node (node (lf 29140078370853) (lf 1080981567239487574) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161600707) (lf 123151745400908) (lf 14161600707) (lf 14161600707)) (node (lf 141302345474209) (lf 7674593210272011567118) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195139) (lf 1153035867104346182) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1135030260326170720) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 1080983764853276748) (lf 127008023060679) (lf 127008023060679)) (node (lf 134156258181316) (lf 1153029266276384782) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 9597722763) (lf 3293529) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 9298113870836938735660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 9372062998708729348180) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194605) (lf 140747555176470) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013756563) (lf 1080958477495304236) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 8486484154289517969454) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270019068102) (lf 855771896774901792) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023669) (lf 1153040262600785952) (lf 2023669) (lf 2023669))) (node (node (lf 990879889287708812) (lf 117653516156933) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1126004372998078634) (lf 102259816497210) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853205) (lf 8117423153333391573004) (lf 14832853205) (lf 14832853205)) (node (lf 9445854497302006923448) (lf 990893079265771576) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 172037) (lf 3309863) (lf 172037) (lf 172037)) (node (lf 3825606697) (lf 1144052852743716988) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 981901273039798350) (lf 7047159881) (lf 7047159881)) (node (lf 1108013067185733798) (lf 6789122476433113088020) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 9887797121270329483268) (lf 3342697) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155307) (lf 9298194935630231552044) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698602707) (lf 9298276023513268551766) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 792718200839471130) (lf 7449927759) (lf 7449927759))) (node (node (lf 7822230218758660702340) (lf 1035923580733145134) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 9372080992216517935150) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103972048106303450790821912) (lf 138001057808440) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389566517) (lf 1153025969217847332) (lf 8389566517) (lf 8389566517))) (node (node (lf 4228079639) (lf 119855827861582) (lf 4228079639) (lf 4228079639)) (node (lf 17114325179) (lf 8265096210403906191418) (lf 17114325179) (lf 17114325179)) (node (lf 1040481) (lf 5682272792713718054926) (lf 1040481) (lf 1040481)) (node (lf 14020088509751603462204) (lf 990899676335603772) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 335879) (lf 3391803) (lf 335879) (lf 335879)) (node (lf 3959791659) (lf 8043591158634331406380) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 1135026961187029070) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404841) (lf 8560117993903508357140) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731791) (lf 3252619) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672337) (lf 7896044228741662457902) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400518164) (lf 9372063002007264231514) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510992432) (lf 738678303845810208) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972959257) (lf 963869285229969460) (lf 5972959257) (lf 5972959257)) (node (lf 1107986675349635222) (lf 1008905279020580916) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136904298930329) (lf 140754334236734) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800663) (lf 1153025969352065062) (lf 8523800663) (lf 8523800663))) (node (node (lf 1843361) (lf 1035944469373550597) (lf 1843361) (lf 1843361)) (node (lf 104465954111648) (lf 8855446063959214129210) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510288929) (lf 6493974567954688507918) (lf 6510288929) (lf 6510288929)) (node (lf 141304358904033) (lf 1153035866567475262) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1187973) (lf 3260743) (lf 1187973) (lf 1187973)) (node (lf 33538124898341) (lf 981879282807177260) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523106831) (lf 9150548947436481200212) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 6493974572352735019030) (lf 811083) (lf 811083))) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 8855234388183685070992) (lf 1080959575597367342) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8117540287063797563540) (lf 9372081032898448162936) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818464107210014896) (lf 972865486348320800) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14698111123) (lf 963872583764852794) (lf 14698111123) (lf 14698111123)) (node (lf 2039993) (lf 8265123228703135580212) (lf 2039993) (lf 2039993)) (node (lf 1126020867820175514) (lf 7010501415318493364236) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 13872496543863466164280) (lf 7969849220534656024624) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10773132750418740527108) (lf 1008926172224684122) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412128323) (lf 138546787237964) (lf 46734412128323) (lf 46734412128323)) (node (lf 1153045214430691536) (lf 792711603769704462) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3178761) (lf 8117540284307098763344) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3211543) (lf 1138823) (lf 1138823)) (node (lf 127005338427555) (lf 1080990363332509798) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 1035951066443415628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134156257886372) (lf 8117504219226196017166) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 10403045515) (lf 3440987) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 9150548925446248644652) (lf 1433647) (lf 1433647)) (node (lf 131955422724240) (lf 9150566962934502342742) (lf 131955422724240) (lf 131955422724240)) (node (lf 1974509) (lf 1153030366324899862) (lf 1974509) (lf 1974509))) (node (node (lf 46732801122323) (lf 1144008872278605868) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593337380) (lf 9371927869829187059758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108004270018969750) (lf 90166597746724) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056439) (lf 6789194542823244169252) (lf 2056439) (lf 2056439))) (node (node (lf 120957017686156) (lf 123154228576332) (lf 120957017686156) (lf 120957017686156)) (node (lf 9224227823600260169882) (lf 1080966172667117626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 1153030365653811212) (lf 16980386013) (lf 16980386013)) (node (lf 1007707) (lf 1153029269094957112) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1220741) (lf 3457327) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 783720898263105580) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 1135023662652096590) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 6493992585651732906004) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 774698310208405636) (lf 3506539) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155279) (lf 9372062976718496792620) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 8855446081551400173658) (lf 14698569875) (lf 14698569875)) (node (lf 7449731119) (lf 1153022670011826202) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429659287) (lf 1116988374025961518) (lf 14429659287) (lf 14429659287)) (node (lf 12819308695) (lf 8043618184630142189620) (lf 12819308695) (lf 12819308695)) (node (lf 119311441764553) (lf 107758783856700) (lf 119311441764553) (lf 119311441764553)) (node (lf 16712114389) (lf 1153042461892509732) (lf 16712114389) (lf 16712114389))) (node (node (lf 516123) (lf 126450682937349) (lf 516123) (lf 516123)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 8523571279) (lf 675618013457858574) (lf 8523571279) (lf 8523571279)) (node (lf 1139548161054703836) (lf 972891874627551292) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 335877) (lf 3522875) (lf 335877) (lf 335877)) (node (lf 11745468587) (lf 9297969755648862617644) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 1117015860944044110) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016073) (lf 1153025968144105492) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 9371783754641110941742) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785989) (lf 9298194964217533874272) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192074417) (lf 792721499374354464) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416393367) (lf 1008905279020367879) (lf 12416393367) (lf 12416393367)) (node (lf 66524279119913) (lf 1144013269854961716) (lf 66524279119913) (lf 66524279119913)) (node (lf 9150562459341049888920) (lf 7010402336126691033100) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16712130775) (lf 828759092486406192) (lf 16712130775) (lf 16712130775))) (node (node (lf 11208532131) (lf 1117009263874179079) (lf 11208532131) (lf 11208532131)) (node (lf 1153025970560958624) (lf 9371981919621785370682) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 53332555735073) (lf 7674566188674247294990) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249050865) (lf 1153049060707205182) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1253521) (lf 3391821) (lf 1253521) (lf 1253521)) (node (lf 33538124849165) (lf 1135001672419475500) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 8486484175180238897236) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 7674566193072293806102) (lf 1958125) (lf 1958125))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 8043735274921919152174) (lf 1482931) (lf 1482931)) (node (lf 9003002018649834291348) (lf 140754333827084) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445818463007429755056) (lf 7674701306558673305632) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 981886983751221386) (lf 1116994971229945914) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622837) (lf 9371927873127721943092) (lf 16711622837) (lf 16711622837)) (node (lf 53332555817045) (lf 1153012773467504652) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775456473) (lf 7674728336952530599984) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11611185315) (lf 1135026961791287386) (lf 11611185315) (lf 11611185315)) (node (lf 11953868501719538221060) (lf 1008922871206674508) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1153045214162190496) (lf 1153018271159943182) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293449) (lf 1153042465382170712) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p30344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x528a0c41f07de1caa89fc26f04da1cac89ec4b9097600ca89dcefd1f8a17847e4445b87e2116c01384c0a273067c0cc8099017d44de35a8626a26b03bc05143ed87da1072051c0a301990ade15b82b506a544ce3cf87a117a144c62e585c9189544be0298518a25b38441538f5686f30de409f8356a0471cf48118616a24f04fc893512b8ebe1cfc2a087928f3312bc27d47978f2e1c5c3cc5129887a110c1f950fd8aaa43f2893c54d0a31449639f84b10e55448e86a802d022208941ad47f58f361fd2890c259075a1af4442c79b1109447e0a89064a03700fc021901a8f5f1e6c3d7511d8eb6443a41dc8cb107541b679a8e5d06323e6280dc55109ed1ec63cd87b091eb096480d48858f5e41b447a4855919622123fac7f510a9446e178829ca23300fc020837f065d445e34586faa22b10cc87ad0f500d9444e03690f5016d44461bb83b306a5443e36187c8a21b1b0431a510b8962165c27e51098ebe151c3c7510786ee1d843c85105860e0d4a881c73d0cb2185a880c5410a2d1fee46b87fb00d9436603690d903e143fe0af808a903b238c40e50fd8aae022a468c8eb11a21c523fec7fd00d9410e448881391ca204a401c589184d0b76401904305b943ee1d18a6ca1f329841d18a72a1ef01b405790f5a1be1fe2449c89311ae43ce41381cca1df160c87750f198fa164460a50ef8b12161c5ff50eda1da16942d385a9189943b68768c630b7232b2876c5bb0b7e311264dcc4f0b8a326a875cca30b5a3162874c5af0b66310a602d0e9180a30942c28c8e980b15fc2c08c04a1d3330c60d858b1909439e2ab90e58932022a86ac04f00a20d6a469c8df11a61c52406c8e3101932ee86a8cbb19b1438e1bb8792997732ec2dc8c70a1c3161461a48899112437e4728802a1ab437c2dd90d4a1bf32842e28c56a1b705ac07b808a8d0f437c38f86870e32436c32c86f70dea185c3c88619049603ec021808b0046092c1bf82f10415437e38f86870e32198c37a84470f1d437607c808aa1b7196438f87190f1e05b43c850d990561fe23fec7fd024a230440b506380da418c44a50d782da022a86ac5bf1895434e17a82f30115434612b83a50721433e17190cd8d8a0b22865c7a30b42403227fc35b06a604440af814289ef13dc38d84fea1771e9c2bb85750d1242ea42fc85f10c62292864c7a50ec61b1c3e44397872e1f22863c0fb01154316431885ea1870b7c16350c185be0b22457c8cb115d2e4e8388b9291eb23d442a87c38f3a1f0c386838ca17f128447350bd8dae0b3c16350bb8e421f3a85cc40b0c49407e3d48269203d42de07680cca0171a843ef87b8a0131114045439d8f5240241ce900b061a0c3c84750298f521eec3de871d205142d6831806ca0131ea4346826d04de4022859c827109b235c42650b18492199a44bc89710a3229c42843978e460e5a857c6c50df522f645e867ca15b1b0c3e350ab8d8a0b1a854c7650f8d42363d48729061a0c3c846857a96cf1ea42ca817d0aee15d43468729073d23a639a8b668fe31fc447450a789061b623fac7f511ce1eba1cdc7a904d20ed41cd50a58fb62e4a44dc8f71135428e3a285a10f7542861d988a98f520c1c1cc47f38fe622a22aec7a9073515661ae82cf07ad147e2ac80870ab912ce25984b50065146628f87210a31427e3ce87ad20f642763ce87550d6a1f0a84dc53d0bf11ede34c87350f6d4266121823d0c3107660ec837507b522e63fa88b90cf9425e3da90958cfa239c47b88b891471fcc45150938aa6022a848c7a907392276475889ca11f1164846c4570065422e241846ea113029c1f881190065421e47788819196220280fc3b5203d421636b908391d223ac4625081a01e230a83fc6af20fb1e743e1507ba0da23d2839c30720e50ab612a82d1055941e6345867f052941de3458687072d22ee45d867ca0eb11fc36c48a18cfa228446588bca0e71a2c34383b3072d41c62e58b5aa0df226c836c8f711cd20fe465883ea0d720fc46588fca0d30344067802700fe050a833c109026d41961b4806d109e418e46087fca0c30c2c395811506a90ce61f3841c857b014431482bd04490cbe197871d0671417e25b8574821b043c086872aa0bb018c02f8091015d416e1808396a0b31db40a1505785fe0d52802c76b2009415621d849ea0a700fc0b2808aa0a3077c105904f8e960cca824c05320914136028825f04c20892825c23f047a0a52824c3ed0835411e02882410115411611b836280030034000823303e1410e4728840a08310ec251503f80a610fc045503d878e0f0c774503b8f4a1d8c395482b91ca20aa81cc3c5079e3d9a438c8e310e140de3d2875b206b1b2c1de87c8a0671e8c35287430f710e061c08383011540c61bb83b907b540be224808a90b321643da88e70fea2154467838d0cf21c5242cc66b0cde1c541c688d311be2162816c07f0ab5128647b88548937126c04184a0a0571204227846ea00f401c2bd50298d0a0e5a813c76d0e5540961bf8332a047110c3c750218e6e1a6c1d387aea03f0c1c1cb501d91f2215e4758856a0370bec1c65019860e405e3d48396a02b111433348bb91d622ea809c72f0d321eba808c79f02e60e42807c8f711e940363a287bea01715e4394839ca01315e4803c4bd097e00ca802c6c9044618e2801c7670f9d) (ReplayFast.packedGroup 6 0x48c604780c8a45f025c07480cc8f87403c25087c2a45b1e8491688b510b623f43e1522d8e121c44915d07d203b40741c65085a10a1eb2804c043201148a604b80bea44f12dc28d5225911a1dda911cfbf0bb23bda910c66920f93b8e06c80d71dc5487e07280db1bad36c601b803b1b6148762648124a4371a6c39a87ae91d710e44755219911a23ea90bc1dd03e148563d48307204d484e25484d2a42303ac067520f8246204c40f520d836a3772905c4811819482639787b0a2a71cd48a95207900e205a238c45108e148163b091c8a407088c1ad5201911202ca8ffc111028546e612a91b8a29b0dc48a64b9f975a12045cf51fd8ece0efc3e4501184b240428fdc3070e5547e63a6872aa3ef0c1c1d99016a3eb0ecc3dc51f386da47c617f904ea3df0e8c460514d85fe45328f6c7830c6546a61b683da8f730ddc1ed43978fa20edc8d483970f7147ae3a888d2a3d31d1c3dc51e7861208928f2c36d05fe475a8f1c25f0531478612f82c8a3bf1d2c39551dd82e60e4a8edc1fd044941de1df83070ece41da8e1c6992385438e39f90e2a3b3082419b51d7826a468a8abc74b22ad47563a58616a3831cdc34d91c0a3a71a6461051d18faa1d6c3e5519b8d96466a8e7c69b0f592cae35e8b2aa37b0ed48de51cd85be0f728e5c75b23931d041bf8792a38f0c0484851c5841218628e1c69b14f547061d387b4a37f09bc2ae51bd84d2416a8ddc7370f6146e606386bf05613a660d081a51d3146de3ff88e6a36b1c3c45a51b3811202142b151b187ce13ea8d7c1d3011546b6397911aa04b1d0481251ab8d1a0a621cbc67f0d0a0e5a8d4c7170e3a41de83b87c8a34f1d3409a84f8a34b1d2427c51a38e9a0cca8d0c26d202d467e1808332a33b1d943e7519b877a1f3a8ccc209232f1a9c30f519580fe158a8c9c25705f60e4a8c8c6a90f7d463e1319016a31b0284068518b84da09bc25951898e56461e1f58404a30b1d8c36387c6a2a30ed48a85183896213d283dd07b0f5d46060f1820aa2ff05f41ce517d85f60e8c8bc517b87ce106a8bcc7af217e0e3a8bbc6c70ec610f42258632a2eb07543005173895e13d28b8c11120b145be0eb85fea2bb1d248ae516d87f621bc036516b8d4a1ef28b4c8cf0eea459e45588d8a047197c8115165813e032a8b1c7f111b545861319090908b21143fc515f813e03428aec67f0c2d456e78d8f170ee63bc28acc7f9108a0b6a8abc2090661455683787b4a2a71a6c3da515184d2405a8a7c4b10b2e15ca8a6c7410665452e09d881d0fdd45263a48616a28f027c06651458eb61f1a89bc2e705ca022a892c4b10ae51f361de86cb0f99448e17d8394a237163c889c6990f5944463b29034a1cf03bc06750d19bce06ac6e550b9846e4192834c2ef05d6022a828c7310a5a1dd281ec4b70ae5401e12c839491ef093433348f581da033a475c3e7083d2396293877491c700d488948598f36216246fc30b2245237624b90e689ff435427f48d78f4e401a46ac04120a1233e3ac90b8872f1e941cb48cb8c0644da1bcc75f06f123263d3912491831e8447a48bf8d46446a45ec307222122de3d090d0855b1acc15648b3809e41a2456c3c520790e463d08390824700dc09146258c0618920fbc03903ed07ce01c81f283eb00e40fa41f1807207c21fec03b07f90fee01d83fa87ff00ec1ff40b3806a02ca05ac035016902be01a80ae816300d405840b7806a02da09dc0470275049e01b81268193011406442138092084a10ac049042908460248210842f012410b4129806e04a20fcc03903f1049601b8124881f012c207441180961042206c04b0819104e02584128c4f180c313487f91d621fa3ffc8f70ffd22ae47b88ac90d72304435482d918220b2403c8c1100d21de46088b2908723044214875918221da434c8d710d1205646b881490c7235c43a483d90c620f2441c8ab110522d646588bc914f232c464488d91be2372423c8df108d218646f888c88ab218422a486f90c221ba44cc861116d21f6430889890f7218443d4867914e22d2422c8a7108920de4538836905f229c417401591ca0052419c8e510cd1fb647187ec9003238c419471591aa1c523ffc8cf0e2919f645f867c88ab21f422a406d900201b23fcc7ff00d91fde3fc806c8fdf1fdc03640158fde00521c6c7a107190e563d08394871f1e841c743938f420e4a3d6c79b0f591ed63cd87b48f671e6c3d950138f36404a2b6c79f0ad90fb602983ec81470134051511d8f4a4472887c7a5221d42de02690b6a19f097c867500b8f46402a856c7a5215942a63d290a8a0b3013c82c42bd847e0af2806c7a32019428e3d190a2a0cf00fc833433980a60ce282fc7a720bd416e3d4905aa06b1e9481a422580a2089220fc053083d10860298420883b014c20e441b80a6106a3e5c7a50f951f263d287c88f9b1e943e647c78f4a1f1a3e7c7a50f9d400e3d290028aef1e9c2bb45758f4e15d21cfc7a9073d15ee3d3857a8ae71e9c2b945798f4e15e23ddc7a30f75034602680d08287013c0a140cf809a033a065c04d0195033602680cc817f00f405f4137807e04da105c04104151016021840487331ea41cc50218f3640823dfc7a30f7d1ef63d187bc8f731e8c3dc5135809a44d2899c79b2265440e34f9102a06f1f5481b514384fa09e46bd47ed8fda)) (q (ReplayFast.packedGroup 6 0x437c922400b862e0da4942884b00164b92993c151062e4114940d2810251004e009800b08d249ac058532588d202c291fc447247d0cb62718404864f04dc193832d0e5502760a7923a8137026c04e868ea5b708f496d5323810a02240a185610ec24a323fec0370ff94c8601b815308661ff298fc3e30c46103a059c08f08ca02ca2cdc59b263b1d143dd531b82c247fa98cc4af0a41480601e80f10115124e21680db08ca023c9008492a1e320cc43950ef8e5e1eba602d0ef180943868708cd8980b3014878858d0b1e2ff2877d0ef18094c5e08184cd24fd202605a8809242d4c5604280870c5e199a989c7f910a20d8a988c0490856188c3fc88370429410e09290430a694c3e1198362a05b020c816530d845207740fa530b849e091c30c5309895e150439f84faa2f710e48bd502f81f640ba983c2bb044a00a406553058892127a981c03b085e42d2980c46501c202da97fc31702a2048a97ec84b06c54bee18d9216a5df03a497752f9808200f414d52f7a16a1dcc427836aa5eb0374979c091015d43660ee90d8a5e31fec3fb8805248b204c92252ef812e032a976c16d087a158a975c8b510b60e4a974c86b10414b9e43387f8a5cb437c05742ed85da093c37b52638882498a422c84505b14b8e2e58c4499371f048768c9aa38b08fc112506388921bc493349558e861efa4a0c17b02ee00ca475c6af0e9e41f244bc74b2389015e02380571b9521d683185348c630da444b853687df1fe44289044826710a41f184cb082214dc02cc8751129015e68280491be6012c70d88eb0c622554317813307de015c7128347043649444a04057809237cc1a08e010096386c475862f1c52188402a805900ae1dcc96fc6471132214c1b449df862a381a4aac74907dd23ae09983ef009237cc0258e1b009e34141a7834711d61d2428a48eb8e92012c70d88eb009237cc6829141011210fc4a0c61d25b61d363538616826701246f98d050096386c1f7874d12820fbc3a680491be6012c70d8d050266277c0af816125c63804712862f0ee638a2099c3ef0622130c002805513be04cc4aa8db51122204c09349df87de1d340248df31a0a0d241a7834120c2050a4aac3ef0986015402c815d02c2379c71285d70a750fbe1f7874b12a9259e0b0850f087a157a4aac3ef0096386c4aa8e2502c2143c21e873d0abd25568338db5009237cc1a08e0107de255426589671c2d25564aa83191bd6183c39e8e290ee6277a4b3d0671b6a0fbc39e860d12ce38a291fc0f9093928d6435889492cf0fbc0248df3068238043b989df12ce132c18c8e170c2a37aa1f7c0491be6012c70d8d0507de0584287843d0abe013c1a7834706821e4431791408a2b144c28a872a87df01246f9804b1c3634141f789418a26145491f43ef9c4a01246f9804b1c360fbc31792df1c520d241a082231c224324700877312820ec451a43ef809237cc0258e1b1a0a0d3c1a3872b07de1082971c087083e0fbc970c34f247d4b7e31786310f1d4b7682c923ea0cf056c83352db83be082a8d0c3070ed60d52186c30d23414b6630f82490c2d4b5e245848515c14b263ad92c8a3db1d748f6872aa5ab0f6c37983d6a5a703ac8b252d18b9616dc579508d8e52423246bc68d04da09bc46b51f9895e47e237fd0d30dfb1bfc33f86fc919f180c46752cf8382376a966c15d02854b2e837856ca5930edc963c7d50f914b163d692c3a2c61dd2960c6250eea101c2918516a5634ac436a51698d62180c31e9168a57f22ac47352bd91de229c36a508d8af6116484652bb896e145a95cc22106ad43ce3fd90f2a56f1d848fdc7a923f54ad647d888d0ee948ce130826524654ace1128352a05715f4815484181be0b6405790df1081131683e867507190c86423888d11a60c842628778a563223446352af8d8642a290cd21920f94ab68c3840507ce145a955c64d0f294aa63d2876705fe1caa953c25707194a9631d82cf0dad4a8e3b5872aa5431c8c198529f84121a9c14a5225a44a23ea94ec4af0ac14a6e807907ca5330c140958332a52f1d841b89056a52b1cdc1d187aea38b1a9c8e252938b1a1cd43d65291a5224a4c5478583152d4a4e2bf858d15514a465488aa30b0e2aca947c113022a1dfe3c2877f0e554a3608a81130e55218e06d80b1100a218c23b840ca5171b24163524382c2490a944c4cb0202049a943c30d04da4242942c12325070d8c940c851103149fe21283e3024a497c1fd42138c46084a93ec1ff24f71a9c30c5279800602c293bc03501c21fba286c62b0a1a107a93ac0dd006a011c08087fc912701ac0338063112614d2939c32b026d49c634f925aa4df1d2c30f526d8d8e1f3a935c3fb10de202a934c667010a1582930c5b524c1499e07d84a4a4cb01fc2b0526381ea128a930c5b115dd497e437881aa4bb05ac2b0525b8f1a199a842c6932109496621587faa4af1dac36482230c690d66341868d05290d461ac872306a149560a981010a0e04ea929c5610ab61cfc3ae872aa4a3136c274872aa45303a4914524f84e6082a926c1170e55492e0808124a49317942ad52478c1e0432922c123001602ba921c50f028549061a1833b0e5548fe1a3872a901320bc404523da40e049291dc103024948e64098124a46f1074325849ea46b07d4414c215100220a2919c3050065) (ReplayFast.packedGroup 6 0x3140a3815302a23a2c7b78f5f251e4dcc94640c59b020314069862b81aa37dc286c0270199031691b80ff1c964d1c099802700420064016802f1a561ff421180c5085e10a47b48f6b080a12cc315938c818b392c6c09237018a4d1c07f81330ffa108c0178f6f0a1a3da4202934b09c63db409c819e8a1b108c0178d2b084a10b47b58f6d0a1a04e49468edf272f06b474540c5a68e03fc09987fd0846049440b8807004e00bc69580b1001e02440478eb71bee044408c81171d161cac0628f6f0a1a3dac2138f6d272b03bc06640c581fe04cc3fe8423024a00dc01780c51ed618ae315841ca46f392c01784c3246e3dbc9c5c4cb1ed24d7e2228404a68f011c9a38e8aa46f130c0598f211c9600bc22592371ee213349af5237889634ac91b8e8b02224a3c75b834b034e3b7a91bc13301fe051c91b876f0f1a3d7c18c812326cf2064428836aa46f112c9c5834b8bd205ac2b1429d88964e62062c42901890a4e1498685053902ce72580b31d1648dc76f834b02ba34ac26186111ed2132c2668f6f1ee24a3c22585e90ac50d2e72580b31d164d9c9a392371dbe05741a5813301fe008400c86110ffa3da4069808b207e11247b58f6d24fe03849c9c4631b024e260c88f70a6cf34ac0a981511ede3d7c947936726e714449be5347805e012c0248f6b1e8a050421f862f083d4ba602587fca48f03940a7813301fe009c26587fd008a4da291bc0b31d1618b608881a71d6d0d2e0598e8b005e108c1a58f6b0c223da42178f6f0a1e106a059c62d1ed610fc3088f69016610bc2168f6f23473db49c5813982d603e499440b38c5a3dac3088f69087e392c0a38047006e04cc010802d027248dc03f80d30ff620148d181ad1dbe480407c80eb1b023db46fb80b304e64e54105523780324e4481f41398c5a3dac3088f691c96051c0238139026603fc0138019005a3dbc265860b248e082c91b92e9207e05bc0e887fd268e060c0c88f7109ee255460284bf0ae94d1e6c0829901aa097c982c0cb1bed4ba62658147008e04cc07f80d30ff948de0a38047026603fc91b87fca51301fc90080f91b0211947b65237887e006401780d3207e05a476f80e5246e3db2923c60f1c9618b47b586111ed2051c02380370266009c00c8311060a08249448333102e42d4069903f017e05a46c080dd1dbd20860708f6c818b141c0238133004e204440b8871216a103406980c526d118b6316834b884a0d2a316ce4b028e00dc3168f6f0a12112c023813301fe008400c813b104242d4069808b02d63b7c0728f6d260a1bb47ba51a38896011c09980ff02da1e34994937d01a614048a5462d8c5a0d2e3088f68826701ac9b98e8b268e3d7c11d8f73026610fc22584451ed63dbc7b4834b0c5a392a1a5d3731d164d1c7af823b1ee608cc790822d1e8a34ac1a54133a68e3d7c11d8f7304663c841168f4526e63a2c69581330697042c9238eb7069606dc7b34133a68e3d7c11d8f7304663c841168f4526e63a2c113802d1a56392c8d186111ed2183c099822506164ba49c4877f0e561db49c95389a68e3d7c1168f4526e63a2c69587210232418475b82c326ff06d46fb52e9a68e3d7c016823b1ee64dcc745806b004e008400c802f1ede18b47b5937f227a1db428d462d89960f8c92a92e907fd04ce9a38f5f04663c8411d8f730c223da4725822d1e8a4dcc74580670c4218bc7b5862d1ede4e24283835f026518b69a38f5f04663c8411d8f73234608b47a293970c9a18b430793731d1634ac9cd855f02d63b7c9cf872b02324e729cfd3731d16045c9cec1a11d6d4e6e9a38f5f04763dcc1198f21005a089c305860f041608b47a293731d16009c01080191a5644f4826872b0532045c75b81a11dbe4e660b59200a72f4d1c9cac305209d4e4e2af939182d64e2a8d1d34727220c148d1539180420064016802709664d1c7af823b1ee608cc790822d1e8a4dcc1138d2b0416183c305861109fa413414c830b0316046a9c7c02d044a4a8e18592a2a09b4134316938d86161caa314c629044a1b1433352398a6e48e4448538b835a3b7a9c4c3e300d6019c94484cb270b205c43583fea68f4dcc7459347270a3b7a9c3ca350a694e160d58f75078e3d9a9c1c5e126f54dae013936aa70318bc21f841ca6ff10fc20f537d82da112c9bb932ba65615829a1c027035607049a18edea6f73db421d841aa6f31d34105537782da1e34225855ea6eb10fc20d53739a564dcc7af834106863d1411782291ee64d9c79053739a5608b4119823b1e8a3c847b9834f26cd4dc60108019088243729b7c78925194db69a38edea6d74d8c9b4c0cd1bed4d9e307928ca6cb37dc9b1c1a903463a2c0888eb6a6c3130c265935f880a3da28efc2ff23bd4d761f3843908094d6e221855aa6b3038423280b0a6ab1dcc9aa5357812202c29aad3471ebd4d4e213840ca6a3093c045534f8b2e4d362588578a697119c2328f7109c63da29a4cf67079a3dd29a3c3d31ee94d16231927ea68737dc9a0c0eb01994cfe9178df6a67b4a340a1533b868a0d34395511d8fa6447299cc43d08354cde41281cca66304240a1532b8a7a4cac9988edea66b092481f533388363daa998c1a7035a3a2c98d8eb6a65f1d9c3e5532d896215d2995c5f51ee949660259258a6530064010808aa5cb005c00f808aa48b))) (q (q (ReplayFast.packedGroup 6 0x4d220f6c0d50161072e23a9352827b0064040936a8273077410840b3807610b485a40198032042c0848eb71d1602cc0d08ede826710f404540b38032058c059932902163adc0848e8b01d64dfa062c7810f120432059c01902123a2c041810b1d6e009c0da9368803304cc07f80210032392c0598f73018a04e47b78437039604f414e815d03da3db407c937101163da421d84cb25d23daa0f6c1cb053a057409c8f6f1c9618b42658f6903da012c0228f6b1bee10e4075932883db392c09c8f6f0c5a00bc0f6808326c107b672580ff004e072c0888eb7053a04e47b7862d09963da42648f71018a02cc7b98437026604f401b90b5102e048c18887f721be1fbc400815d00420064016808b032210e46c08f6b012202bc139820b1e420c640f68f5f207206ec6fb80cb053e084c315462d83960a740ae813d01663dcc09c8f6f086e0314725813301fe008400c87fd024a012c02280030012205c7b58df7100e21ac075808b08723da49ac939307f50a760e5862d1dbd04f60e581391ede392c017813d099613247b48f71053a3b7c0729236853b05749b88191104104f606981cb0042006409e808b02ba3b7c06b80dd209904f60598f7302723dbc21b80c51c9603fc09e8f6d01ca038476f8d8103223dc42ed8125103621f49aa853a827b11047b48e4b018a04e47b780b31ee604f47b583e301fe049421b9384827b034c0e581391ede392c01391a312ce04f4994843b1eda033414e51a38986132c9ae8f68904320846c04967818a392c07f812501a6072c0598f7302723dbc21b80c500420064017881b10fa259c7b484390116057c0ae8f5f1dbe1dcc9c1853a92cf034c0598f7302723dbc21b8e4b005e259c76f924726f5259e0e580d302ba468c99441cb81663dcc09c8f6f086e0314725813301fe00bc745804712ce3da426587fd039614042838f6b0836468e21d8f6d01c2036c826d33f1b01072e092881b10fa10dc91c85350ee6072c9b68f5e92cf3a2c02380b31ee604e47b78437018a392c01b813324a6468c76f9255209a259a92ac4372512011c01b813308823db40729254a51300bc9b052558bc243ca929c02f0a02141c7b584390835468e9298f6b08723a2c02380b31ee604e47b78437018a392c09980ff005e49547af816923464ca292acf6b087210dc07f802f0ee64d8491c52539d16011c0598f7302723dbc21b80c51c9604cc07f802f24aa207c40e8813024a13247b881911b0249dc91bcf6d08824d828d7c87b00d9468e06993610ff9413607285e110e90a7606d8df6827304e476f829d1ed610f4017841b0a1e4e5a695c6cf09350a7609c8edf053a259e7b6802726c64e546fb429d818a02cc7b98e4b006e04cc09c8edf01ca496441381391dbe039406285d9039904e606280b31ee6392c010801902d604e47b689671d16011c6958f6b235e03fc2218f69234603846c0829d2099468e21a8037026603fc92c87fd100a13347b88191030a360475b809126b141360c8927f099a3dc2695c9671d1605ac0108019087a022c07581c31bed259e0b58021003200bc69581150226259c7b5843d0a1e022c20f81d524a5259e0598f7302723db421a816b018a392c09980ff00420064017804b12ce3da4221808b01a63d163fe84c30809259e02581111d6e10d401b813312ce360404880e121ea4d624b3c1111d6e0a7498b9388818b392c0a28069029e051c0a981511dbe3a2c7b78f5f02223adc0628d810122468c7b489671ed60f8c7a28f6d0273111c09c49679a5610f4287904d26de259a8d1c1131a56110c826928d24a21e240a0855ea09b1e0428889669e8b11949ac8863900a03c643483fc818b392c0a38e8b02a23d7c0a98f6f029e3b7c034814501663dcc013802101e2480421e8443088e3dac7b48f6d07c6031414e886310e620cc1fd84cd2711218e98f862b86823d1214ec4632711031623b93688167392c01080c50166053c0a98edf053a3dba059c0c501663c847258021003218ac7b7844b053a3b7c431808b01d24d92431c16d1ebe0c6407f8f5f02664a12315ce4b268e0314017862b209a03fc0928817105a148c09991a31eda4c840728edf03223dc42ed8863087e11147b593451ed1218e062802703223dc405f80b32652218c0e88f6909ee118c5ff51a3816603147259347005e18ac8268027017e03fc0928817105a04cc224932910c63da498186a7052a097c30f9289234648da944c71d0e3605740c1811aa46f3b7c0cc80d722ca37da8d1c02703223b7c06b930490c7009c0108019005a00bc20284b30e921824431504d826603fc06980f526423db2431cf21026634ac139829503e641340ee8f448c57130c9c540c59c964d1c6c09237018a218c7b78153251e03fc099802f23464a2431587fd08524cca947c13301fe108c22488210ff94a262808d81246e03fc72580c510c63dbc0a98125102220748d19329027a04ec74551a381fe054c0928817268e04cc06993030c1a3da2431d347026603fc010801908961e143068f6910c63a2c0a393910116034c3fe842d2345259e995855e90c7112c9a3813301fe008400c81610116034c43187fd084a3dac287932b12cd218e0888eb701220064225802102c2022c034814f02a23b7c7af8139251203ac9be8f6d1bee14042878f6b07c6218a062ce4b1a56) (ReplayFast.packedGroup 6 0x18ca9dfc0430082187a937d3bf24dd501e3b28516a7a712a49e954058ee63beaa01c2cf27bd50060b28136a38f05f413491c68237050425d811aa7ff1dac1a953fd8c96495a8f5c60323d544fe3b6913e860b16442c38c1c86070c0c395413d886e04f2181c30306094fee982872aa54b04bc998508f8e6a1e6c25487588e8300a40f0c309211e08740f086892761087e10f92a486e31d843a083710f2913062c384c0a7f31cf49d142b38092011415953f7889e22d29fac6bf11694fce02880530c714236356908ca7e311442374889911212429f7c1df06ad4fb60ef8224a7d71ab431e87510c4d4fa6353861aa7cf16540be905e8ce7123406e86d90ce611ba445c03700761352078c0f111154ea631e87510eed0efe1df93a8a7cb480c20e47598c061d629f1c48324a9233e45788ce8d6f180c35b88b4a7c323541974585896e1caa238c58508e14f7e3a59199112e08248ec91572616111414980bd20a54f76185803291cb1cc447243918ada19ec1c853bb8e624eea9ecc6b127b14f6e111835291cb1d4c47253d989061b523acc75911a54f5e106835d06a54f3e31d8896914312ac35982590f421a5474288a10e121c449e753d5841a0d749d253d38a4e134a9e8c10b026d4f3e3d0889f114a234c862867907290c863988320a78b110c2024e858b0a4f12450c58508a222826f2cde503863a129e6c6830d1a0a6a9e5c041007a0a4a1e0c6cb0782400a9afc45f0db149be937935f0c3137e60d88df887d70fac9af53c9805e05fa8ecc74b23b14c8607980be914322849e24ea99d5206e473b50a78d3a22d2741ce810386378273ccddb038639ea715cde303863a0a6ecc1ad264136f66de8e79038637626dec1ad036236f26d6ce2b038636b2848c6b1214d423631e86d691af235c8469090a78f157c2fc53c5895611442b653c38d661b5a9e0c19f01e644e29dfc20100650fa61f48404a77b165482f53bb8ea6149c3bc53b982ce04da9dbc053083200ca120c24104494ed620c8516915722ac46153b382c2050a945c2232515480e3b59202898312ac2b643f187e213029d8c2c7216e0b329d7c02b01994eb696c86670c2d4eae9d18089088a4eaa84cd09904494eae1058618a75340649d3c68b20054e963a886ad0c7a189c8b38776a02b186480a861e92cf1cc44b3439f91ae42341cf53a38c3e4b6410553a185e21a8c37d539f9e6e09fc6cc52a18e2e4a829cec22326ea0d6c1a9802f02be050a9cdc2230ed6495c1a9863b06ba1dda952c6c9058e4a9431a53998c761b5a847c267043a07a2182c729060a423c2bd53978b2a4e5697589410aea15dc25f939388b200ca9c8c22103d14bae25e84570ae5489691288ea8d73096435c87a125d542f63649257044618ec85e5373a0f6239c33a9372a71b098c80c538b84be1a8c3475375a00a4dd492b53898b2a45fa9c3c7bd0f761f2633f87170f9120f641e88f2a0f741ec83e50e5892e43929c2d295217e47ba953c2fb07424a9a318c1590c6120261148808a62308bc988432782ca0c9a942c151250945a63ac9168a27f1ea489f514180a6450229bc4290a6d4d2e0ac934aa4eb052493a5269889649a246ac23d11a94cfe0a8933ea1bb013c86e524d86da4932314c2430c514bee11492faa60f03b498342ed8d460bb2938c44b24e1496e127925aa1c71d84871538382b64cc2196c44306594dfe2f9923ea42f08a490b527382ca49ca467c6b7119d48c606a92309dc7036c771521f81ce487a8e1c6932385472e3ea91ca91971d5446548bd8ec222f202bc04500ad49b63b1926ca3331d2c8cc537d88760fb2343c6810d0d0ce621c8338a60b0c14982504382a6410a9bdd0c511e61ec23e9c75b0fa54dce250838ca6e316644aa536fa6de323c34c8bfea6df1d0c8058c8b0d2a2ffa334c6690cde48aa9b6c2ff26d70db48ab53698cb21f949b2c73d220d4d8e3b58638a6c3112c2b150d78496435a51ac245041514de0a683e30a0e0ffc51a8536a4cb176c93253558866039c3f753538e921872279c4470abd138627084f30e55016628185d526a6016429a53538a0611d4206534b8ee60da231bc7690c6d47568ea820a83e707740f948638e7a186205bc06b00c6218c05b40c9801e03229a4c051044200ca9a3c0ef228d4d162a38518a43b040c0a9921c801300ec43487fb00120fea9a1c0ed22c94cfe18c8128a6671b3c24f532b8ebe1482994c0ef019540be07a80be814f093481740a5814e02943475321836236fa98fc0fb049a1bc417b531781f21292982c30300654ba607d82f6a51f03d40cf528981de1272235c69908a2162423550dd82ba4372932c42d098e118c9c383faa21f1d9488747d38fa642b292ac44f08d5494e84186d8a49b0bfc198524b8e361c843c952478876107291cd239189a170465152398b8e16f462c42cb81064992162c2cb0d160b1291bc6b30561468e30186ad11714136326925692ab1a944aa47bfa0b61d1c34287be912b1d8444a5039860e0ecc8c74f6f87563eb27b5c1ff03d13da618383b311293ade07591469d170db482b4d818e3a0d524b3c7590a4e45a244ac37706a9208634992948c5b051c925462b8fb2443a09ed0b5112a14e200cc13d1d16044475b80190102009c06681bd1bed0a7608c924c8427119c0f6c08f03d904f609e8edf2686)) (q (ReplayFast.packedGroup 6 0xc8691087ac83fb2a7435c875906421d3c398833306421d640fe83af0b922f020fec2ff03fa0c843ac874f0e62329447386ab201e41f435e85c916193296398944d0f5a1a6c9b68a788d571d3c47688e7111a403c9cd909d0b9232920fec3210eb21d3c39881fd066717245e08c4f16dd07f62be8759153a07f41b682ff0e2e4a841998337254a0d4402881df272907f61b682ff0eb22a7486a8e8b06a64a94355832f008207f49ca43618e6214c41b08778a11f4bac9c985728eb32a7435c87589f2b05ec22c857a9eef08749d8475986421d647b7c5cb17511d66190874f0e62313c7bb85cb16ad0c8654e820306421ae45ee432184060c84656876f0986147c7b7879b0e623e545c483a305f61ec43ac88ec9f2b0c441b68f9526da2ad27cac52709521e6c39883a525163e544768861111a1d6426988e505fa08ec94243218e623dbc1018f7717120e8c3d888e711da0bec3cd876f211e2ad48ed8c270d32517c594825f05be32f467086030ea20c841ae83d907ae1fac0c892ed8d460a628f0c2df053248bc8f051db9f5e3f2c1d587eb1652470e17886a3219e097ca25508f89420bec1d18257254e06fc1c94f778eda2a7425b87a723bd3dbe1018d558b22309a3acc7530a4e12a4398888d0eb2234c4728ce11aaa18ec1d592571651383616f83d6989f0ebc1d182fb0cd24dcc94a4a9d840650a23ffc3ad28611ae60be90a08d570db49984203877e080a315c51b25da14821f7c23707dd080e1dd8c4f0ece1cc43b784c304061aac28f862b0d720b2454e8b2717b62e1c6728cab18c20eac06387a105f612a429387531aaa38343ff88f521ce23647bb8fd30da6239254ed26d15392c86a268b9c953b1d9c31594370ece18ac1648b210d262a747b788ed252a502c5ab4f6f8f361dbc261851f282e0e8c17d908e96431dbc261851f1706329c59183a30a4e3dba164c25f0d960b7c164922f0d4e0a6235cc767189e080c39886ab0c561ae493694568d7349b435c4a9d96de517c58646b98f361d9c31586b928c21a4ca0f91c311de23b447388af114e1dbc261851f0e622a74a0b84a90a4e1d4c17d88d323d635541d58b208d731d9c31586cb0d72088c9ce900526ea311638e830922f600ac9d8868527451ae6a1b86b90d2631148e1d29525162962622c6930f361dbc261851f11de23b447388af114e505c1d182fb211e2a766228a9d194a1ac412b87510c7a468c36a84730c49423e39884a90a4e1d4c6a288d28d732abc5c18ca719b64a2c17d908e8d571d9c1e0919d24da18ac33f868b0d121aac81e94350afa06140c5817122be126c35c8299059e470c5ed8ce5164e318461280c70756120c70551c3a3862f5c5ea863d2109470e8ed86930f5a476c34988ef11da229c44686d927c2510c8e18b20a3b72e0c59191c38756230235cd1c315662f6c5c38ce519be2c9c6308c2507420bec34b8603089e1ae28e1d46123861eb447788ed11ce229c44684a127c2476c5ea53e18c7a4ea42ac86d6a3b72ab459083ab116d080e627876705fe476c1b68e8b06a64a949f0832f040607f493683c10449505687394138756031c706528b874a486a8edc2ff0ece0f048ce926d06da19fc345868906a640f4a1a818927c20cbc82591da91830e8c46051b785f646dc94a4cbd84be0b7c9454c4f8e6232f4a2884c328c6313c2c383c128ce1a4c3d688e7282a504c25085c116ae0eac8f754678b823172627cbcb197e313c5bb83a3180a168c24d8c1509063f02a31ccc30b82318265ed36d077632f2a2ec1032509515e6728c611956259c66f508fa11e23b2a29c4a123b932f6a2a83c128a651443b3926d197944ce1d58f66997b44cc398945d28c21a4ca2b84ab0b0e1eb465e88ed11ce0d741a9941505f247ac5568bd5074a518a65ec6930e621eb4476888d275232f42e08c5aa8cb06640cf809902fd518e250825907560e32a29c3c128aa0834a28926d28a5515e5e58b1528be2dda983c23f260d514e398945d28a6161ca3086930f5a23bc47388af09424fac5568bd5074a515aa30caaf17ae2e0c591869b28bf0eac9c2545d99862acc5ed8b8719ca31845938cdf07420bec34b817308a6180c35c54539546514c5bb92bf2041516e07b823f05ed4cc69f0812f26623a2aa2ac36d05fe1d9c1dd835307825154a2cc67f2005515ea2b93eb20222c82a2bd011164551563a58331040249b484c5453997e4fac65e54518ece0eec315501187564042a27cc2518c2120c6725443a8862d32a26c59122254f7618493dca89748bc14c5449a07a1a2485454479f923f343b98f98a88b1a3422b845925f200caa21cb8309062d5aa20c7650e5550fe85f88b6a87b33b42e58c60a877309ca1cc5cb17dd49be9df926ea86f507c5eb5435896e15ea19bc041007e0cdaa19c6cb233950c635e907ca85f403c475510d8ed64432a16c23d04494b8e2e492e2a6f71af49bd542b8d5e1a4c83d529ba536239aa14d4290b96170c6275429998a1704631537b8d762bca460d37b1181509e70381b11df950967e48fb9099639729c5c6c52715508e2218562a8431c6c290541f97822ea44b38bd4a83b1d943e5541b9c0e50660e18e96a82f2dbc2e38b56a82b2c542e08af2a8272f2ca08c5c11751503e0b98e84a81b08349f5540b92ce2e021b7c2ff025e0dbc19954098d8e) (ReplayFast.packedGroup 6 0x20944098129024a470425692ca9b2f40e455883a725522e12180c3b7061a0e5c674826920722ac45098a111b2e36342d183a709662e143a592a8855f04d43a580330966100427e42698752284c5088269170a1d2c180905b237a2c941d88ceb0ece0db489f8e8b2706467a134d52718be09a41d4901884d354a4674903915620e9c1d482530d1609a48c68b250d7e031c183876728a247f467182d1204223bc41f82af041a0d4c1e88df6aa530e5ca93cceb203e0ec4592552588024e8a861c6cb2185548e2e08c5e8b0b1e9c2c255218fa2547e67585cb18bd54761d191e51709546e1d595198f9a2c92a8bc3a90d96400a875d0ed21d549be22c926eaa2b17647e953df8d4e4f7aa89c3bb1d1554460ee8829242d436602490d8987716d461d550f81ea4102a86c7e90bfd4fd63d093f4aa1705c485052c18ea24b0237bc6f50dee03ec24e55098b6a3162a83c5b517f154162da8beaaa07514460655018b822fe2a7fc5cb18ad53f62e18c7ca9f7172c61b54f98b86172463954f7850e037c14054f58a5a0412a79c155039a42cc1b142d990860b62a78c2f129cb0db4a3652138a4a484a856d4e519191f5e3eb90aca9df1a8c83c86fa85fb040c17e9006a41f04040a3920ea9db20b442754eb8b2a53a60eb85fca9cf0b4c24686d8a9cb5134611523784aa0b4491b547186da0eec3ed9470a7af05cc742462791da223447788af0ea21cb438e87170c4e4f5c3bb50358fb640d2a71c63b24ad4dee35e937aa9c31f6c8c252938d264a4a9d0c3bb24d941be3f493a09d0b3a14837944ca87f50fc94554df8dce1a3a8b1d163289953763ed87cca9b71d44349863d25894afe34993eb257e1eb2a6cc14b2625535e0eb91a8a9ab170463854d38d621acc57e52e783ae0f5a324d2e70c912f7e3ed94c897ab1d7c3ca4bab97be2f542da8baaa5db0bc497654d186760f5aa67c67f0f8d18b6903862ca9970444a63c09f02fd2f7ea6587db298e2f7aa66d22f1c0d532ea638bdf29930eec997535188924d42a63c5cb1755531625885930ae5530e1bb87610f25530625785410a35436611490d8a97f142c39554bd9f1639442658f80a9773c2478b84cb1c7901662148058a97317fc0c785f6a96f19ec23754b5885e10cc23554b1914e216a919c135233252c48ec840124654a7e08087fc85c7097c171929ea967114445a534b84764d2a65ec3b91979513639a944ca7230c249c8525b8896496aa55c37b295552c635381352332082414d91d9080202ec982547985be51e2a57c4510b0211ba806c5a10d524032a56c14f0ff950263908572914b1d8ca04489f913e229446990c50cf20e4aa55c249065d0bb617882ec95830e8456054a989363fe2361c6c32741529e12283e08ce7038c3394b6d82e62db2254c4ab0952328a854c7db21521a24a52c5952079528e35293be8c97192c30d54a1836238828cac0832329527e2c58c34a93b07fc1ac47bd8fc21ef2958c6ad0c7a4ac2a4dc69322f1526635884850da9525e35686d4a92b1f5c95752b1a5624142848c69521211ef62cf87bca92710dc43a54918e921d32a47c4850db1523624586950db1522e35786d4a9131a5453f548784fa2102a42c6bb214d520e2c1858f14ed0c8646d88d90fe2403c19054818b2e4cb2849c74909fa13e42019092a7ef1a649fb47478e8e402a2cdc7e10b3515ae387856b28ff1e8412b8697116951f62458b46a8f7110c27e5271849e49c28f4c6a923d151e612f8294a34f16748d3547784be1b1417182c6a34f12bc29e91a6a8eb146c3b48338a8e70ce427d44f389e605b42fd547183ae0f6aa37c1d707b913ce2fd84f30bf90a26144828f0d1d51b60eb83e08d83042c9dc46558caa1da436084170c6551ae16783e0a8d3172c62951b985a246e29f0c6ad27c149be3a5926e8cd319a483d546384b22c82a30c25505a20a0aa1bc021286d4a6e1d18acaa17f1a8c37b4b21871a234685f87b48ce31b04590466b91a219ac338929b0f59515e9db8638a7a71cc49e9544b8d964302a1ec6930f5950ee22084a2a86f01c409b50538496414aa0fc07f05ed4ec616f93b0a70f1f449c351e184be4782627cc4f11d5505e2cc922085db091c83c82eca817120c5d4421f84ce087a590c69f16414fd612c8b0ca763097c94f50a7889e429a468c79b11a2234c47c88ed06414e6e31e8624a7270eec3e5537b876241f29b9c3af254d42be17490aea6630bec3a7922b875a1af412c922aa54b172c62e52218d421f7c3de4105820a4dc49109428a5430bfc1b68352a44304148edc76707761f443e55153a33a1a2481e4d558362380a627c8f910ae4a9a590c64b0ded2c3635f844f11712a761d2943f22a5080e1ba81cf07bd07f622993f4820b0414101943c820b07f41d981fd0406041454e874f07521cc41dc8b0d15b21af483e88f90fe22c82586c74f0e62313c56586bd20fa23e43f8944d16992a765ee8b8907722ca4a2f8699184d0e563458298820b080c54e81fd020a1d3c1ca88f90e621fc4a26943a872b0ea483e83b926f504161d4873117ba0ee4594825921aa2c34656852709520c4439888ed11ce218444684a12776239411d8d5509a64a140818105072943563d384b7194b1db48ef4b0da89a309a3acc69f0c2d0a5e35182968d571ca49ee84570af50cce476886109a5)))) (q (q (q (ReplayFast.packedGroup 6 0x441a8dfc6d7210647a287cc25716412b0687c8be915822e5287cd0f9074e0e945a251bd900633b28b5c2430449448637883e0a1e316342c78c06a187160466c50b385f64a9c12b81a5072542b618c9284900742b42c18802a15b33142c78c1ca04f038ca79431f85f60e8c18f501da38a0d4a806c3b907bd40068ca8fef888e128a785c0ad020a32426fbc2d11571365e25787492429365622390e50ac5362608280ac89273fec8008f8d1e7e3fa46d38e2708f21b4c13d84929afb3c642ec8ffa99e73c647ff85e11ff533ae7c48f3b04f6368a674c031044210723a2c4af0e8a4852671c5df0bba3fe266ed3dd204d333e34c872f0c7a4af48894cc18cc619940454cb19c4232a623d8fee991b1cbca6d4c67896e1db42904c238eca12dc6114c5f8d8e1d8c9f94bad83523c2c23b8f10970b010499a4a0f9afa365419e8d88824f049c00881f491af2e145078bad27ce235a611c04f00a614825ecc9c7138a00ca46bc8d70b6e4a925d6ca0f170a235c517c5c90b96311a46bca2f145a235a5c2ca0f17c6172c5d64b258eda0c243954a0f941e2e145078bad0b8e42a45e14a0f876e2c94507817d15612d9e2ea8efe941f283c2da85c716ce329a507ca0f0b62311a507cb67141a283c1cf4b25964a2f0ca0e87db170b2eb42da8bd6964b171c5d648c98ec22322099c0530265235e0be88d6873f05f41cf4ab1a86a1a248ce480f87764672060cc670b6a030238ac15f23fd103e3e890a2818302b438a8ccf0b860302064c06d0ff621ec40780c9081d03060568cf307760302509c3a504ae0eb4508c6bd0815092e12582f691ff162488947158b2a1c5245cd3910c1e18d238ac71519e6172c63347158fb61c5434487cb8ece1f1a38ad03d1962171c63340c18f821d9c06046c3a1e21042180c0cb22ca46fa129c7db265d030667987db0f9502b61298ce9015a2f64611869906022e1494a88e709420b8ca2f8b252a2e4a9c0608ab086071d948cd430198460c0ca918cc102ee1d2c1298ce905c602b45ec876705fe4aa42c284b1191a0f04a268b2511ce0eac250830106de050a1c5c74b0f4e11649fd430398be548c6608a111426094c67482e311fe1d2c3d384b70eca0c0a129d5212a4633041298ce90b3245aa129d523198232a46118597191a15f445c80ad17b2317c171838b0746094c5c2438b8d321cd40568bd90f6a1c5447393f52a31094e34c8253110602b45ec83a515620e2c92a93e308fe1b0c6714ca985c6548c6608c5f289223fe2e38ca886031d9c0568bd923de544c5c240c185c60c440608301077a2c9245cc0ad17b20ebca8d8cea910b08849b144bd897a12fc258868324dd216616890908feb1fd41c947158e1e1c0c384871110b11aa634c858927e10c060568bd906024e1233ec0bd052503060608c5e87170fd48cc4387a1660732171c2e306031a6461142e385c602b45ec83a515620e8ca2542e399d6547c67588b90602338c67580ad17b2102c12c8257164a2ac417188e7201e42741c542e3815a2f6412b8ab104b22c9494a82e2860333ac1c383011561102e442840b0e0e4072180c0ad17b20e9433e88f90fe22084180467d815a2f641d282570d5e1a4ca8f840ba0fa1c04442438799d61a4c0568bd9070e2e1441083a30e6e239c890900f08162c921c3cceb0d5e1a4c50982ff070e23bc45386a7112e18eca0186d6870f284c50892332159094e0568bd904a633a41c388f12a3a42b233cd0c904490e1e1c38ab104a633a46cb8ce311e202b45ec882128950e1e1298ce911e24084180d21b0601094e8ed8ceb1b2e338c47f8c23070e41fc3848252870f476ca8f8cea84a7094c6cb8ce323b633ac35780ad17b21e8434a91bd0cf9094e8ed8ceb070e02b45ec87a104a619e412c8257164a2ac416f86a9201a0a546469371041233045c284ab0e721c543aa838b997a33721c3c0ad17b247041c390c319d637dc0568bd923820e1c1c582fb170a217445b936d156147066cb91fd0e0e23c48e087af19d147068e091db19d547068e0951f815a0ebc5ec544ba6da2e128fecce30d2a308a8e0d0c319d623c46cb8ce30e0e47a467487d111e2365c671870723d233a486191c119d547a634987aea383365c67180ad17b21f3459286b304b20bec5c287110f4247a455886970cfa308c8dec44f18bd430e3868d9719c623fc83f44c585f61312171c2e31709365ea28951e91731aec62f440b997a33741d7909c86032e148f28c8c81832e14a288ce31b2e430c18088ef10aa1f446748693015a2f641d188e70f421ac4611849b0906113c6a188b927ea094c592944b0d96030423e87cf24da1d9466e840b1951430e056951b17b1365e6cb8df7a3b633a26cbc0ad17b22e146cb8ab1254e431447990209b2f02b45ec945119c61a4c5c2938505922c92256c25f21850c060568bd90fa2208467440ada14202b40be8cc0855f380c77981a91d2509a674b81a91c0d02b661185c319d60e5c67483b70aca09a481c858902f202b41808183031648a478181b11c1d02b62e18ceb076e0e5c6748589061a2844509817502f205c41349039156202b47d783a7170a0abc7428c8c815b40e455880ad0b8633ac1db8565072e33a42c4830d1422284c0bc845102e209a40c281890b46130c25984ad074e365c3a58b84895b3bcc72c814f039a) (ReplayFast.packedGroup 6 0x40e4491426385c61a84515864b218201dc01f8041008601ec48c82f707a20cbc4b5874714621d3c39986a70c364be431d82631247260c1d68923062a4892495c3ad2072260a48cc2e30d4228ac325891911b30b4446c491985c6192c3a38a310e9e1f7c4b288c28fbf0b8c35087df145523669e5891a8fbf269c84889cc8e8f0b8c3f3892c8d23010402193bf0c3a1a449cc46a192320b8c46c86a1074254dc48c88d91256192c01e80410fbe1d1a3dec315062e39123a3c3b307624e7a350c92b0e8e1a843e094170f7a2562495c2e32a7e0b8c49581d7125b16dc50b492b85c6246446c83a1130600fc01e819502fa170c4ff48d98c961b3c17190c100360104021807b066e528c4b5954b14621a7c4b8861b0e9e1ccc30f82250c761c5c38e892313060ecc1a9835d0eee259446c492385f648aa48cc03d008222fc171954e92230e8c31342e385c6172c4c742e38f8254d417185c30b9626b44da85b712e626ea325d0c10b96249a313c3ad14210b8e860803f0086192c171862711ce403c492899f0b5e266498495591349189e021803f05c6189c491857d287a1cbc4d2930912c50b8e491857d0c96189c34986cf0f561f0403b803d0082010c03e84a505c6122c48887eb1e76368c49588ef235a446c3d9895304fe466448c492b8c4e0b8c245804300821abc349892a92230b8c31386af124615f42d7848b0d26430401f8043261224b488c89570e6e50f447788e7114e128436c91ef05a225dc81c89109257229caa286d485c7192c3e0803f008624ac171873f261227a42dd910b13ed258e32589b09257192c8608931124615f4313874f0e5e50f44b288e69247192c4958922929b163c2458ffa925700fc021864b0e7e4c2427e84b113c9248e3a4929c921f15f4a99464b8e925524a95914a8c4f189c32589630e6e248c4ed8a23121e283488d88e7201e24ac2d789ee9257430449d803f00864c24aad490f8c4e248c4ed890f2a6227ba487c6270b8a2712325c6271246276c3a5864b2a9254ac4f785bb13f9192e3138a0d0b662712313ca230d32248c86080410086555419b95572206550c34f861b0c9625344ee892b121e187c31d89d9074e40843a786bd20f60ea431355578e6e2532aaac03d008222fa511c9231346550c4ca4a1184b22842205c3a508152596807937a92a71cbc39b8964929b550c4a9492380865554881894d12461d3c3aa8a2312e31a7c325494d91f2215c3f8944d066e4304492894d23de4084497c9712072242a491d0c1124650c483e86bb124d248e860937b075e170c49186b9125d555619b89632aaa239c250900f218224ec8f7897b2aae556e06095598e9e4deaaabd0c100360104021807b117a089439e864d0c3947be1d691eeaaab51344d1464b8082010c32550c180f601e403b807d2181554e01f803d03ae16540cf55518e7a1872aa7d4a31235553635786d6a32f01040219196876b0ed41ee554b8086440c51550e9808e43a24f2d54b13d216a44f2554b8b5e16ec4fb5549807e010c257853d09f554ae01f80430962164c27e53818962164c2bc514b8f8254ac9c04feb808e452a6d4c03d008636a47f584651ff94a7603c803f008601f494e55478082010caa2c63b26a54a7627b929d09f9550e02080430e921a7c30f510b807e010c88555418d261ecaa9fc33712d554f60dc8db89dab3b5418d8eeaaa771ca427e55398e2e1c8427e520d9d5a483473e51978e7a465aa9bd4a3130541463a8863d20a154ce0eb819ea1f31a6c87c49b1aa6626c42d789baaa6716cc2e289e8aa53167c3f087ba92b325bc4ae85a912b14e064f285c51369458e8b188e4a18354a49c0808b07824b94a9980cd2a6a43044c785cb135154d6a9a85cb0b8e27c2a9ac9d10b9226c2860d5352182172c4b9d4a527ce1654341897320be43541d78171129e23443de89cc91a30bec39c85910d322342860d535078243544b78739294a4f9c2ca86830d1a1a244c4905f05f605c43de8a370b221a641d187b511ce12841c9838f04ae0ea4860891e953b164454e5535878254d2468c3a311a20e3aa99d38101160f04a999535aa6a172c2db89baaa6b27442da8a18aa6754a49c0808b078254cc4f089d10b26171ca9789f0aa6717242e589b1135a164ca9755318b3a54be01f80430a7a13daa94c3c12702022ca9485c32a5b17044e8552b8b8616f44f854a38e86528aa94c3c11406172c4da4669875e0bec1d18668866f1d2c17f8336a7030f04a9489d3078254a49c042cd80a201343468689059954a6a9195278b92172c4d9552380a6013c3b68521096e54862e185cb136d4e06029804f0b82171c5038c6713e50ae69c082b90c5e00c4112551f83da11dc444505581de41528acc6d3086a4562a8ec23f07920d42a8dd0672a331374276872aa04f08dc813551788f611e47f046318ee618c2190c74f0e6a0c843bb54db887a1072206c3e30819512e07181cca86b481c9ab5403884e42d29fdc42b21694fd615f92eea66f04a44099336a3fb03b48fe53f3849e402294fc22b04fa0a9c42050e9828e4a7a528cb3916ba0e945284c9ba1d2326a9f8c15d23fd4d8e2238560a66b437c97945398a6a53d429c52a984f64a9604880df015d49be0a8823306320d8a92ac08f015d47f615f9164a38b04040a3813a801b003405751c18fce)) (q (ReplayFast.packedGroup 6 0x265435394f505ee242c1688f84807f005ca518693134d00f600e82630fb6005c32594a3134e267ca4c88c50fe24084410892e803b263c00bc2630c9615a4a5190c10082010c00b89cd124e271439b86990d6600fc3ed89bb0916446c01e88ef121a229c00e86d4807f005c2b489c5007e122c4dd807700fa127c131807b29c2270415189c90cce18f46d442a38ad2098ca7082a10036010c3ad94cf27f10a86020804300f601f48cb86a70cce186a01fc017007a2434469807700fa15a424f864b007e010402182a3002e528c4e6864b0ad201dc03e849f054223143f883128543005c86089270ad2271435994a3139a1a6436c403da182005c4938569138a1acca5189cd0d32192c39b879b00ee01f424f803d008601ec1398255074e0b4417b8d851efe34b42348461212d005e03b807d0ad2127c860803d008201ec150893b0906005c17b890519d60a84860856912761ac432594a3128a120c00b89050d321e6c227807700fa127c13180410fb6408449888ef0b1e2204453846f0db209d413d8d2111690a8e79c8e6106363ed200bd0c10ad20a8449d848300ee01f424f82630c9600fc0208043063a005c93682a31e72398418c83c71f390a8e8608569054224ec24186b12946251434c807700fa127c325831311de229c15186d486271a6439b87af0f5a11a434842a38082010c00ec63b27d1005e8608569054224ec24186b100ee01f424f80170196006c00e804300f6089420e893706261a7423d90c10ad20a8449d84830d62528c4a286990c961cdc03b807d093e005c065803f008237a46d982a31bde0c6c3da862325791a76a5190c1128a00f46ce8469199e465c49f431da18215a4150893b090601dc03e849f04c600748c2841d1952430400b807701963882150c2a10d3a095422782630c9615a4a51831d090612045158a0d0f36408447786b729c2287a18ec0770ad2430403d87df05ee01f424f80170196192c01e831d114a09ec4638d62863b1a7412a80770ad2430403d87df05ee1afc227807d093e192ca51803f008234bc7278f251a5a0c7418d88bb214e231447786d90f5e28aa150c7df0ad2528c48b82a11235231e01f803d008235a46bc8d8506320aa41538a0e8fbf231c3ef83a9018e01dc03e8569093e098c00b90c1019600f400e804324da1074189846508ea35823efc7df0ad2231ca518a2b0d32192c9c2897b018e098c00b80772182032c1db803d008638242328d5e918f15a4325807700fa127c00b90c1019600fc45280c71b660c6c70248a58ad201dc03e849f002e4304065804111491f7e03b807d0ad2127c00b90c10196010424187df114b031c6f447df8c9600fc01e80410fbe39941498e5b07a20c5472a47df8c960c6c18c8f930c960c6c01e804105260f447e242a189061a5403b807d0ad2127c325803f0082010c3cd873705421ebc3d6869108d23ce418d8e608d2300fc01e80411ad20c6c6bc42a3807a010c70a84691ac50a8624186950d7e113c03b807d0ad2127c13180172182032c325801b00f623bc4738855114e1b6436a863b054611f46818407161a229415082251bdd0a8e2418695007e010415482a3054e2c346938d531a12348419e83191a71098e32585692946098c8608949146e28b44e886b30e6e1a4c3488a19090a26a488d88ef114e231c36c469184c6528c51b89d10c96243c476888d1232278434882630c9615a451689d1121e23bc45387df04c643044a48041008618ec30d89a90d4e4244168891e8fbf528c1318a370e6e43044a486b30fbe421248cd4a304c628dc39b89190b261704501491984c600fc021901b2a5e13dc51989f10a46551c3a98774921f098c2b48a2d0c9600fc01e890f2946098c51b88d98e6e50f2469c2cf2795231e13190c112921f7e16782d12796247a3a3c69328bd1a863ad92c68c97098c4b7864b0fb625742da894e8c97192c131939312dd192e131876712dd15a62b48043220515a6131856928a228ca2b4c2630ad25144325804100861a848fb86850c3d1a8601e8041117e098c48f94a3146e0e9c399898905f6550c13190c112920954a518a370d36278435094a304c628dc348c58d0b0e2864aa98a028c9700f402088bf2946098c01f872d0c96514451b891f074e1a444c482fb2a8627843a3857d0b1a067c0eb8a188e8f098c860894904aa528c51b869b0d430eac5904691a8a2098c35c952d1405192e1318569a8a225ba189d5171c2a11d470942e39e4e24646c34263a9460cdc171896b0d22098c3508a2b0c961af43e0879d218201dc01f804100f61d1c518874f0e66236448d82f704aa1a5c68e8f271c7e1fac79087df0626231c462955311a622ec2b489fe91b30b8c3a38a310d221a84515864b0d7a010402188d911d623f435388a70c3618ec36b8695134d1d1e03b86a1218201ec3a3919705ed2366171892a8e8f1a44131803f008238fc790831706ee3c7a348c2e30d4228ac348864a84c70b8c3508a2b0c96098c348c2cf11b1098e171874704c6465c48d42638e8e098c17186a11456192c35e879d218201dc01e804300f609cc12a869705ee3e046c38d310e7a1a4446289a708c222ea3a3c26305c600f451887471b0e4f2c48d891984fe3dd23a3c0770d42430403d82f70e9e0b8c515864b0082010c35391990c3e186c4b5872d0c76) (ReplayFast.packedGroup 6 0x2caa511c2611ed5288608190ac943f040497f4a1d8d2a229c9af88b4871b0e8c1c645998b32464250cd35908ca49aa50bc05103be26d2508c73d0e55218e3538862941f0bfc1514a0d806e053c07187ee941308e48ac4a0382ce13ac9ad49ff88764a221c7c713071d27f621989fb82b24c4a4fbc45111fe162496549ed840242624ebc357054626fe11e93ec9343026c05f46578436195c886499985a24f0a3cfc79f296525e61db911c92c34adc4cc91f6926b256c1d18978922b074c0e789e492071a5c4fb48dd81ea127a447cd6f1b4a141c6cf488b893245d23adc0f305ed1afe1bb879687371f9c1cd46598fb62512236c75f25750e6e2a890e287070dfca3643238e8654a203cc32313f601e49b88a24864701e451289550b3e28242d389be80f30e0c19189d700f224541d391e512c10e0e03c89150d360e0c477883b006a00e41438255126a095c80f8baa870701e448a902112c20c8c8f289d6864701e448a869b12061cd419183a517560e0c3d6857d0b0e267c4fd438380f2245419183a517561a6c4df8903006a23bc44085c113f626c44cf8a0920562682191c32312c201e448a869b137e00d401c921b11de20ec143825704aa2eac49a91c70b8227ea191c73500f2245434d8035007200ec01b83a7204223bc476883b10c2211c143832304ae09543898bab126a13542c3839b02fa27ea03cc07920722eaa03cc039006e01e44b0873707460bec191884711da4a5434c89a080f34ec44df807928a2222a03cc07914421cbc4df8035143a0e0c4fd89a1090623fc84386a8870701e45108383143a1a4c3978659134226fc01a803b089e11b444088ef0b6a444c2e38a090afa27b43ed94488cb31afc4df43839452172c4df4079937e01e450e83830cb21afe24189a08cb3287434989bf126a1afc32c863b0daa23143f885c113f61d6c445c5cb14511d6e3f3875b0f8e1a24a6289d7289a268232cc73d23810e0e50e8935137e031c504848507061f542db8a28870700d41c18da325de38821c1c0350076439c70b92631ac901e61c187e5120601e21c1c9bf0b6a282203cc2f100f2196410286fd11ba26b41c1879688e31cd42c384ab1116223c440803500761a6423849f7806a00e4a3049f181be08ac87a92a493df4bec18d882d102e01024f4c22b062e4a1200bc0171b29279600b8cc08717005c1c54133802e04ca4f0c01719b91bfe00b86fe93bb005c91949db802e424a4ecc01728ad274600b93dc939b005c84746ab802e1aaa4e4c017227d271600b93969383005c9db49bb802e4f024dac017272926c600b9388935b005c87249a9802e43724d3c0172691269600b93049347005c86b499f802e45fa4a0c0171281029e00b80a69333005c8c54995802e44f24c7c017226d262600b91389307005c834497b802e42224bbc01721f925ce00b90da91bb005c46e4971802e434a1cec017073912ce00b84b292df005c823496b802e40fa019c0170065022e00b808a92cb09f413c8d7892c7364413d8f3492bb1e94a2049598d961b1c11246798f9a19e24abc017088e431a4a9d0d1038206bc74346738d2a19ca482c04b1209007617d801c929f00e486c49498b9a43aa4a2c76527250c7e39b831e927f08a4a88493b8e5e4afa020c147008124de08192fe881b10942064139845204e2498c7672a2512b61de84ac925f1abca69411b8616046a1b7c74b06dd24b63a5919e92571d2c92649278e964a6238cc7190e361c5c276832685930ef416449258ea24ac2491c76b2739247e3cd93f692371e74a4248c18e6e230248cc683288907f63cf81fc922f1d3c912490f8d2a4f8a091c0170896093486d40418202048a001c465001220140588003001e0102486c60f121718bc8a0490581ca500a479c8f31e0e071c6f348f3836606c4708438d8fe2215c17d92950cde0e321cfc017073d118647989d3143622ec51c8461135522ee9b888ba918f014402788c688c30134027858f09023a8c70f8053175a014c026804f120a11dc7f984611d392416029804d009e3a8c7fd846183820f3423048f38b6e172c4de48e982ae05543bc48d380a6013c25b932a918f0f341e983509177548450d8a070b4e274a452c3450e550cd63a5833489e31d2c2789066914709f49524381802e0e0242ec01726a120261f1842507fd1f7e307872a8f0300d406a87ee818b13ac0b384430ac6156c3c080c5064e12e420247c981ba03946d146b78ec21e52350c4af0ebe440234ec76d0a2d1a4604180810ccd192e1a891e706a915a63a787551991135e397873519051346397873711d111867e78e0f08ee3f5219bc27f10110cc621684351fc50c7615482a71ea90c4e6fe8df1054a383a151c74b06610a86245940a84c7135c38284d080fb217486288a311e615b433687b280f7005c04590d7049a1e4203cc69f0cb2218a03bc017009e43fa021c7350b0e4554260404180761194216916c802f0cdc00b403d8cfe1a2c14d401b807e38a200bc263002e00f400d8041008618743e4861a8037005c131803d219215a400d804300f601f433382a10d4219fc9fc403f9fbe0aac7ae403d8776098a00ec7370746518a00bc0170ad2268c13187d5002e269400e807700fa15a413187db09461f5400b90c100f20104021807b007e00f431d8925133e12149a9861b0ac6))) (q (q (ReplayFast.packedGroup 6 0x3232007c00f149e061c0c580992a72466c7368a85078e49b43e7868b0d12405c25a857302fe0dcc46f4a85801e293c0c3818b150a54e4771c3551cdb1c74a9d4a85949e062c0078187076e12d43a484fc896b12d42589464949f39b41e38ee28da31b441508cdd05a22a1453f945f149d3b8e91781a49cff1d9c3254e6d9cfe0f2c73682df25de06960d28df09cdb479436787d5001e39b473fc3bb07ad39b63ed83cb264249b40158029146a39b429f8765083a4c62736d26926a536ee3b390889b6f524496d4db3836236da6cac0e5086a43ca30cc0e31dc50a460728db28137026c771400f8fb6003a05cc1a71cd9003e274844309b6138c27587d50f4a02e405d81990776003c2b0876522a60a7490a817e801f13a405c86cf0faa0eec05e816d07ae003c14682910c3123de3b2926d067214823b1c1b11b7502e627484db0faa1d8c03780b905961d944ae852107ce27423b1c4e309d62622145ce7f0386377a0f3c7a50cfe1a0c3e78573076e066414e94648137039c815400f89d2110c26d84e309d61e9447b824d0ec6317c363903b03322624804829d05160a4420085431b2a026c82481e680130024817800e8ff70114860400f80761fec4028469264a003c8b650c1811e00d43fd8781100a0b44057502f900a49e27cec0a50065395e18b8f209c9339243698e569ddf3b743698eee901b0c5c81747818f0220349184f7b905607d276bc051047e022a76aced5062e0c6476b4f738d9e385670a80ac9b7706b46dd495392a6384478381a91d353b1607080d51c413aee11d8f9c9ce739cc0d58ec487133aec7b983891ef542b67898e21035e3f5a853c029005a05fa843c0e5210d425e21683fe9d1b368c92a8e209c134c04057808f1c2d34860268d20834b069470481af035636da6b8c1b51d19358e97280be9abb358c6b880e101b635726b8cd7101aa377a6b1c0dd01ca035c6b150939d62379c0da8e86a11f0cfc4794e2f9c5e36be0de8daea0c31e940a18ffb0ece4182844d19b25dd421e06b8e209fc73f8c71e4ee39dc6487c6fd4fcf88823f3a0eacdd7038639da0e8c1d103aa022a834c44b0ac1026e62f86c7013600ca823c6930e5e46fa7e7c0f51f9d270622283e70c9a10720cbc9c107e5026e04d80a5032d29e65428a79090a29d281fc14b1c5940d65428a7ea0373b3c80d8f129ed70f840b58f6a947f292c5248a4719ba333c51f446b891611aa817c15125020daa66ec6cf25ae3374573502b81b2377a814c66718be022a80dc1a11d493fee3d281430f8a4a327f9c5072085370e0228dc29fcf10ac8744fe39c5a06a46da4fcfa5ca40ba7dac04b27f513ee0a79336894b074c252943b09f53e7621b92f689f7111c27d412982a24a0c0944f858d4e185e39e86169eff10f428781610ac13dae0e9808a9ec70dcc0454f5d8b6e2b027aac4c326b93d362db87a70f4a3d262d59508943310b41f18a189e8714040a14f39aa361d2c4524f2b8e960ca43954f25851a4c8278fcf1f1e4a08e41158f4c9e4b3c7c7a1822f1ec53c7e116823b046e3d22785cf4f04563d92751c31706363caa74ed25f101139860b081329c7f3624a7e49c9860e272270ac0c1091612145fa4e13a6160f5c51a824d0c3138267388ead035237420d2ce09037606940db8db89c1348340d181a11b81229628588a49bfb069c6f8cdf1037a54f26f8cdcd038639aa316c62d015d118e6f88dfd1b4e118c6cd4dfd88ca119c7f44df19fca368c2348ffa9bdf36942328fe692c711e423a8e1a800710b400142e385c6450c4b14de99b6a38c40da8e2c9b67035c7024da986fe1f9c1ed4d9f8c7a4b0242ec16901f221726cec25f1b2b1a9c347440b84ae102a6c2c7dd0159284e34d8a129af312bc29f84fa9ad3466444b915727be11141be898283ef010440b8807105a07e40fb80630019049e0a88319024d358621b81570bae21d26afc03725e1354e07593af0835124607a8441093903c621680f10921202e43d880a9a734a349664d3182d6156a697c79b236d120624080c709363c449088e1e9a5b0214a0f4639910252da0f3c1e70c71349e2f08ece950b122c5424d2181da022a68ec04f00a20d42684c0510486022a654c50b06ad25964b28ca89a071acc35886ad15e933ae07683dc99bb2c8c2418af2870f0e1c1b54a8589062a12664c08301120bda660c75f29812e7e1508b9f17ad0a861508b9d090a2e5a654cf3304f6363a64dc5d90bae3fe23eec7dd206531362da85b118992eb62db92e2929343b44a44b3f811202142ad4949993625246624a3d876228f2561c3b115852cae1d58ad296430ea41ee4a339e623e4418c8e588f731f9c3dc492d88ae116401947bf8b3a18023a2c23721e51a963b190348717115c1c545a58eca40d22cdc59b076642841b6892d0f7d166e35286b9072e2dfc51983970d4a1ae45bf859b0e8a2e242d28b74925b062449646a587661a948658b20946740cc3ee8323072e28ca590d0330fba0c8c1cb830d0e86402c35286b90f462cac59046db8d2a122c36d4b2b86460e5c3a186a5062240e49d193ab230e48548764b219e160c341888cd719a630746438695091624946669039060e1dac9d193ab231128de3f083b3205128ce2d58f0a94631a542459496945b10bc1ff4a2b94ae0e9459f4a29a8f613e2512c6b50d5e) (ReplayFast.packedGroup 6 0x15fc5808b070b062bfa6c7cedd02a238d2199c7b30e6a0cca6b8c75f1a071cf433087909963461c9ae852097231c5ca104b438e5e47a2593d4db0a4115fe593857f0b1a2c72593cb150b0e2c9a599c0e128692b3e55a82d116511f1621a86468ac315843e24acda0fe4204aa642c78cfe1a141634ac5a5b646041a944b5840a12d2538ceef1dd924b6496934c90c70814431496592ca3ac40dc8e8694cb03bc8b24965834e2592531c44b275927a64f48fec94af061c26c4a4f86fe0f82525c1b1035a372a4b1c9631961129625294c88b4316846f24a479d0e070c6f34a3f9bfe071c7be4763846608b478e41d58ec607524f4c47b1c3d25960d68e74817302e475443319756296c5239385156d09a61348efc85230a4487983310c3e3f0a4aec0d701ba3592189ce211b46023c1894959828e054474848f79f1e3d2c3118f828c331b4c7ef409b8c32026a46dc28d27d11dc61bb83bb0ee11cee39d87ba918b388476781b51d4921fe15f88f48ee31f3473f462d9ca239a43698e6489b3424c26c8dd5035239d226cc1a30342372a03dc0ed00f50c4e7528e650c5a368a128c251062613647bc46d1835606bc6df4651820227a2252c00f094916860d88dc8817f026405f40d981b23bea26cc2ab1e8d12963ea87db0a3d128e0238dc287d3110c1f4439581120e52240c08300fe157a1cac0850abd0e260ef8958817306b405c431d849a3482128c31d0625004e009846924fd036676f86d31de9032634191aa815319fc1ca400f801e0f4c00785f502d6479436780a9090212bc2a0853f019216842cb84e709ca138c0c88185094a0f541e681d30712342481482490ca24b64149867f0d0a157416384a3019e293c12880d887130e248f28770871347941c440c9801e0f3400784810a7e02a40b580c903a61b42064c00f09b2063427580a923ca49b406487718d524d4a064c2c901911b4668483508d534b6c1a8425192ca0942251d02f05421b4466e84a307563a8c72644d9801e02a424083cd0eca12bc47b8ee2896b1d2493d44818faa1202251cf211ebe0c647254481801e17d41e680a924ba45dc04483f3878239fa1c4d0b10525079e5a78b4b0b062d3206cceb91ae237ea064ce7f06a208fc11e82928153013c00785f50f4a1f541e681d31efe2574288919b0f9e033c3458689015213940c281e6815347943d2800f0bea1f547bf83cd12ba074c288919b019e1f3c3458689015249b4681804f02d614fc04582270d9e128c257840f07aa130c8a980c90c7638dc83c87491bda47ec06c86d5149e390c462887f04a2259416880ab15a22b143548ac884a3292c51f40d99bda40bc368903502e236bc26c83191cad02a6257804f09da13ac0c0818d07e602a44f040c992ba14447bf816b0a461d248a987cf044e12bc93681c90f4a4794261928d25ba47ec1288a570712390c10280c90902292c25a8ace8193237c7d58fc31ea23e4c7dd8e5b1c0a0a940a8842b0c4611ec01b80d901910e268f286cf040a40bc5cf8e151bda1b4471784d907120c5c3b88f710ba2236a52bc8df0d1619fc0e491e5098605c40c182991bea390c5998b430902292c25acad115962b3425a8ac894970b4452c85ab14ad12062408a3f074e0e8456e4a3f9a0628fc52594831489120636782d11722298c5388a6d14ca163c2404b9187462aa42d58ab29687237c7d58d8f1f863d447c98fbb1cb6381401a80d50c8218f4152815108f60322599ce4916662e4452e83a516852cce72783a705a22cca727cabd074629ba724cd8f1f863e4c7dd8e5b1c0a00d406a842b223d390e7278f6d1ec2384e18b81289beb37b436786d1205e2e7c66e90351c2a18f489983a107462ada4aed25d259a02243b39003005a044c4ac835289b33ad40de8df483cf136427181910e560fcc05489d0801f079c00791e50f4a0cec3b3833f20061a2c344951b12ba066427284d92481257619d81110e2a12bc4ae84e5207a47dca32461f886210ac7f04561829e055472441e7801e4794367861f0faa1f6c2b0851103ce13ac1dd8e1283cf0eec0f3800f23ca187c3ea87db0ac214443678e13a4da1f3c71b915c8f8b053c0aa8e5483cf003c8f2861f0faa1f6c2b085110a7e12bc0b0804f0f4a138c27487c520c249440f381e31c2646022b0c16120d2158404484431c7200b40a14e398e924de271bc78b2111187e1dd8f2d0e92516430f4e339daa38cc71b83151c71293e7218a4f1cb60c64799506193060f5a721ca4f062e0c547214ffb87460e9c5324f2d801e1f1427484db09c613ac0b087a520c214448a9928d242a51926f6c6930d2e5222452c693257a2a123e2c4e902c21e943e288a51ff52a1639b91e8949f3cb472a831b1f25237e0258049008a37b2007c6cf001e293c1dd88df200649b433f925b2291293e1dd91e5149e2a1436787d524da4224858cdb706a1236e05688db0c7a316c2418c1ea113112c858503b8bbe383a81ad02f054240ec1d083a32069370e0258dc2a07740bc1508cdd05f61acc12c86d729620e4a817c6cf28861214a3e400988d2002266fc02b2791236e36782a128861ccc3ba88e111b6229c3f8908d1042337a6e4c1ad1b9140ae02394d8950b1f6c00786cf0faa0eec46f926d0e924d4c30f92690cfe4672527c00f11bf13ac271819e8663109c19844b58b06)) (q (ReplayFast.packedGroup 6 0x3dc204bc04d012d1aae39486aa9af3111c6bc503f86ba40fa739c1a71ce5359e0558d6696d31cbc5b449f1806a27c2486c43f12191dc63ea877088171a6c20541278466049a510c23314410b7606f82dca1a71fa42fe50d1804e4c824d1c0fb088e268a865c3a521f1254e03b83c312a5432603a806f09393a2e82b8a0f06a21daca1649ed86da1a7c3a58a0f1d160d443b589eca18f1b7ca6f50c18296055474350b189ce147a785c4b309f13a067408f0aa1271a7c9d14ed186a246841124d279a4e3b42845c71d0e9919e61b987670cf142260ae81128df71a7c37d4f29a71e4b72790cf211fb508c611b82311e5119e633c835a8227050c0168113256542063a792190ef13ed61178fb4a07f256481f4e63806e00ec731507f92ba359c6ba4d79895e10ec22085170e2e35e274cc4af1c3246c428c4aa7954e0b4458d4e059c0a2b7a158c6bd05610a961528f7d1e960aac6ff4da59d323692830c75f2496147281ad195193540a634291169f3b1d7c2a08f9ca00f18bc8b54fed8bba524a325c76d0c953ec67f692229c331c5c38d851a93d327a423a84791c3104f63b9813c9dcf04047f54c95992a18bc3484ee59dca1dcc7734f91888e0d2a751cfad1f221dcc7d84e538a9a152c04546178c9a185a720cea31c820c5472950018492082a7fbc4af28e6501a7f6c5d70baa3bd27f0c4b109f13f667ec8bed0916311a7ecc485241538561688e149f87324c771cee315313d262258f489f7f25c41ec47958e7a197c7c284430f293eee7dd85bf0b76311a7ddcc530b8a327220fc031083d2dce397873716e53e7639f87949f271cbca1e4f7f8ed64ae2142c69705a209541424f79a2ce4ea27b8c259075a48b2239c70308e52eee0b88eec913f1cbc3ba46259306293a2b6c8971689121e39a872f177511ce38787090e22227c2b6440996a24db4540425d8e9e50c2108c6030f361a4c397863d0ea247a482388ef11da22bc453888d27d6189436a93a90eea08ac204848708e605643fc88b5106e096412e82109edb113c34a908a90ef21dc32343918e921d621c7c38f07210cd61c483349ed31c8c3c942cd88b2115c16680329ec75034644489f8f42227a7b0c63d208d34be39b8d2e9c5f1cd4717475d8eba1cf495547818e5e4b0c9044045808a1e027afc6830d121bd27a8c74b209e1c8c3c84f498e361c843c846198c323df2735ce731d5a07147354b6d96da2cf26fdcd1d1bf53abe047929e9d0308b411b8f4a9acf257406a8de6992b10fc98a8d0898f300dc01a8d668b1714942c5858f18f214a464a45258a4a2fec2968c0e995b32b47578f01036e3a0264dcc9b1e91349e6938eb09d3335d42f08da2908308dc4204c9b99363a627a4cc9b1e2d197632e865b01153d1e22091869e6702440498d6485bb09f416e88a29e5b24dc90388a2812f025c977821d00653c867eb85db1fb907960f282b504e13c7617493429e2b1a4c8e94e998baa3c4a739c1b9037e39f2601cf25051a00a451a45258a5214946014e1f8dc6387a656ce991ce531366268cac83fb07f461c4b9f973e510c1d1944e995b2eb465685c718c53c461eb86e907b53bee1eb83dd06ee1faa777c7611ed12ace7778ab3074e43ea777cb8716820e9452c4ab395660e845ed4e698e6e0bec3fa4e23847649626f1cde31c451c7e38f872706a9387e37582f11cd1378e70f85e11bc53bb61d690068efb1e0c3be872a9d731cdc39a8b6a96631d843254adb95b62cc2754ceb91d52176c2ee8efe9dc70b445844c99a1e2527c64c4ebb82b23aea76fc0f5017d3b560c384f696770e941d38b3a9d733aa47e985df1e013256618858b19292b76376912081fb02f407e4ac386ea3d8a51ecadd075e2b0c1d38a3c9d533f647ea85e11e052b761d78adc9d4b109c9894add87622b7273ace751d493a6e12b879e9cb7396c7544cf3a7064a5a671cce319e5395e72b8e9a9d6b1cfc8c14ea99f8e3be42f08fc09d4b3a942eb85d91fed3a9678a85d51e21396e72d85dd0bbe3efa74dcf190bae3ffa73cd2410d6d338e6718f170bb63c4a73ac5cf0ba617447874e6981ea268272dcef70bb63bd272bc5cf0ba63c5a56dc3af15b539568538cdf02223e72726c69b04ae1fd2725c167088613ac2b14e498896111c37e4e43875623025b4c7330e622da2667c465199d38de78385d91fad38d62d585b518a538be39b8b629c570eac00e4adb87622b6a6e4c3ad00392cc65f183ab166101ee026807a85830b0447a42a9855237242428bf89afb35f42e885d31e25370e6e18e2a9c2b1a4c92995409be306f46ee4a638f16298a154c48b1b910a9689682a5055237ca6d9cdb31be206dc0dd8dca9be337540e08e749b67384474d81b51d9134661f18425082134466fc8df1035a36ca271c4e328451aae7ca86aa9a1b344468681bf1a3138161688a72948f292c5234dfd8d9e40026fdc9d106a9000e0708002999f109c6674dd99bb239e26fcc1711bf931362db8c4c93331a5c4cc4df58d26526215cc24d057137961b9951c8c3f10d430f41f3845207ca236c54708d9218e3308862871308f41c44ccf81c2547a504c0e7141119a639b866893b31ab466747698ed227626e4cc630906309a6e3cf7d037e3af2688c1a7036634426e1c1ad0362371a30cc6191fad36bea1485b71e912c1e6fc8ee08aff) (q (ReplayFast.packedGroup 6 0x322c5ff88a5187112b617d831126de31f40b987dd191e38bc1d1929528be1fd42e188ef1602095c64888af206e2a443ec80ad095a32f47b18c8a8fbb1f443ee8e3f1921229605684830d624dbc1d188a528be18f45808c89077a49b24cbc5cb1871228634a93d88d4b1ab47b0440f8b920846207821118221f84108903318210cd61088c11081e167c1dd9386842322846098211081e1f6c498876707761f2c95082ff06da4e0c19a421196162e644508c1316922c846068211181e40dc3a38ae284232c846068bed0d621a4c5858b9916920e8c4508c13081e266c4cb821128be302c3528ae296432284a288c129617103c4508c13153b1f6c83b4a9ba0e64b22533c72f0e9e50aa450c5cb17d9149617e85f8881f302445087dd14ce1f44207851f0a4a51447ec94a894cf299c60448a198122284533c5b7182522864508b4918223024a288c0d077e2e643a3882115c623bc81b88a7181e2fb46fa863b0c7a495c60548a19142304c533837f2396249c9d9893094cf22846099503181e22846098c0923ca14941dd8c1118122fec2c68c8d24da302a450c5b718111ed6257872a8dff1f942a5854d1f7d18961b68e8a86431a6c3d7416f8e1a189419082f305ea134437f849721ce26b4561813f02de1e060c48d108dff1c3419085ff09a315142a4897086430c8424c849715860f82190c5ff0e1a17942a2832120de02a41f080bd15850c86386853d00f6151437f85e5205247dc2ca85230c4a15f459086fd0c761eac2688a5315820f841ae83211141134626887b50f0222862e18ccd14cd1ed658b87b511ce226c25088a122062f4a450cd6916751e063a787808c4b436c174837306ea26b485786250dfa49c42ff47b98e5e4b12386d4c90b2a372237fd4e506de25c2312c2e9215e0ee411182c68aaf3a1464b455587b647f41f04551a1fa259203dc6ff05fa179c2aa855706ee4034a6485510a8e15f42ca87b90c4a01ec64385bd18f501ee2be86ff05fa179c2a385510aaa155ca648377201a16543dc862500f62f242de8bd280f715f437f82fd0bce15442aa855729920ddc80685950f72151c312870d0d2616542f394c90afa01ec59d88a100862b4a450c1730e6a1a4c1d5801d11422d4203dc7610aae15542a385e70e960bfca72902500f6062487c470d97c62b6c6498c2f19a61a640b98043153a39aa312cfbb29f2172431285c3177d189639a943d11ce403c2e484a10d5e1a4c1d7840b20fa170c3868a9b16163bb4312801d16d940364c7900c876b263c1da4e6b957618945c74235846a3cd2715c71d06a528468c38a109ba337447354dc9a472372486e46ff96f6155c2aa85e50fc625c437f878d0fc60f826e4c5c3247135a60b9838e96f71f8c1bb86bf15ba45ba59dcb7f1c562c7a533cbcf19ae2dec6e48b1a94a72cec53383a314a534be9c59135219d333634d869914ed19ee2e28c528ad32ed457f8e2b16c114c60b983ab11410bf617e87db29920bf62cf85950cf60bf4a7f8cd885fb19ec2ca82fd28d214c417e867b0b2a16743f3857d09ae15a42e58ccd075e2e9a2b4c57d09ae50f4473900f0b9223b4446901f23ee4284136826f02ea00cc66683b116161db42b4899527693336a1e88e7201e23ac2e58c548a6319ec2ca853128d20bf2298c2fd0cf616542ce857d0a62333426b85cb1a5e0ea40df81b3038a23cc75894cb1d0d34bea1e88e7201e23ac62a4ccd8d26333439a943d11de229c1bb86bf0c7651acaa64ccd976a48148188b610e8e2bfa298c2fd0cf616542ce87b909ae15f4a1e88ef114e1a4c35785ff08fe1b6416783b307b90bf633d85950b3a15f460e8c87140228146698699289a23bc453910d17a635a43f38cd705fa328c3b68531199a316484893d90c76495c58f8e4305a22dfc9b68aaa8a635134476888d11de22bc39a86990c061ab43a8863d127632344ec93a9258208b42978531091a129c697931285fb513447384a111da2234430916327a64eec31d86430c7a333492b8b1f0756390c17e92849ad3165433d910d17a6334c60e857d220a335c2ff847f1ad227645bf8ccd0e8e2c7c1dc900520aa23ca886c67b0b3a16546438c1d289a23bc4538cd3203e40e458f8aab2217216462c51058ec20ddc620c73d0f251ee61d987b88cf7170c2cf94d50cf6167462091052a0119ee2cf94d50b3a5404620950b1d09010e0b9873505f60e8c3da804311ce19eca294e158d6638526b4d4d705fe0db4495946d1ad20ee410392e8a20b4f5c881c5c1176531062e08c40a203170457e50ff895e501a461d42f118543f68b28a46a1f70bc41f04df18b9237c286ec5cb21b943e69c18d10962f1a6c34c8a80944b096489145698ad24dec5128b1916362c5c83e93a912760ea41ae820d0eda441287ac72f0e6a325a37ac6850d161bd2878d26d1fed43b608891712576050a875d17126794396a76926ea1c706cc84e50dd8b92310a86dc2e92019436622886930f3650f44fb91b511dd3de67bc8e838ea21ab49cd4dc59d0606c40d68dc49ce7495c5d549a789a250f231ac68908b2269c31a4e718832269a735ce731cd606b473850d7a1064f62756cbb309062e826f8c5cb18911dde3a787769ba306cc7354dcd9ba206fc0d981c71b9937466e88df11d5937460d381b11ba13da638e8f689cd30e8c7344f718d7a) (ReplayFast.packedGroup 6 0x2dc6ea84690312389a40fc325063637ac0398023041601446f9804f1b960a34009822b01c6207c4168db4903f013c6e581c900a6386c1fe8e17084a43a426c84cd0316389a1fec0531c36013c6e5802500ea18442028e2909863f9a18dc04f1b9605240298e1b00a237cc0388073007208a41fe8e17103e21d46da89ef063609cc40b8fcf120a388243ac04f1b9620b60c38c0c903f0ff470b80511be608a401c8325009e372c0a480531c36015c6b2895d04fe27bc6da943709de130c4ef84eb1c4e389428385dd10e90ff60288df3045200e40278dcb0292014c70d8057084a0ff46b2895d04fe238c3fb89ef08d2437c6da8e2725ea06246ea43fd87fa2c846da43fd80a237cc0278dcb00e201bc039807510590c960288df3009e372c038806f00e601d440f8db5064a2574071801307fa37ac416c9ef04e6358a1fec01f1e490c96188804f1b96207c6da8041102e21ac01b8149027638040298e1b00a237cc038806f00e601d47da8e29105a37ac1928b630c22385c1f191d910120ff459f8e211ac611946b24b6380a6386c212894f8c22385a416c311009e372c40f8db50082205c4168051261a37ca40fc311009e372c0a4813b1c02014c70d80511be6009403a832b026a37ac40f8b211aca09fc4a78425080a385a590c04f0392295a40fc1c912ba061c590413b809e372c5df881f02762d8c6da413b809e372c09d818d030e30346f349df884a10a470b84eb1c49207e1ae802300e60c444ef8deb0416207c1468e07062e36d4525c18d07c1207e09d8c091b6904ee6b28bbf009e372c0a58a4b1bce06047038dd5020e04ec40f90df114606dc00983c91c21292e0278a4a981b06846ea4c09862e381a5dfc04f1b96014c2848e1a96c7483c8e24953844e2d8c1158e010026112407d895296c710a46f3814f1ace00d402b822d0fee20ac5b184cb1c2e18446f5831926192d8e02b8d671bce053c01a87f7106642d440b933f1bd618444048e16967f130c26584cd1c4a389c0b6878d0bca4d8218dc31b008107de13f831b03ed2cee21981590ff128fe0cd84f10329004e59d8ee900263a3c51f81b91d7928fe59d8ee900263a3c0e18eb71bfd287e18b9367143d23de1a28f388fc7059c9c1810920ce416428591de883f10fc803862f083d1ede06a9312802728fc7c480f9177e39440ae87b70222060c75b81851b0e37fc7c680d50fc6108c223844108763e2c7c094bd1f06054c00947e39eea361c027808b1586089c7b283d902a21f8c18b83491092212c94281291e962004922801109920b8c10a8f8b0492490c47b47b7947e3e245df8e510f6e054c0a88f8b1eca111c5b147b7977e394475e8103147e3e243db8f6516c6111c59f4b63947e3e2407c804f15852cfe728844108763e04a5e8f8310333a7409247b79d7a28fc7c48c09103221443db844708923e2c9a58f8e8f6f3af4604881110e228fc7c480f902ba013c5b18d3301161edc7c08c0d167e14042878f83081a11ec9448dfe981b05740278a3f1f1203e40458ebd181220644288bbf181a39423dbc15d009e28fc7c480f901163af4604881910a22efc72887b7181b3e2c510934b1e4e09247c74c0b8ebe31023dbc15d009e28fc7c480f90116089c75e8c09103221445df8e5116c634cc59f8c0b0ac61dbc3db836a981714446999251068a371a59fd25d167e1cfc9914c09977e394449b8f74947f30245df8e51039222b47b28f75147e3af449b881910a21f8a604cdc7147f060c6c38bbf1ca23adc0c28dff1f1a3dd41098805109a28fc7b287e382a21f8a51fceb7067e28fa3f1c35d062e0f643f1836297ff02a40648d9c977f06045df83b903a62ffc0678dfe97ff06f475e4bed81aa00d488a8212977f0f640c08ebd067e06fc7be4bb7889234225ccc4af23492d8e0eb8b6296db48f41094b639dd22cee59d81ad1d1d2cee0d881a7036637fc75e8f7d0392155619f85548fc70d2474047b7862e3dd238cc10927060d0c19d8719297d1afe7628e8d1d8a3822343c4e703350c3e187817522c119962c887b683a3151c3f181d10d7d194e1c0813f20c1074659d86630cca151c3f186531c3207442ff813f1359194e3318b3b0cca1d7c2a387e30d0e1e4c5b184b903a22cec33286530a8e1f8c2ff89ad248e449a5b1c75f0a8e1cac5a4c33b0a352cee2a383b69643013c26c4b0b8d920ce2580c44b2956022a548d1df05fe32a2535c0a502fd29767e285d91df928ae67285290181154e2a9854f12e1266e1d183a51475265e52e91e515292296056810503f920f641e8a2b074e0e8c535483d97a22aa41d08b7c85031a6c190883d050112b63a589c923ed0ede027912e872f07f40828d8483fb265c64884ad176e0e5c0fe8b21152107f664783b703fa2d8a1dbc4ad176e265c64883b7274e416a0fec4ad176e2c2c0be8997192231f41d3899b160209549b7902111de229c4528c8b16761f546a781fc914b265c4524b3b815a12b45db899719220edc4cd8b0126de0b44846926d19112c862569039176d2c2e25690a1176d266e256901f176d1f76a558249031a0a4a256c4ad16c6266c64885c90b861f72571d38323e5266e3b384ad16c60eec1c4d00325420e2449548a5a8a232423eecc7521aa31f2256c8a5299212b43ee9371191d1f763ee88a5932e32423eec7d90faa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2de00d89828117006c4bd4075803625da039c01b12e501c600d897080df006c1ce4053803612ca019c01b0065014600d808a809f006c1c0404d8bba176c6ef403f8bae5452011cfd50bb23c0a010d2bd21dd007e0d68ddc80370084027801b009a007c0eb8a470be20eda010d527003601bc03a849f00421fa400f40218042008a012c59507f90086a288020804701cc00f801b0be60edc4f98053009e008c28185051d3d008e02680b7003e006c02785f303863a9a010c01b00de01d424f401fa192006e3ab80710036014c010801f00460094026896317b1006e3ab804d009e291c3ab801b007e16bc230804d016e01440278185031e06446d988c5078a0f247408de9002625642fb804d016e036c02889bd1252123c15387fb1afd17de0638485126516be230804d009e01cc0c283b91b6501ce026804f148d00fe3ab804f009a075c523401b80e21d5c00d89c7009a02dc62f89c300a2013c03980750f9a1dc41dd89290cce272c31e803e80371d5c038801b00a6013405b83bb080914262c8893a80370ea400d8023009e347418386788037317c029804d00e601d43e685090ede199c00d893d127218f405b8ff51ffa11dc494401b80e6317c03a85090ede199c02685af003602dc15587ec8b5f0eac4be45098f9a317c02780730a121dc44a14509875625fc62f804f00e61dc200dcc5f003618f44e1401b87520144026801a880b3f5c23b8fd080e31d5c029804d12c601c43e989d3080a16bc4de44058fa6274c0e8952680e3013402989630a12206403894952a46274a038c053009a258c4d789cb00e2009403a89b30abe149c2ff85f7132610147fc81911bdd2066284859d29d11426029804d12c626f428485b113664abc40f89d28a13272c0388053009e01d44d7856329ea14647538ff10a1226ca3f6c04d016e014c0288f5908ee3d6a3f0c59103f91d5e3ab87db0eae1f8446387ed077e25d23f6c04f009a34444de8021003e0e140bf8c230b6226ca3f0c7570fc216d44fc8c230b8e27aa3f0c75700e2014c02780750b4e16e44f58765076e4c643ea85628eaf1fb43f088190eae20b42d38a1a905b20643f085bf0ead1fb63f08819105a1d5c029804d10d221ac1db87ed0bce27a42c385bf13c521ae2df89f290d31f8440c85b90ead20b63ab85bf147120663f088191472172c3ab48198fc2014c027881910d220b463389d4905b0edc3ab853d105a281c2d989f890d31f843ab95270b8e27ca40cc7e10eae206443485b3140d21a62e684c300e201d443483b711a6158a434c5b30b5a27ca40cc7e10eae20646c48a1b13f2234c2e289ea90331f843ab88192a42281a40cc053009a16544f485910b9626aa3abc021003e008c01289d3139e20644de8869136e1d5c3f48bd88eaf21ac4d987570b2a1abc43a89af23ca4cb44a8817d0cd225d243ac86b0b2a01c403a84c303ae1f9c9e3486b8b2a013402783b70bea14f44c989af0b22370a434c05313a6014402787e9138e1a4c2dd89b3268a0edc4e585230a7a1d3c4d785870f72323431d8637138520664e985cd103226bc40fc81f105b165c23048199032130c2e6807100ea0edc2b188d3103f16a44db45af8b5e16a44d988d3136d20662d789b28fc31f843e888ba8fdb14f41db46a1896e1e9c2a0873f19821a8473c89c10b2e3ad23e3c6b1291d1e362fd818117311b060cd86c1033d1d162858f288daf172c2e08cd88d7f1d3c95a88ea88d31d2c4d2872a87fb15dc2ba86890e421f1a1f1c3e329922e4a1fdc49b12990f8e1f180ad20e242921f1c5b516b50e5e28c8e19095e51d48b9434b869a23dc9c1433782aa038c3a24325837e06e4749431b9de2069c75f426b846e08ec36b421f8a164eca105c76d217a088c80286c9043e09ac20c876913a2050490141f78e9200cc20090928277428c1cb40b79c0e02dc6f381f7030604ec700804f078a36ca0fbc0b71bce014c70d80511be6013c6e5802300e6015c6b2803503ee06040c78dd51c4e3ccc083820b1c2e10941f18469063650dc26183fb10ca21a43f6880503ba02d49278dea8637359405b8de703ee063c713820b1c2e11a40c08dd51e6604ec70080511be60c4419583371bd5082e0fb802500ea082c09a84048417013c6e580b71bce07dc0c08dd51aca04ec70080531c3601446f98057286e277c2758e25029a0f3c009827d13e107de6b280b71bce04ec70080511be6013c6e58db5041637ac0fb83fd01be0c920fbcd65016e379c09d8e0103ee0c4418d827d064b0f3c009431b80a6386c70b804f1b9635940208817100e21ac35f937f1c4a132c404420b84fe27ba0fbce17009e372c0a38101016e379c09d8e0100a6386c011807300ea07dc6f5820b1032130c26684cb1c4e38941a5878d1f0902de0298e1b00a237cc011807303920c9418d8deb041609cc40f8d6512ba20b46da819f07fa385c1f18875045e08ac05b8e2900261194710895320c61794712487580a6386c70b842504e6013c6e5814902763804038807500ae238c93a84650986132c7108e25167e17947c2856287fb01446f986111c5208bc1fe482d806a01cc011820b04e6013c6e5814900a6386c0288df300ae50dc261882d1c2e184427784eb1c52389c712822f0a0e3fb2416c0531c3650dc4ef84c3006a015c1f18809106621a43fb880520ba) (ReplayFast.packedGroup 6 0x490c6a093f10a02181430180b1084a1b0a0a4c1490986024c68383271a7e02c4432886f103614344388d0f020e4fc2286c05524750c9e67c86070c0613a426d92411a6a08ec0a7c21525c234920a4c4c30126341c02a8cf9106a20e4409882b106621ec0588d3f09d2136c9208d35024e347c3088d4b020e4fc40a2d23b1a1d041e30286030a02143c6a0842b082102c60b0860507fe425c40484230862350c6a08d4b0be603e498b850f0ff64972049c0b1012634d40b08cf9044e08dc116823b046634a46928d4b1a3e20641a3834f020e18442258f2b1a8634fc0288d2109ba142c079902d1a02243467d85cd199e3502058c10919f2181c30180b120ce130c2758d3f020e349410a8835106620249218d40820f0d1c1a7951a816333e409a87e2812733e438c405599f2181c301806700aa34540a7815702aa05246838d451a6a342c19d83410686546c69288290c0e02c202ac06100ce181c30180551a8a054c0a681591a0e342c69a818102120cec1a083431a1e349410a883521be024a058c31106560512049ccf9031e06346a38cfb012202c499284671a7e350c2708f47064d015602e805500ce181c30286030126342c0a38d070a1a349410a88350302041a286c0931a16052c69a81471a0e0cf469e8181036e343a083cd0f020e0054048818d19f505160fa8d1e8127017402a80670c0e1814301850d1a02051407f81110212343c683809302a2005469a883506820854692414580d2019c0a28cf90c0e181430192cd24864164280850b1a82477c2088879106e08544aa450d80d2019c0a28cf90c0a180c075850d259a490c82c85010a1635048ef841110f220dc4a289559a4a0d041a38d352a36054468349458c0e180c10a49439d26070c70147d18d2a435ca26478d8a523f4a3c1c5470a49177e6b78d65035235d22c9c5930f1a417a10cc7e902dd010e2c3804283d308640f4404d809a38742ef8de08abb170c2db8cbe877b09bc0bc855c86070ef43e8878306062f1c2d68bb08fa30ef4a6e87cd0fa22f6a1ded4dd12860ef41818bc0877b1f343ec858f128625542458303077a40dc5e289d9128925564a183031785254e46b8bcc803712dc7ca801a92a316e45e54945a4da2eaa4a1d4dd0b62171c5d449418e6e1cbc8f283e29273153c0284933926624e456c85b515a924e649c865915bd24f62ce909a9273172c56a493395ae171c56a49018d2a122c492486983fe288c9c8821920291d0e2648e3a8b3f1c5c6c04599a3b61d0c2cc89550b3e36ba342c29306b2060c2bc45698b5622921fdc2ff0e964e0c99e8343209d088611085ae866b15a46038685066a25142b48c070fb60fea3c1c7d10f991a162e38bea8b370db495083510eda4e0a205c7550cd10b4e1d7840a841f1d541d6943111fa229c457869312221cbc31e8e8327d6423435f8917041e0b4c21489fa87cf30041f38c070ad3172c5f544d7839e127a1f3c3e7292a0feea8281fc87cf2feca2885c9180d0e2686a825c84db0e9412b828084bb097464294fb190e0f9ca288c8107f6097464294fb190e514464083e712661a4c3b383bb04da135c1c4856889af07f4a288c8109ae50f447788a71906240449c43e7a9f62f7c643425d92aa09740fe83e70b6e321a1f3d1db0b4609761368bb50b3e2f7c643825d06431fa42f3426d84da0c842cf8a36864309b43c1859a84db40e4642901f15fe2a3c12a88691906135c1908c810d660b443128b61074e411c1408f610c7607ac63f91f7214241cc3b5868504de09b40ba86330c360f9c0194625a03e1d2c3d491f721420ecc256836f04da43ac3124321990a2a3c4348c8309ae407c3d48321074e2d843a590a1076612b41b790eb13d90c8619088e7201e407c57f94512ab2321a434c93d127625e4434493d990a32041fd893b8fce0e623d5cae312610fee43487d503fa1eac3678bfd0b460fea49ccdf5186d24ce3d58c04920318ec31e925718fd097612e83b9190a535c5b083a3075e3eca12ecc8515fe0eb4499893916c247bc862890104ba172464181d118e524e66428aff126624e450994f1151d24e63f4893394263204547869312224db45b04869990e1e0e2db81fc8dff12cc37d462f822200ca2f7c77d087e1e0c317851322810e661cc8eef23ea057445e8377076640e40e9901f07b2332476b4399a3ea3bbc1bb83b3060e0e649f886ff10d21e5a2f5c1611031179e2f585ef0bce1492496c401006524a628f8e74923309647344469821a500200dc01b08d1082e00d820a922b006c58046538036194a2a9c01b0aa507de00d81f6895b006c2564525803614920b7c01b02dd1bfe00d86fe876b006c1da44d18036134217ec01b05f901ee00d807a920b006c4d1485d8036217247bc01b1e15238e00d8e528cbb006c32e48d38036414a463c01b158522ee00d8e548d57006c3554875803624b2435c01b1ed521a600d8914905b006c4b0481f80364fca1cfc01b073d206600d89568247006c09140178036005a3fdc01b13c90e2e00d838a897b006c25e47ed803627823b8c01b13b91d5e00d89da8cf3006c4e845ff803624622fbc01b1399176e00d89c88bb3006c4e245af803626d2282c01b136112ce00d89ac893f006c90044618036267a1fec01b1281029e00d80a6876f006c804439d803626521c0c01b131d)) (q (ReplayFast.packedGroup 6 0x20d441980591a0e024c69f842f00c5024e69a80031a4a08b43038603042a20d441580591a0e024c68f80151a8a20e444c80970c22352a049c607063207d202cc0151a8a34d430386030006349411682151072226404b8d4b1002208c41a90df02b6002469f844500b2419c2778d47012634540c0818d1a1e33ec01a809d049a092469492a91a3d02763038603000634941168215106e012400a8d4500a226a40698b3b1a85024e02a85dd2896073469480d3011709341db40598c22283a004c6070c06000c6928215106a20cc4008049002a351402a8605007610bc3f783ff098e351c0c781931a2a037467d4003802a351467c860506820d1c1a78d3500b2130c045815b09c234fc21783ff10da219c04b8d4b0006183c39584af2679000e00a8d45068234d402c84c30c0a0d1c1a78cf90116138469f842f07fe21b443380971a96056c1a48d3d1a3e08cc00181b31a29000e02a818f031a351c67d80090006034c5db8d42811701641a08d35069e0d1c00a8d451a0e022c42588b1012634fc04b8d4b0c2249bc68f40978c061dcc11d84370c8d024e00a8341068e0d3c02c91f1011621cc68384c31a6a351467c86050c060fd421783ff10da21bc417881b024e347c6db87490f3224346a085030821022e68384c31a6a351467c8605102620ac41981271a3e077c3a4872b00a6022c5168d3e811712bc6838d4509be351c90e8d0f27e202640cf4059868234d400a8d4500aa180c02c8d4b0ee608ec21b92de80c7181426583fe80b30d0469a834f068e33e43038059020e0d3c1a38cf90e36024c04e808b1a52016412183411a6a00546a28055009610a404b8d4301ce018c69f8611141e347c83380391a0e0c641f74097889226a468a80e300c60fac69f4093811634a402c8243068234d400a8d4500aa181430185010a2635040258429082221e44388851208a0c448338d07006e28349aa8d151a8611244d4408b8126050409f80a71a8603c428984b91a82022c06d80e11a02025c67d40f1812601641a08d35069e0d1c67c8607194a03c4395409380b20d0469a834f068e33e43038093020f1cac8ef80f18c1e419c68f8d07063243940fa4093869e0d1c67c871b0126022c04ecd41087e242a049c34f19f2024c6a180e51a723452049c243089226a468a80dd01ae33ec68082bb25dd022e00a8d450852012c02c83411a6a015430380631a7e18445078d1f20ce00e468387f706323dea031c0151a8a10a402580550c0a180c01d930300da213c43d886f08220ffc29384cb06ce341c188906680b3090c1a08d35069e0d241a380151a8a33e4031806b0d8608cc11b81151a3e34a40ef8611057a34fc0458059121a02746a088d5158a056c30580930106196c17b82b70d1e12f422d40598e3600546a2805519f2181430185010a2a04fc6a080a70822350c438805924ca11d42ea88870996351c24a88a51a0e063c058c6cf05f9022e1a08d350466347c3618cf9046e34a43088d3f03be0af438d8063069234f41a78347002a35143c985ef1a8202c4144808b037e343a058c24311aa056c32f8092813b0a242ff83f081271814053831d00a2350c68080f701e611dc68a8cfb0bc21194078401582c2024c04e8015016234941a08d3523e21b0c11d8233046e1c6c2858d4b1a3e34a42258d0925b6077c308855f05c2182c30b90988163005404e8cf9045a08a411780b11a6a347c6a5876d0a160cec3ef40b1845a08bc69a93771a95005608380150c0e180c0588d25042a2004024809d01264c6c68a8d07006e058402a93b3005e06641968d3f023e350c072842d0fdd047e2239248820f005430386030162349410a883910f6024c30285010a1e35040e584131a8611ec680922f268e065200ac6070c0602c46928215107221ec30280150a02143c0838d411a96072c209844b1a8611ec2f992891a01005630386030162349410a88351026012404e80931a0e00dc30293f11a1e040c00a809119f606449d98d470a1a00bc26693c51a7d02c604e80931a0e0d041a3834f1a6a052468a80b1023e110c69885f51a9d047e69f93f119f2047c38d8d38823f343c08f85e91a8e15d4266856704b9047e02a8cf90c06147c698876f0efe108c1b48d4b10ee213a058c1491a2a0d0469a834f068e024c683803700aa33e430386050c061404285850f0e563504025814f1a7e1094208887310f220cc42880b1099a351c0c2819106c6343c67d811f012200520a7c443029e18346a5414f806e0584083814f10f2034c428805124de08f468f414f8a1e35040258055020e10ac8d741498692053a04eccf90292345404e84e909b64cec0a7c1b31a7902760a48d150986024c68386070c0634fc0a783411a4a0c9c04e414f9a6a1d240a7409d842a20d44098833013a20246878d410a1e4c6a0a7cd3f043e1b0c261809319f2181c30184fd029e058402a8605106a200441988491012425c1ff83691a82350c218876f0a1e17948348d4a8d8733e4116823b046634946a58d1f068e0d3c3ef421f822a087a193c22b046334a41e88d4e8293130c0498d0700aa33e430381491a96048c694832710de02c469f84e909b618449208d1f046234d418c81f529da4112193c1491a96130c0498d0719f2206c418850d1a1e4fc428583271a7e13a430892411a3e049c69a43278222) (ReplayFast.packedGroup 6 0x36a078c09d1f92011474b85071f7a14040f981ae809707240228e9704d206840d58ec31f66012c8af409d813a049a071c22b046e3d4c19e8f98813b075c02cc0f101c63f140228e9703e63974080814700b202740dc92d30306381c6c88b6d03e906e604e8059008a06e204ec0451d2e3b0c04e81a11df9087e9778194813b3b0c02c80451d2e06d49088e0680b303c40718fc5008a3a5c0f98e5d0202051c023821f013a3b0c0da81b71c0e3ecc1e483c50586004c7cc8e8101ce1ff409281290846016440b409d843e060c6c881851f96011474b81f31cba04040a380f101c63f145b6809c843f03c40718fc5008a09a40228e9703e6397477e80e5053e04040a38047024a205c40981ab108620947d981cd057e0b0c0098f53045652b424782da82070a740bf40f1808a3a5c07881028373457c13440f182d6130c0f98e5d01663f2c2668fb9088634c42b1844302d60114a0d80eb00a2013c6b840b3808a3a5c0c281b880b3011474b81f31cba051c01b80471f3241b402c801301ce08dc85a80b3086a03c47dc40e3888e087c761804501c63a5a10fd37f268e509a10bc2351f99012e43f82c30096004a109c0451d2e06e60dc8ec283e7049c0f9804503723a5a0f9c1811d85038e0da80e28397060c761414da68e05320a9d17b1f7105360d08ec2824f011474b8103835a3bf2070c1271df901262fd82fd0b2a37243b387d6808b011477e94270366069c7d985551d8501160228fc9039601247e285d502060604070847508f23ef4703851301d64844051857b0f9a52e4a1440e18206060476180451f9201247e284330baa063c0c68fcb1b22119c070888926ad040e0eb80451f9239740a980491f8a10cc2ea81cb0a0214e444890df02063b0c0c18eb7030a364470382131f95040e7e48e5d02a614047e284330baa14e444890df02e2040c0f990430322130ca128d891b22302c3af80e1079e4bcc17192ad0c26408a024c2171d86087c0c78e5d020601147e481530322364407c814d10ba0f3c1a088c71f9a004c7a984230882037c11c8049284a1ff20a6c0451f92087c0ae818f1cba054c0c88c791b22085c76180f9039614047cc814d14423cd411489a9084611242208fcd284a18c2114cf991f9208f412282491ea6004c7e694470092037c21b90b8843f087c10b81d7039601147e48fcb03e6173c83392051149087e10b81d7039601147e4821f1f96417c2e794c92851087e0c780f90396075c6bc849c83e739747618fc903e63f2a10bc1d7039601147e481811cba06147e585cf09922e640fe41f382e2417c2b3811d09922e6412e404b84563d4a022c1d7039601140c194c90322417c6d7404583e639740e5850f1f7a012c2858d511b2200d40228fcb042e3b0c10f8fc5088e26a41b982271f3205445108f35048a092400983d91f9a037c99d842b20ca13943b78f90843f085c7618d910122072c2878fbd0a0211d410f8fb9081a202c9ac421f82ba072c285850f1f7a36440228fcb03e63974213804b1aa2138c3b7821f0f12490210fc0e1006a3e64083911e842f01140fac1851f9501166c881f30afa06740f98e5d0396143c7de850b0a2205746a88eb71c0e11ec0e38fb3067e0d141a4933b07923e647a980131d0205441538045084610ac2128fcd1f721e14928856283e735441a581811f6606fc76141cb82ba050c9f88ec3004e4d040de8e06835f45eca12414fa7063294833414d844e08ec02884491f9905261e78f74828b3ee4a128a18820f3e6411981071e69049e06e80d7299a364208fc14d0a0e3ee47e6842b006a011c08f8f75101214dc432886f10e2346431086230c7e3d4c036930701aa381a08fc42b006a037c11c87f71066202208ac2fd0bf5041e7cc823b01e318447e640e3a512381a06dcfcb030a3b0a04eceb71c0d025e599923a81270deca5382a280e7437c45840638212490a02cc24500e5015622385f31a61000e0018d0b00aa070c680405580aa345402c8eb71a1d01660018d0b036e34f41e68d4e80ab000c0d68d0a802b156c3af8562801303d402840038006349402c815f067e34f40048d3f002a089c117822b1a9634a41db80f701da025c68a401580c6341c01b80091a7e01640018d25009200546a280550c0e180c10a8801106e024c123809d1a52038c6a1843324ee1fe467d80db245e3402071c44101f601da04ec0590126091c30386030006349410a880100c6341c01b80091a7e0cfc69e8049002a351402a93551a8611044d480771a2a03bc04bc1af1a01024e30386030006349410a88351056002469f805902be00546a28d1f03e609cc0498433086e350c6a580a7049e34a47e7827b19f5024e30386030006349410a88351056347c0f9805900c620e444c88371a0e00dc0048d3f02be012402a87f901a6207c6a5864505ae08c2031c0091a7e01641a1833b0006349467c86070c060424270906724e60c4468f82292469002602c833f1a7a057c0018d25002a351430386050c0610bc0318d0702120024114822f0456347c6a58d2924e6130c1ff886d10ca20dc43882170556340418e843f1a823d0c2084063802a35142178059067e34f40018d2500aa181c30184cb00c621b443788371036085410b822b053e0aac6948d0101da45940a240598006349400a8d450c0e180c69a822d042a))) (q (q (ReplayFast.packedGroup 6 0xba403a81d107a20f2c28f81f51149008e01185d10ba63bfa0fac6551e9a1f8c32541d182ce0bcc40c81a5039601d402281d083e73d343f141d19afa22920d2c1cb02ce0bcc17a813300ea139c85881a50f461f8c5c8900a834b059c0388075039642c4273818908960bcc40c80450b461e9c3f181d1079606920e8c4b703123d7c2bd41cb808a13449c1878105e6059c40c81b9808a434a0dac5430a7e01c201fc03f16ce3c020d7c2fd0c0105a62028e1082bb075c22184eb0302063c698905f09d6063c725873b180a369a0a9c0e701be368a0a6c7eb008d01360268de2829317942f682fc828f4e0c8ff8194828b17242e58aee827b0e8c023412786ee02d203ac7d300e9006e3d3801a82471db454840f18e9203c2070c23d01c1043e0e88782820f075c6d440f78cee11ca05ac0b507b103ae0ac813c81c71cfc41640758fca0bcc17a837701c601d407588e30e3a1e5c3fd86630ca60ae41bc4075808a0bd41798c4d00ea2dea071c3770fca02d61ed804587aa53241e780b50792167c6f280f7039e014402280e3020e06040c28a28820f0f241ea80b5020e03dc091410787aa0f241e780b5020e0d42022c127016a37941e483cf023e167c1ea804503ae051c0c287bb021e0b7c0a2410f87aa0f241e78045016a379408f8127021e051c0c2814d03ae167c3dd811f180a05243258b310a3e229464c858b024a3f6a0a4c22106a1051e1a880f71b660aec067410f824e073c1e483cf016a37941a8871f0b3e0f540c08137021e041c9c74127879202d41e7835107aa47cc82b892b03021dac08389be8247033c6d9411f861a407c76840f1880619743ac40b5816a0f3c0eb80f0816b05240eb83cf016a03c649392cd21aa36ba05ac15d016e0bc417582df016a03c41ea80450246049c1e783c9059e047c2db857d028e054c5ca858f16a1054e0a98ec91f360e8c18b831502e6397c79b8cd90212419c070887520b20c241a94153835e054a0a3cbe90b1e2e8208fc273028e06d40a98adb035e2fa434988d911de229c3e38bb2816b03c40eb83d5008a048c09383cf0792047c559827305be0bc405a8169036b04940a3cf9b1fba3b240c781911cbe366449b831728ba205c403905c823f03dc0eb83cf07aa1d2c49391e512564b34452824501d7238ca6140b5879e075c1ea8123024e03c40ae83c905be0bac17880b516522f740b483ab0e96249c8f282ff1aae416496688a506a61d14a6140b582ba02dc16f82730afa075c07b83d5024e0f3c1e4811f031a4e0c05a813521aa301205ac5010846419c092853f22563e6c7648d991fb602b404881590a7203ac44880a70116437c23180b4823f0b7c1e783c907aa06741468125023d03c60eb815d07aa01140918127079e0f240c0818523e6051c16f82eb05e202dc078814c82d32ca46768b8919ce1d1c5ee414d9fba06d40b440f182ba45c40888eb7030603c40ae8185030645c49f8814d03be429c9e6903c829b03dc0c281830302089420b814d0a7e038427b803d011618ca0a6c1850b5e3012078c423030a060402280d506a61ca418480f1145222940a681b5180a32641fe85ff093604948948f20836b399c18b8fa4835f0eac1d18b36829b05340b4c12502a72cac5a2414d80ae397c7cd8f571b32384401b8151045a1eda0a4c3d5008a048c0938ac107aa01140eb85b71565051e1ea80450246049c0eb818123e605167ae8ab2824f057407b83cf07920c34850901f271a0c1c9f8917106a608fc76b945b0caa0892092c3af076224ca091c3d52065047e72f8f9b1e6e28847644107857636ca080cad3166e0e9c52640f19ed21c7439181230f2103ae7cd8fdb0ee63f7a071c71b0e4a1ca439084af1a720d52070c9bf03be100c3278e3881b7390451940d58e2e38aa059c1c7037e373a051c3251d820714737409d838a071c6df40978776400a046c44b1a11011e02380e1008b011c0228e97011a381c06a81b503963642046ceb70425011e0238e07008a5062023c04b0b9a02747e48047084610cc9448fc4808f012c04e80971f7a028c7e2913b01d602747e480451d2e141c0f98e5d26824844917802b011a36440a280b3008e089c083816900a1011e0808147008e3d12059c29f008a3a5c0f98e5d0202051c01b8047088a3f345048f75079e041c7f540a3813a3f240228e970b9a07cc91792891b2211042249425023d025e025809d008a3a5c04b8efd029a44ea04bc04b0b9a03ac9178eb72682028c6c892111d8602844ff80451d2e07cc72e8101028e011c6a88fc5012e2c2c347935d0986182430982170ff9025e04e80451d2e07cc72e81471f7250942328096809702747e480f11f7a10a40f98e5d0096011474b8147006e02cc77e81a11d8609a40d58fb323fa004c0718ee6816702747e481f31cba012c06d84c901663f2a078c09d03e6012c06d8f552849036e0228e9703e639740808147024a204440e91c4809702747e480451d2e07cc72e8101028e011c28085071f7a03c4092881700964c0c0a9404b808a3a5c0f98e5d0202051c0788125103621f404e8fc90a0e3ef42808d5100d614ec3b7804b1dfa036c7cc9447046e08b421f8f751ea6412420f8c95056a431a06dc22701b63f3411c814881b705a40228e9703e63974080814710ba10fc7e28d53093e381c6c881b516da) (ReplayFast.packedGroup 6 0x43465d414d821a05322f2c10d21c1040608681008baf043451545d5821a44c22e9c10d147917460868c988b9f0434a2745a3821a3bea2ccc10d1565162e0868b688aff04342bf4331821a0cc20e5c10d039516160868dec8af7043472741e7821a079a2bcc10d14a115ae0868ac08acf04349484563821a25a22afc10d12d9157608687ea8ab704345134555821a2c7229dc10d15a114e60868b108a6f04345d84525821a312a28ac10d16b914360868abc8a0f04346184503821a31b227ec10d196d13be0868be489d3043467244e7821a330a271c10d142913860868bc689bf04344c244dd821a260226dc10d19a913360868bd08997043465044c7821a332a25fc10d170d12f60868cec89730434655449f821a33ba24ec10d19ed12560868c2489230434630448f821a319223dc10d15f511e60868b3688ef04345f44475821a32ca239c10d18d111c60868b2e88cf04346384465821a30d222dc10d19e911660868be088ab043462b4441821a336221bc10d19a110d60868b7c8863043452f442d821a2e2a213c10d17ed107e0868c2c882f04345744413821a306a206c10d169d10160868c2887ff043453f43fb821a2aa21f8c10d15410fbe0868a8a87d7043455b43e5821a2a5a1edc10d187d0cee06f90f6858304345cf42bb82f621d2112cef30bc23eaa040c0ed24da34346e68dd120060f046dd82c1019e03440ca808100fe00a4112859b29a204220d3c1a7036606fc75541a79de6069c760408b828212dc2bd8741011503b66e6922f1a1a374407682bb07ae057c1b6833b0213065451f814702120cf409b42bb85d223d2076c3db07ca37349178dd101da42dc16f82e5057600a4013819b032a056c9c1859b20b228d409b84e7095e13bc28b896b26a50f6e0868dcd245e0f6a1f2c10d1b9a48bc47a83db87ba3bec2f3819a87b348bc16080a887ab5144626430986124fba1e7ced3037a389a1dbc10d076d0a2636682891991029637086e9014909ee3ed8046812b223445388af0d36095c3fa879b0d5a1d4431e86a5234647ac74193a90eea28c416a82d707ca02542b5842902b21154036427984f60f3c6c182791aed0f3e13f827d1e4509ee7988f6704f636321e4c18f030215e21dbcab30b5620f21c3c10d0b450dee2e18b7686f316c42d58c9e86cf454c49442cd8d1a1a2422c84571eee19e416684bf0e550d567ed85d71e0d03e60e787dd01f10d3e2cb88c906160c2443a434784aa20ec50e8284867b1db43da432384ce3dda086c323021909d613a8a72865b1abc46186d483d31164346871d0a9212cc32b937d172205040f4803283a30744775432ba0be0b0c15a43258c7618f419243278c7618f492b8a5a864b39cc49941d58dae315c2e18c70817302e48af81d4863b12dca5285d91f2a078218cc79b089e4254332430f8772473209dc36d02750b861b682ff0ed60ee49ed42db83ae0452161c7290612045c2fb42bf80a61d5c098812d057d0af613082bc857f1d240198053080213d496c8938857b0c24434419780660e740cb42b98be2291a15bce651fca132c7fc407d8f621ecc38287070cde01f41c940f9889203e402842b58eda1612155c3031265006e3b292eb00350a9e35994e680431a4c010429d8d661ac45634269889611242924249960e090e0e381b31bad08fe425836a82cb0a341228e1f0eb50576a86852482770ee405a410da6e2476c6d74105973617045cb40c5a1aa0fea049cf2f1e7a1dcc7a0408b859a15ea037c3a5008d017e36e86e50d1d016e02d803280bb12cc3f4809280b710048ea4015806e00e400a8e451cc6184402d80351ad6300c02e84910df901764ce8037002a00d46b58e631416498c73284831371016e8f28037002a398c01c8e45114a18441bf8f50802b00d401c803b018a01bc02d8d9b1af601743a58135025e2294308808b0f2e1e44041801480bb01744ad8913008e0e9c8198a1480bb166450a8047207224d202dc05b032604ec45280470e7607f450a893508c227d4238899c80b71d2c18880c500de03cc01d8135031a04bc452876f01163e7c784805b00ba017c1c3408b81161e5c3c8844300290316062813503fa04141bf80ac818b0314086813b92b600ec0c98187025a011c98e815d142a3fa449a83a7250e244c20080bb006504364ad80c502ca04dc452804703261cec50a8935074e0c3c48940c5806a00e401d8d9b1af633fc062832b047e49cc452813b0c2a04343af89e6847f00d401d8d9b09de369c01c8d7b06560576023931d142a24d4230823e82771404833917b111d01be0ae8a4b07c200d40c0818f008e369c09d8a15126a01bc11fc9f50b12267211ec1a91bd50576525874b006a00ec6cd83e102ba530c01a80391af60ca4056810523ae07f211dc171075250fa11ac729169108c691782c484570f4c023422984be0a643408bfe8443339c46b855c842f54649dc42139b5a06c40d68daa83eb05949e841d1a80a3bda0e5d1bd1006430c61a41a585ea06940e881b527060ba40228550834b07440da9383034a48840e582f305e201141e883cb03ea04d46ec811f156507d617982e9039607440da87d90dd21b841e583d12706137427681a524420bc40228f4d03ea047c1a8938f14d634420fad383265a042c2fb830d026a2eb45608dd883a3072c0b3807105e6)) (q (ReplayFast.packedGroup 6 0x20ec1428003143a30ca0f6c49d0c4a47944958be721ea07ac13640739be21a5c03981ed09de07bc1f190d5068f136c2e0850283df0e842db85c31ee202b426d844d294907b635c85c309b501ce1d88a1303da0f8c1d3807283db435425685c3179d01ce3ce82550d660b4434b90210e6e23bc83d8281107620fc45387090eaa07bc14282b113321b641a38072804b069c0128b34834f0eec0d38253015a16d457c41a78ece0eec0d381ed06da4a84507926d137d07b61f183a1074e0eb2039c1ed00e61f120d3c3bb24da069c1be82d10776094c056869707c60eb454288ef114e1f1c1df8bae875b0efc277437d8d660b441dd8253015a1e840d383e306fa127c30183ab254e216c1a3850686fb1acc1688697104223bc45387c7291a2fd20d3c76707764a844df892a804b172c57c400989fa00240128cb906fa2f14169802519721aec6244009804a32e41d6837d178a13f420f81710012112406086930c4e2c3c21783b90aba075c0d3444987c60df45e28025197213f41d682110d32189c58793fd195e1ad4205441f80120df45e284fd07c6107c73486990421107e1be8bc5004a32e427e83e305f62dcc1d6866f00df0ebc8bc402586fa2f1427e802502e201bc3ec80c10d261124004841f07c62464587444989fa01bc3ec80c10d2600940b8837d178a095c73487ab07c5107e27e806f0fb2030434987db015a00940b887a506fa2f1454f800905be0f8c5ff8211104239a4055858f091618e447743ad86fa2f1427e83a3074a107a037c37d178a13f4037842e804b009464f83ad0b4e3122217c37d178a13f4004813d827a0f8a1d6cbdf015900961d680ad0fb6009220fc00907c50eb62da8c4886fb0df41df8cb886fb16dc62480ad153a32e428285bf193d03e612c83ad0d7a1f0a004ca9f001203048f28c7709fa312410893cf0fa1002607c8009153d03e607c87e90fb202b42db8cb881f32a7c178820929dd0026178889704121bb407c8add06fa0022208c5c1175d0ffe0c180a887ef3bcc0e28e7a876b05f41c341e182f612dc2d781e10ae50c2e1858874863b073c0e980f10cba12d402842fd817a4bb2082cb97020a172c5d04105820a2f7c5ce4105820a0bb62d8821084c749740228e48820b041413194a5173a16d45cb428787720c72131c689012d08eea4884b50eae100c098805081fb075c1f082ed0dfe12cc02883d901f905061e6804680bb18945e9836d141e07ac22091e504ba1cd40a0936d15561a6c945826d074a095c47788ed059e20ec43094f7050e02ac131823b198a16346a4805c8477075c973823b03350176220873506da47c408e805d06222804502858d24263e5c7db8ca3046e32942538333085e27ea131c321070d05061b68bd305fe110402383a522ae2aaa02ec14123ca18945e9844104ba1cd41b68a0f03d647cc08e805d19a61a4c1fa8311140228143d688ef11da20ec430936d0c22098c26a8aab094e12a41d28257194a53dc6a68ebb1a6d05068f28441060a097202ec3f505fe11048f991e506de097417e814103ae05bca72805d00e2110c3004141a6d2335c2208cc529ea392c2c681411ffd0bf68f2825d23e60474220936919ae1cbc3f48cc529ea1634131886111da4db48e78aaa82831104023814105fa2aac1d290a117a50bf60a083ff0afa4284023844117a60e8c5bf82fd19a6479412e8735076a0b3c16f8b1f0d664f3c84243b586da0f8217ec04708822f4c1d18b7f06da43ea0a0c3f70312011c1ff84410afa167403d8c1d21ea444c47788a7082240e40a0870d1556334c17e85490a8a0ed48858b1e882311045e983a323e62dfa1ffc1d707ef011c1c3844123ca2dfc1d183a717a640e4555414183ae05ba017c02f004e05046fd42a79c6a519c65f41f383e622920b1c1d7054e058c8e88163270606040c782a707ee1ca444a43f98ba2309c3f084bc87ef15d44a443619842305c2c1841e82c74e0c0c0818f054e280c0b190690a3e13b409a8361265a25221b0d4c907a61d34354861c854f0eec153433b84fa024442042a78302063c13ac3c5079a096e4a494810aea147c7a48d3083870a4c23182e314f504861498523094a118c1718a7d07fe2a0439786be801341e414994ef05da42fc224800880d701ac18b880d0a6613ea00fc1c3003d01b623b806d02422ef42c88ba0824301b42be8bc908ee2e842c48bd3011f1d24195406d97661ac423b86930ede1b3c397879b287a23bc44088a7011e2f742ae84850f8e526431d806d177a2e8424d844f121e11bc6ac83f5116a524413a406da9ea01b2047c4770e5e50f4476888d11de229c457888117661ac45e4910317a612dc3b68ba11b3e2284848890f175618ec1fa92571c0a4fa40ff85d880db11dc0368ba1126651342c888ef191a229c5d58bb329c62282036c4770d262e84a26859111de22044538bb31d5a113c450885908de18ec539856d174211dca2688ef114e2284321909110b223b443088e70b221a4c397879b130e262c036870b0e12133c2698b0d07f2048412d833a80db11dc3498ba1289a23bc45382a711da223442a88810b223234359898713161ee4320864306c22ecc756806d089e2164848890f08de21ec1fb833b0822023c23e45ed91a60bc44c4416d889605b402844698f0e11a20eac0450d09043608681d48bd3) (ReplayFast.packedGroup 6 0x52c76c8233008e0c5413981cc814309cc0b583cb008e01140f680a11d0e3b640a58315046607361b1884b105607e2050c0a123fa0bc4139816b0796011c022815504b6042c4958187026e4ee44ae8189010e098c0e68825104e437c4268275062a4c3a13acdeb24aa35ea131c5cd24ce338a12dc1ed014247f4139816b00230f2c023804502aa08f418a823306c6212c41581f100224a147f1423d847a3a220f6c3cb014247f402b827302d6011c1e1804512560d248338763019605540ea8deb1c8a035c01b831702524c4ca7984230a5602dc0b08f3c83ab0c541b1884b102620ac0ea40cb9db23b6c71e8e3321ca485a050c92b05de0b7c139816b0796011c02281ed09b24bbc06580a10d4e0a6a0cec7c9033a0c54119836329e6212c6d293351a4d07b68338349038605543de876306c6212c409882b03aa391449b8eb283ab07c490b801125fe391a0e1ce3d1d62288476c419d9d120684759416b87860f2c0228ef1063606c48fe8e0082c711246f341538b22308206fc6cf0ab902368af808080b31b3c0f64055881a10d42c084be80173bc478b8ebb1e3500160eb8c4d00aa00140eb811b0016497202ac05500b21394002917701121e9408d87671a720fca02cc11b000a058c02a844322ee0224a9c808d0d960162046c055000a058c22195390f9d01668448e7e80ab00140eb811b0a3e002e3ea80b4800b0eec002819101bd00160eb83cd00b20114009808d0ede002c0b1811b033a25242cb80551a62108c22584431cc600147d18fa71d7e362c11c86d305b900160098153046e05ac18b815106d6212c4278813216a001497f416b802638c431682dd1ad5037e0eb800b04e902360eb800b079a046c1dd825b03ae147c2cb89488017058c0eb811b030a4fc4046800b24ba147c2218e6d2a720d5a005c76f011a4fc40eb8183079a074c0b1804502363a0400980590386037c13e816b03aa38b474889590015075605480c9002601640e18e8103aa34ec7a78eaf1c0236748b241d584fa037c81f8a1f1c8e3abc6da836922ca213c14f82d8838735fc6b58d6f0ca2362a0b5c16303a604f40b5811b27e21d84184900103a905ae0eb83cd00b201140b181d3027a060c1d9829305c616642d8812187e229a41d18a54811b0ee404640e1975610b41d083ea811b074c0b5808d03aa058c0eb83cd030a05ac8f992d327e2060c1d4804524ba147c9b1826308860384261801305c6070c0a983130da604820eac3cd26c904f608d816b079a24547a8411b83ae046a09dca2f093d046e91f83c507a6046c09d813d06ee0db402c851f06b24974221816302d22524258859703aa54e4736857501c213fa1acc6b9129104f61e283d3265d04ee1e987cd07a6046c09e805906ee497428f84430276407ca488168854b16dc2cc416988de166208dc11b03a6231a08dc3770a7e229421e844306da1db41b9811b027a0f4c02283c5242205a41ac83cf054a0d6c96d89bf0c661a241ff80a9032215da152c6fd0a460d044b182a50c6e2bb423d8af915ee2bd42c68c8c879f4cbc6d74359a11646020b4c04507a605a4149907906b2060c0c887cb0aee36ba0b4c3d30236484429f8045078a05a40c18191089a36cc152850b079e15d42bf416987a6016408d92110a7e10f4221836d027a01141e282e302d25074908849d008a22a435c81850ace124a24ec1250ad505a637e861902d22a1a08dc13d07a6011437e83c522220db41bb901f029a074c463853f114a046c237c5b70ad511361a0922f1b65046e0228229031a060c05d8231023608741ce803322521a0c34491e0857f176c80c413d849e074c0b640c1893a030455f83a50012011a060c009276204f424e4009893a00245f381d7057e325c2268c33289a23b442380c1157e0b7c1dc83d706ba0db41f1831f03d61a9ca3c40c1857e325c24e8c33289a23bc3f480c100122f9c12b83a518de1ac4001891e889b1fa40608025157e1134229d36d07c5113624e87e90182002459a874717cd0afe24e87e9018200245f391e507c60afc3a38b34857f00245f3849d0fd203048f283e3104223bc45388e707460bec4a086930f36081455f82571c9a11348d18cf124ae18ec15f8c32889b05c4226938119ae114c63742bf914231ba102c2df04be1a9ca3c829903fe08142ce80bd01760afa004d01f0fd207b40eb80c1214205c424e869308c2335c59a82850d6630cc2378589128250f42de88ef0012229c83a893c899f12cc30044b5874a3932256c7d5299103f603880fc89530dfc05a43e986720fa487640318d1a00b401893910c1e18d21c0c6890d1a1db4290851b0a8a0fb467488b883bf077c9b4864d0cbe182c84c80510702074c2d144a79e021d0c781449f996a171c635447da92a0b6e3ed853d05b511de558818522a511be2ab8c3283cf079c2c4858f16ed118ea2688ff04b903163d3836f0189113e2c6858304b9112671285e11c4110be4748d94883f12fc5658b411712284c52c43ad875a374c0df8e0e875b071c0de8ec686fb377481d8e0a86430a7ca0988b322be48446564285a07207be01281ef154e170454441ef804a143452486b914de1d1c1f190d500122b8c49885c9157d07b6190855c834f08b48154073874e0e842774025834e009412a86b305a201cc24e879b03da0f8c1d38a8511de)))) (q (q (q (ReplayFast.packedGroup 6 0x2d438684f2806f00dc01cc2f3008a1fa4268815d007212ca01bc00d05e20ba403a82f5008a22941c3803713761bcc73a80cf0349012e0258075001a22940228c9a809700dc25b8001016a0bd4463843b00b500de00080b5001a01d44528045070e00dc4828e56806f011417889bb19c606949148036807300040ec4011892e0132006c001008a020417482f522ca011400082f505e60bc40068011036a00e4030805707a2018c034806b072e0d0c03b8439087e08d427b86f5030e405c6ae804a80d706240c58d5d00960c340ba81790066105403b8e98809716640254069808a00440da803900c2015c1e88c9b00c71bc437586e308761bda02bc03900c200040088057036a003417882e9008a4b54031817d0b2e01a47d8849d1d5101a600080b50dde01141788075015a16640e8806583663552031c03900c2004400080571b5d018600881b505ea000402287e9009a167405a843b0bd9016e28c83430a2d015e3ec910e809b1fa43df4039802206d4257869c806f3c740cd40158002011448292d48023003400a94510aa60bc41748045002200dc01c934302d2376201cc04500025144076403782c200da008c2f30002004408f931b21410056a288014806f050c8688146802b00542cb859d1291005617882f305ea01144c4813128a231343f484ce80230bcc17a83d102da241437a91f6801b0bc417982f5008a00341e886e90dde1b84493813523ae0cbc39381e300b626840528194801b00041b680b4801701cc0a540079bb236f418b8212800321fc0008007069209141e583bb0786011400683b90022002c2f5816107660d141a5904f002a044498d9243006e0bc414780b7089618dc0ff86cd051217fc45d403780020f2c02383bb146a15ac85394eb05490056000804518060652005c16b008a0f2c00a8f170002001c1a48edb045a011c02b800d078606f475880391c7a00dc18b8129021252ec78c818b20fe184400540399e2e056402b938302b6061c280818920fe35d478c8e57006a2fb40758f13014e3c6a00ac1b1001900460d88d1a801b0ee402283cb0002379c682800d00c605ac00383491be608b40aa8057048a011c008834b0bd601846da8e211c3600dc18b8ea4802301146f38d0500c608b40aa8057048a38940ce8db502b600546b28035009a03ec98f82f700a200e471486cf0846386c3118010809b38946f380571c42058c21990f2802b01146f38d0500c6015c12280f302ca064c028804d0c02108c00a90f280c741fc0b2908680c3143c9218ae3005a28d2006c16b079601146f3815500ae001c0008245008e09cc177828d20fe359401a83491be608b40068e1b1cc2389401c8db5062e357c03592450a5e08fa01ccd0500ae4e0c0ad85010a262e140a78e2909863582006c16b0796000400383491be608b41468d65008a41fc1398de702aa011c0068db5062e015c6af842b084a253c714400d879600041468d65006a011483f827302d6379c0aa8d0500ae001c1a5815b069238946f98429045a00348798e29014e058a006c0351c464c44402800c800f0ee447a800680231dcc324400787960114523400182d60f2c022800700c2004401c806500d200046ba80f3017e070a030c045000e0f2c0b5803900ca01a40008d75030e3ac49fa81bd1bcd000676c8233008e0c5400092fc80730f0c507803880831b3c3ad403982d601141e580071db208cc0238315007200441dd83c307720ecc2b5804104fe35d49fa80571bce018c0309313018614ec4cd893280c3346c03081512182002c71e8345069a546a031c0f3008a346c126875b0dce1b7c4d04041808e3b641198315075210c448480631db6010490b893f0c7620ac3aa909d109623ec1b18365111a056444f4063877208cc023831500720d24860931301a61542020cf1b1db208cc02383151db6032c90b893f1056188c4258f0d06c60d94860806322b5001e0b5809304660f2c023831502aa00441dd804507720ecc49583630ad6212c40980a100ca039406e80d7000e02bc26c85df1b96061c0208fe2815f47f4873901a800f0554119831506c6212440083a9059e0d240038277039a077409c8215056241ac87140a182d608cc1e58047062a16dca7940019056437c18a827f000202ba049c3cb01260f2c49580451a460d140d88deb23fa4fd40508194833b055401b831702524c4c29594f280e701cc1f1414b8af60f8a084c317099204a2050c15b0211024e74481a9034237ac8fe8eb280230ecc00893f502d60f2c02382df0296024c00891fd02aa0284139804521ce0674343821e8023024c0b5814b01420bbc17583cb008e0114008823d00ae055401c831504660d8c428813100a2108c3fc8a5712b90046049816b029609cc0084093869205ac0a581550142130c13983cb008e1d8c04981d51c263912049c16b07961d8c0a5815501420bc417782eb04e6011c1e1804502b6014421180071a4607b41b1836906224e0c1a2834b067a024c27880a70f7e3cec67182c083db214c43e8d2309864e0c1a2834b0a020cf479e84f10a6a177479f400782aa00e418a8363109620ac0f89217000e4c4c06b80dd039b37cc9fa8d7e829709cc0b583cb008e0f0c0228d1b1db20c54119814b12560d141a4834d1db6032ca8d92171e2e20ac0ac92fc829705ac1e580451d0e) (ReplayFast.packedGroup 6 0x22e124802b1f8604040458250817f42041d88048815f0ed405285e7014f0f749a188f2814326241da80a50bce0282052c00d0fd251ba024c0a500924b442e193e70b962bc2024c3bf014a029c58f93e700922ca2053c3bf220102961df81451626171c57e40a184960f7204cd0211591024e35382bc811f14f42c940118a9e004202ac1e700a9007e0e2801e81170c142f2407d926a138a017c76d005d01de16186aa80d7021c07840658b12436202bd0590c6900767388142800b01ac02b806500ee015c2b2800500fa16241b0801d04f501f602b8173003a001403e88e7113612842e0838f0b560ea41298c5c803b022c5ef8057003a023c2d581fc811f001403b83a323ca2e0c2d580568117001403b83a5074601ac00e8c93171e1dc455d407780d6015c2e08c6b00ae16f42b282a7003a2a745dc82db178501ae2e1805780d601dc02b8597011d01be1dd915280af007402b81d703fa16dc64983bb08ed015e002801d21aa2d9435c8bb907ce1a6402b83bb0772324c4888b0280af007435c8bb921aa2d9425b80051f2a0f9c34c805700de05c404580d11b9901be002869907460bec39b801d00de007432c8c3b03f9015e00e90d516ca1db425b8dd1244e05c40498659078247448d98056812700141d182fb0e6e0074037c06f192501de03b946919a501de035801d04ba0b6c71a8cbe80d701ac64e80770776094c65f85ad18a501de64e867b19a501ae03b806a80c30ee4030407797be04ea03ac1d706da018a034c7e703ae01a2035c06b194e171c62e407382e215d2035c07323ca01dc03a80730b6200143e0859700d60e8c108849b1fb2163c7e040758b6201d203bc5b116e101d62db8cb480e7007461d407189520004527401d80e601c400e85b518d501ce2db801c807b1d7c39e80b50f26340c000803c80e30efc00e85ab12a601c43b2919b003a16d4002858d28aa2d647218af680e300742d885b5188d01ae65a83bf178501361ae8062803b00745ef804c806f1f9c01b401d803a04ea030ccbd26ea401411189230d92311200ec061003a435431282ff00d601745e6807126d62a92038c00514260b4c58c86b505c2331a035c625000a170c5f181731d0a30ba00ec01d00c2170c032406986ee018a032c5c118d5010e0b9804307460bec337866d0726217c260401d80c201340328cd3171e1ae41438be315b60074617406580ca1ae4a34406580d2254c1d7806480d3172c5ac4065809a00742e58bf2803b0bec00283a303ae1cd42c8869911a2432c00e8171277a2a9458c830f0772179c7d7406387c2000405a40618cb2013626188a5095a339c0268b8300c22c8c495800500c62f5c5098209155d01860268b830986229417f83b9112a03142e18cbe809b018c5eb8061000a0e8c8dd88e7094201349b98aae809b00140318bd7074601848dd88e701f22c8c65e8cdb1e2a0132031c4c3114a0e1454d822080c3054c002405ba3a22292026c5c3197e308400287350b22427c1d788d680974f9428e4005800a012c274865908b6172c239404b8b6a11ca01ec54b10d500e61dc82df007a08a2002c0050072116a002c475000a16f421b4005809611c41dd8473018e094c23a91d10bae13a41df845906420eac002851f05963fbc2cb80cf06f9012e23a83c10b92116a01ec1830b4500e623985c508e900de1c18001020d00ce3b287cf0d9602048af802b80ca3bcc0e38dda80471d943e7868b0cfe02049368023005600cc87f833903163b52019c0370a8614fc1eb8295048e02f4028402b877e47441298033232a3fbc452803906ce0204011876500560264936817f19be044459340398102062c011403384a6020401191d1114a00aca03950f031639d2015c099097600e2011c7650f9e1b2ca0e926d015200f41e889bf00461ca41a94023a4da1d943e780a9007a00cc01580290096020401194db0a42094c8e88081004e05e40bd81f3070e5192011c25323a222943b2802302f60e1a025c2eb0eca1e942578037280e0ce420e843f1c721d2c8fc83291fed00e639484b7231e05fa01bc5430a7e02da019d26d01021d94a0e87cf0d9602a41e882eb007a1a240ff8033006e058473f4037873a0bac17780b7026644a4317852080670e743b280810a36501c0888033082a04fc05b4023801a011473a851701f6410200ac11102321c7c1a8859f271d00360008023002a01d40068039114a0bc417482f5008a0c040258023001a00e435c838680470ba401b81250045012e4dd81a51ce9008e025804d002a01d40068039114a3d3405286e90dc20f4417882e900020114011803f070e147c2b785710d1e09c40f280d51649012e174801500ea003401c88a5006e0bc40008045009638da00ac0150de601d40068039114a00dc17882e90002011472b8355070e0e7c025d1a90ba6011a01cc03705e600043f481d90966012c3e08045037205bc01c85e8809716540dc40498b6a2bf201bc03700020e7c0248075001a00e445282f1096e3e54990804505d201343d3945105e643542b58057029e04fc0cf80710ae2016c1e8804b002a297202dc2f10002011405a92d51e221b847d8868f2252079406a87ec80af1db4315864b0a4210646fd404d80020114040404987aa000402287e929d602d44828048806f514400680750002011401b8c4d0fd2)) (q (ReplayFast.packedGroup 6 0x16c40b1401da05e0bec0fe815b035e1ce4a4d4005a142007400283b30119007e00680d707bd0016002801d83ae007a002c62507660c1c81c801f0076454400291f7006a463400e893d20ce067c0c988f2803b40e40c3818b1312007400f83b320720c1c8a88035007603cc1eb893d0c4a0ecc81c808b02b900ee00f83b3060e40e43d49151061a00148fb8035029209bc1ce803b033e365c0a7403ba0723b7a00ed0390c4a22f496d8377073224ec1d98307002a0efc3d49151061a47dc83980e304de419c06d801d008a060c13c8a590b6e298200ec76106ee044401a8057027e0e7400e91ec803f0efc00f403580761c5400683d6802b0efc00a801f8d7236ba00ac1d70082005480f83a9077e020403b815d022a29943f3801f20720c340bc803b060e00d43b6839d00ae1cb428b835d07a2101c12182851ef201241d88df680ef0ea4040901f00ee023c1d4808d803e407c046408f8fce40e41d48081002a407c98d83070a22189429e830d0116015a03bc3a9014d01061d48004802b0ea41868015203e01041e9808102f201dc00f871502220d04839876880ef0ea40464041a03e0ea4020830103b633aa020c1d711e500560eb83a9002a0c1c9ff4015875202d406b9039203e0f5c09d814503261ea410d8ed7060e1dac8508041002a03ec31281d10bf1015e80e83d680771c548ff814507ad00d61d982be806303f41ba8062805302843d7401781ae0034a36400783ae001c2ca832b0e92001c2ca90d50076419c01a8029002e26ec9de94a5027e17643b6832b00620fa49f3828722be1614396868302e242a42e68989033e020c09a80f507da186c2fc8a170a4601dc19f802b093a015a03bc8df07ae3c7c1d4805701b206c42b08db10521015e2b5800b11d61afc47c863d10ae03845d588b7066100ee2ca832b294a176425b8380806b00a40038595065652949de85d90eda435409f9067033e527401880b707d206a446d4017800e04fc00b85d9005a165403b92eb294a12dc3d3810f0efa11b402b92468053035c00bc0070b2a0cac97594a50bb217f42fd808f0a8e152401481a503f6005a014c0070b2a17ec86a808f0bfa111c0a586c0800f001c01480d30196231c06b8062805307dc06685d90052001c994801f075234440be85951b8611fc01a85fb1b8a1f6c00087e7078e01dc05c8dd91b7a08dc0848213030e00ec04d829301925024184409b83de15ac3b980a4807708041514035819a17640148007265207dc15c40078b2a4bac2fc93390bfa03342ec802d005207dc2e680d1003e00043f380d7078e01dc05c809b1bb236f400385a1035200d41ca8f7f01d900d62619125264e1a0c3448213110a13ac2768150800f36f411b84a31a221b4c14590270622001c0c38167026e13ac30f815521e600ec01a816a819b16540fc85d90052033407785f90bfa1f9c24091250d120ee419141f983ee0ee400f41f78bb200b40a193b300fe165404385fb0bf24ccc06b41f580ee061435541f3823602d20f8c5c103db07940f6847d0b5612420f6c5bd0a4907965ef856903ca11540ee825d03d2132c4b393a1098d07960f68bdf03c907b60f681e9077609740ee8c430a4e094c452858d24da323462841ed8b562f7c45241e997be15a40f3c25d0eca07740f3865929ea0eec8cd845509ce12142aa83ab018e033ca0a8fd2819f46546fe80cf1c15079e32c81dd04ba079ca7a88a50b1a32349d08c5083cf19640f2c5b51149078e523915f12c907761df83470d2607740f180ad0b4a11f40f281e71636517ca3883e283cf170461e8af90e6a14c45fa41e588222f3a0f1c5ab0b6a31520eecbdf06f202b20ecc3a50746265a0d6c0a10f5905fe2c787e0803f06b400f8dc1036239f204fc09f229e05fa0e2d297077207120eac73504d90086356863d0041074610b819e838f0abc36881c6813b02744a141c7a59e39ea0d6c01f0366071c6dc40bf801a0ee405f41978a8e04520b5ccfd036606b46c9834b1ad9058600681b907ad04061fa846a81cb218c353879505be0f5c26b91e2817f097c3d3810101d60584072816b017e48bc166860f032d073647b8053025a24b427a41c585fe275a0e1c2c70462478a052c32d0d261a5c2e583ee800b029400240398d9e00e2008c0110009008e3678022801b003400240fd81fa00120ded1c3000906e618e8004836b0bf400241af8d9e0b020d4c6cf04d104563678114834b07a4002405f80be00120d0c6cf035d0536367814c833b4da4002406b80d600120a4c6cf0291065e14b800481271b3c04941938d9e179a0c4c1f7000905d610c800482df436c002416da15600120b5cd2f000905a61c8800482cb1bec00241638d9e3f620b0d0cd0009056e36785ce82a71b3c2d141518d9e298a0a5c6cf11b905163678d2c82771b3c66441399116001209ac6cf0d21005e00b8004826751dc0024129a8a2001208fc6710009041e9fe800482034e2c00240f989660012078c8bf000903b6367866681d71b1400240e58d46001206ec69f0009035e3f4800481a7126400240cb892e001205fc6f9000902be37e800481431cbc39b83e28117029400281f506ba0284057819f25de26ec8fb868d010605d40be83bd061a0efc24082bf0eda1cb449780cb011602fc01285cb1511032e12083411962065a05fc523017e) (ReplayFast.packedGroup 6 0x224825862903de02cc751401d8016011c9368477003a003c3a490f080b7002c04e8eb7014500ee8f9803b24da4794005818f0302028c85d801d15c500ee0a0800ba8aa002a00ec25323a207741df801d03ca53d4030401d877e07740f288a5175600ec2278c8c80170294005818b03220eec040400b877e002c02d80a5059200740538bdf0b2e15f40088695003602ac4d388ef114e1b6416780a9012d029602d800b17be00441df801d1a564bac04b86890d961b1c1ec903d224a10840bf89e9017216c49308ba50e8e2d4a02dc7c1077e00f41df80a500b62f7c05ccba907462d5a02dc0a500b60efc5ef80b9074625445e040b996de16e45bb40b589160042052c05b014902ae3ea91d1228a000405440a58b6216ac2da8c4280b7002c1df87a50eca0b2402d85cd014a02ac05d92ef0022007434a848b0b1e34ac05380b51102220c47788cd223606b436a872d0faa474431d879102060cfc46240b58b1e122c34a8f6d295e2bc45d3874716a900ee1df803b03d2169c26640a580b6173400583bf0022007434a848b0b1e02943ea81ad11de229c05a80a9101d02d600582c9077e0b3ca4680a78d660a741d18932814b002c1648d2b014a000402288f52159029605487ca80b712b402d409ba53624ca02dc659114a016c1df801d07462d5c2e08b7680b70efc23e8bcb08fa0efca08403f9ff615e2005c3bf095a002c3b78bdf077e007400585990b62029404d88f10fe600442c7848b007e07242f194f5076e016c529403f877e0edc1df801d001616642d880a50eca466c04d88f10fe600442c7848b00b6294c29685e3036206cc1dd80cf1a5600fa052c121074e0e9459e409b877e00448d6801c812b023c2528dc8811f001c2528c4c811b12bc11d408b8a7216ec2aa407799e64532035c93304aa29b2030c25d03fa169c5d14057856a2c94185404f80d6231a021c3750772097c09981b500d625ba020c4af0e921e9c0bb817b164a062201ec01f003a16d423340318ebe1cf401e878f0cbe013a011c73d2986441c09383770cc2197c000886a803f007425e80070219007600f8bdf003a12e42e38490803b00c45ef801d0036007c252801109c20aac18183bb23a213bc69585370a52031c7e980231c3a22cc750403197be007400d801f077634ac1e084a523a216d4292847b0a060eac3c6401d87762f7c00e4023835606dc0e08f0f1d963adc70e401f97be007c00883bb23a216d401d850300b649b41ed8901091d007e24883bb23a2229402d85c109cd00768e8803b0b8216d427340118022010423281290022007424a804108ca0eec8e88507003e104c00d80310422467423b805b0d8e008c19a84050b0a2492018c01d0082004423283bb084e474428383bf020a12542808529094a1eac190840d082e1ccc03091690809007e2b28011008211941dd91d1077e07c4082401d808200445ef84648023001400e8bdf020a00440208b51006e30cc39781d706da24ac03181eb01ae102413682cf05a20f5c1dc8aea8023075c082804100ae05d400883350086001c60e40118082035c39b81d7002200c458b8077003e05bc1d4938515d501de02081d70022067461980d7001a0d741ba8373118e03e409c80af0a4614f431d82110ea61dec08f88e11856233c5fc403181ae075c0184057820a1a4c17d87370746075c0208007183a05cc0218335073630cc5a18747096a45e447788ed15d62a041d488a7111a32f49f08c2a803b007402b4073837e4a9a037c3770ec203140e240578082309c0209506803b001400e85ab0b822fba00ec01d020a015c09483bb23a2079c8f28b4b0e8e0f045724057803a0bb460a401d803a0cd402d82ed00ad016e2cb806e80af0414094801d066a47945a683a3003612b405680210e8e307c0308ae6803b130c00e85b5025216c4108876523361a4c0829455168e517c5704041800a0104082805b03ae015c1b6806301ae1abc16985c326da001c53b405780b6001c0398057169501ce02d800700e6041402083a3008e035c34986270b862b92039c05b03ae01cc03b87e7032e103a03bc041020a01dc1d183a500b6001c2e18a7726da2d2a03bc05b00e6001c08280410b860ebc5338c1880e70ee40eb80d701d6003400f820306e603e40b2405b8b6e50e202bc5bf168d010602080070b86104a024c377068a07d41eb4041892a16cc213403b8a6e07b422a40298b6e0aa200dc1290052006c2be84ad1ee60eec01d8129091612142138f9311da2234828926d17e100ee2cb8034805304a400e802923ca40ba014c129077e0a840ad83a30d2612b4188802911ce1284a2f8cdd003a165c25882c914f201cc8c9401d895a229200dc12909161214213801d006a47948178737003604a42458485084e1a4c4c8898d077e0a8418882fb10420e8ca2f88ef11da239c66e803b0752474416480611ee629d404a8bf0807704a42458485084e0efc150882111ce12849538a790916121421383bf05421a4ca2f82c919b9006e094848b090a109c349801d006a12c41df82a122a6006c35083a9205e15d4050817122f900d60fe848b0669007609483bf0542130c01d8035096e006c81785750e7205c400e848b090a109c349917c806b130c09483bf0542129401a88a502b61a4c81b91cb19ba517c817403b8752454c02d80358252))) (q (q (ReplayFast.packedGroup 6 0x2c5ba40c980162bf2063c00b176503160058b348173002c5f340b380162b4a056c00b17a502ae0058b7e8153002c58f40a780163162052c00b08f1028e0058466813f002c220409d80162d7a04dc00b1719025e0058b448127002c530408f80162932044c00b1519021e0058ab8810b002c490408380162daa040c00b153101fe0058bbc80fb002c58440738f4e1c6c39084b7267901c6001817d02ee451c9a3809f206901be2db800280b7002c1dc81528087000c2db800b000a010c39b902111ce128402a8bb305f601cc25a40558b6a000a021c003007216d40214049859e1f1c0064043801616dc546403980160044001858f05be010c1dc803902a608a40c8922f0759010e1dc81bc80574f5c00840238b2e16ba00ec4b70ebe0e2c25480712392074c1e4813c800700140158f6f003a000c0ce869300aa1cdc0158311000a008c2cc87af11ce1284488804326e62912021c003003a067402a802b00461abc826804308162ab2021c00300aa00740ce86930e6e00ac1888005004616643d788e709424dca011c055003a000c0ce802b0d260014011804f00862f2c4888b148047002c00180230d423132011c003009e0ddc39e801d033a07f401186b70eba18ec00887d10091013e3b08377009d012600e802b00060674008817f00aa1cdc3498005024a427c62d40238ec20ddc3ca819d004602dc2a6808e80471cf4011878b0e9a1d841bb87950f4e0674508918726ba0254024852080ab0074001819d00561abc3b08377000a010c02a8b4116ee1cf401182d314b21e5403586a1056a016c3c5854d0e9a02dc0248cb080b7015400e804316ee000c03586a11c5e00ac0ce800516820ebc34983770eba016c5c0406b8016313202dd09f02fe004202ad36d00060154019d0d500650156021801d0006067401586af000a2a8c1698bca8087170c015c00b003a000c0ce8693000a2f7439e8043198a00ac5c491e5007647cc495836f03fa2ad408e81eb040e1cd42c384ab074a0ccc1368523159e0dc41dc81df0b3500ae005801d000600145ee819d104223bc0218cc50d261d841bb802b16520ee482680e519c22ad430186ad00a73a6c008402b8016000c0028bdd00560072021c00b000a2f740218b89003a000c0ce80530e8e2ca2021c00b000606740218053159e2ad40028bdd003a479449581fd03d60752029c00b00064134029806f1711014e0058003033a413467086ad0c0600740028bdd00862ad41d282570d2639a40b8834f00b5010e00580030ec20ddc0218b29009f0ee40724043801600145ee801d26da2e24001802b8e8e0672001c00b114a47940158b89000a2f7417d801d074602b43978003165200b455a902104ae12d4473817109424774a408cc48007002c002802b17ba007445291e517120e8c056879b04b2000c00886992026239c5868c628057002c00e80ad0e5e22948f280050e9e00ac139869b0b321ebc473900f0942010c20f937326f624ca021c00b009e22941dc8043290207846264043800a010c00e802b0d3602b439788a523ca001413985990f5e239c250937306f5013e4528597000a010c027802b00a61abc35d86b5020e316a029c2d30039013e2be8005003a02b43a7872f009e1c3c38881250cd5013e002802b04e602b445291e50022165c00e869b0e5e16643d788ef009e284c12b891b15e5013e035893317961af43cf402b914a1d2405691e5000a00ac029804f00be01542cb804280bf1a9c04981ff04c2003414a4055800a013c2d7804380862f2a027c01d114a001405691e50056014c00886990e921d3c397807f074601f404d895f0ffe23ec47c888d10ae1fc40d6857d00aa1e9c258804f041e024c5c0876b25461cac43a82f91775013e3d38749001a06e40278063010249f4a4e826100bd020604085230eea18ec0b4840109d60ff40cc40818e923f840e6812d0575013e3a4835d009e1de40da852304c209940e6407f801600744528005015a4794015805300221a643a7814d2026189c47688e71596211c80784a1098a0ea40b0835d009e0c7c05e81eb01e1014e005841f14da16649988a448057002c45291e5000a00b42cc814d0056170c551402d80160ee43a486a705be08a4a3c80bb03fe014c01680df02a606340f9819109f100b61dc802c80c35134008405b802207f418c8c628097002c0e540438b7e2ea201dc37f0412225c431832f0cbe04bc02880b70cf900ce3b0819d23e604ac1b7836d012a050c3ae81c4805b010c0b0401d8016007425e402b8e92037400683b900561a3412f8267269e54941fe402b81d61e9c347816d08ae08741fe9480803b172c248401b8e264772005c00b0251003e043808501d9002e00580470776006c007800b0055006e019801b01d2451a00dc0330fb600741df915f228e4d1c041807f0036532c66f94c701fe046408b810b005a1d94025402d8faa07743ed801d001e002c20d802d03660fda00dc00f0016006ca198fab1dea051c0d58e948067003c040402d9d263eac7d68fa91cb20894a7a84331fe50076252800f00160eec01940198b1e0042007c00b028200ec005926d008e00640c7818101464e0c83384af001e43fc19c874909e90066005822b24da474402281cf0f4a016c3b383c1012e484433f868b003a129499e91ff259a044c06a802d0032) (ReplayFast.packedGroup 6 0x4c00a801b11f21fc48f480230012005400d88f90fe2008200ac015075e24ca011d0390a0a00442e184631486479404c402180121abc007893305a60e8c0108a3b23ca01845204021a6da008c008401f8012003c34980130762007c010903926da170c2e58029800e03c2013c6af04d6190c48b401f8012003c1d8801b11f21fc48f4801f0e9e23ec44688fd114e20fc41d86af0d26004c0eb85cd2042240c16882ad246e266415986d9045e030c31d8641085e3b8468988ad1dba4c4c77281a71b1e0d2c73b4021800a002400783b1003623e43f891e90042172c01f4021a3ca004400483b1003623e43f8800f289a172c541401f804a001400483b1003623e43f8800f003e4db4537806103b1007e004800f0d260f8ca2f85cb175d006e00480130b9623ac2e1800718a9002600786930026001400f801b01720314004945f00ea0f8a00dc01f001e004c00d936d125607ac8f2872f0042009c015800700b9009e04080ed04d90086008800523ca01fca2688ef114e00a200dc00f0e5e007c0028013004203748f488e7201e004400380270b7a006c036402981b224cc42c80c6803711442c491e911ce12844778173202203dc00d808f0cea51fa013c01f000a003c34980ab004e517c05640218022007c002800f002600a401080238046003c00980070059008639786930d66517c12c8021000e02aa014c005018e171c036402182e6019200fc005001e004c0eb83b900521cbc0108cbd05be070c1eb820d06ba0db41a093a50452026c5d583a3003d00860078013000a00a4397829f002200bc06e91e911de23b4453888d008a036c0428093009a021c3a8863d00421a949d4889f091a12240ac835f1089013692b863b11420222022c011005e1cbc00280dd23d223bc47384a1114e013402292570c76228406382570036001c053401b82e6006c4fb404d80221cbc00280dd23d223bc45788e709420134476888d0772075c2e686030ea21ab431e80210d4a4ea444f82cf05aa148c16280b12452038c246947f08ba117c6b990b329e5013600280dd041a088c9f58087008b026c5d592a7037e464a017c72f077200148f291f306da24ac170859b25ce07ac10682cf005e09b403f8509175500be0408509010d00a606080b8803f48bc0e3400f802617340078005003d003e009800f0b86001c26d400f8026001c01783af11d623e444e800f005247949b6804507c900a62e1804d0c7a18ec01783af11d623e442b800f0052004c0eb83fb086a131c65e8555144a05c40cd8199017a4bbc0289383011a419a028c1d71bf1013601783af11d623f445380130022228400385c308a901161fd940f002100be002802f0025003e0028013001e0ebc017c5c3000e1332007c6970e9e001401486af002623ac47e88fb11f2229c4468857008a1cc40268051159a522c3bb86bf1332239411b82d70866148c017835d254e003a017c55f0ac627ea007c4c303ae173426e84df1266138419b83b91e0a129c105802f001e04da028c04d000a18f431d8051064a313c29d92570859014647588fd107e46e429b8c4f0a290136022873111d623ec44688fd114e20fc41d86970e9e1abc00981d70b9a013448182d113320ab436c82b30c76190c106847f085e0db48f9859b000229c46898ee502460252026c045000a00a400987311256013410085c30b5e1552026c697125607ac1b688eb11f6223447e88a710761d3c357879d03ae17341dc82e125ce4f8403c855b059e2eac36c8acd04ae0044321842f0506345c50e4045802600142e185d5000e09748d384cd189e10d2014c0050026075c058852300b216742ca8029075e170c26d80750d5e162c02690808053170c266401381be000c0088d2b01c2004c4a684610b6e00f2009c0df000600442458d2b01c2165c014829f0026014480d8d5b00c601140af8073029d014678980e10ae201c4a50404581163c4a009c0df039e074c0228191030a063c0098da31d9e3994075809111463cb4a4388051f46089c0338239102a046c0288ffd2476111415b4029800600442458d2b01be00a40229211032206140c780131c42368c7678e6501d606ec7968fd7078a3e8a014c0df000600a469581e301c2165c6ad806302be01cc0a78f1300c6017c045cecf032a068c9178e2080bf457c847402d8142118c473900f113624cc01385c3281e01f2013cb1b015204944754023800a1d24016805f01e6075c2ce8007004603ec05287490d4e073401382650176519414c8131016e022c2019172804703cc003859d03ae1734002802d12660044261894101ea008c05480b301a2034c2c488ff07463be44778881114e19cc07d8fc7296a055c87985bd112503ee29e809481eb03142e18b1a80471abc002802d1266008c07a85c3159103d63a7866881e700140168933000603ac07983a30166008c2d48ac881e7000c01680a5004616a42aa402d840a00b2011c74900be008a078caf1174e4e145aa400b80163ae2014c00b005103be00583f881db002c77140eb8016053202cc00b00b1037e00580de8013002c00440c180160302036c00b00d90176005805c81d3002c08640e5801605d2071c00b1d5903860058dae81bb002c2b540db8016247206cc00b14e503560058b2c81a7002c4a540d18016251a067c00b179103360058b128197)) (q (ReplayFast.packedGroup 5 0x374007809500723ec200dc005004e008c00080dd00121f9c023400f801e006c00180090a8200e400280270046000406e80210b2e34ac72d4021800a009c011800101ba003c00d800300721a4c00480211f3a18ec02d82cf0022012c3d990830db5003e01c8009001e000c3f39030801f008c000800b000a009c06e91e911de229c2e680390d2600ec007805a807717340214039804600040eb8003008600be2da809c8003008c00491e5006e03bc01c8001005e002401b800323ca00ec2d5838880771d2c004837f00720b9c17288e317aa18ec167803700064a4c47788a70db6004201cc3b923e600241bf83d70302063c0c68009006e000c1bf829f0022122c6958fc11f0e3e84766833b1b4100be03b8008804f00240028027004600bc0678039019a1d1c01d80ca807300240348038805f0024027800900d200bc01fd0d501c100be0048069000600143498023005b16d404e80c728be0322015c069000500a6041807f1c8601f2013c0090a0201a4035401587620052011c5b700450096a4680108047007c001401383ae0254058801280430ddc004401f80d2002200dc39b0011004e00487e703ae02542fd400f80920272004c013001200142e1801f004a007c0118009001e0ebc00d88f9071a114a00fc009001e007c01185c300421abc34980130e9e009c1d78669003623f447d88a7111a4db40eb83b9197a4f840038b78804f0b7c00281d7077232f470681c327aa2eaa011c0090026003c00f8023004e00a43498005053e0c948f9836d07720b842cd92e71756083416788cb11565532014c02723ca008c010801f00121abc00786930026075c16983af00360ee417088fd11f623e4453888d0fe200449f0944d1525009e00480230e9e008400f86af001e1a4c009802911fa23ec453888d00560b4c1d78669004e241c48483270daa55343bb889f01ce27f2015c021001e004c004801f004600a447d888d11fa229c3498005053e075c19283b92a9a15643bb4029800a23ac2e583af0b86001c5d340238012003c357802305a6001400480130b8600960038bce80470014004800f14de0ebc00d88f90fe20e3403089968043007c00280090d5e003c4a087350e5e028424393b105a62a5200fc0090d5e003c00f87010e06250439a872f004a2c1454a937b207223f4243801104b2247c61e401f80121abc0078693002600841d8801f00360b3c47e8005114e1b64011936d0022170c24180288047004c0108023001e00241d8801b11f21fc48f28011000e118a011c00f001200841d8801b11f21fc48f486af0d26007c16788fd114e1b640028011090600fa010c009001e) (q (ReplayFast.packedGroup 4 0x4e2da80c6801701bc01f802f0005002600180078b6e028c004800700a9002604f85c1014500060008023000a00f2000c01b0002008c004800b00fa0e6c001800f8b6a0322005c01f0042002400e800b0006075c3f3807b0026018a005c0250046008400d801d01060e9c00582d104aa1acc0078583210a47a4140863b11de07ac4408032803b0024007839b00390096004801b001e009c0118024803f006c00780270046002400f802581020e6c00185a70111007e004873d001e007c32691c10039007e01580210002008c00f80b301aa00944778820803f0084013802301ba006c0078031003e000c2c180351c2900c601080270046037400780090736000c2c180b51c2900ae011801b001e002403f839b0006169c06340258d5a180c007869300a5004e004873d0fce075c3d480130ebe151c884846903424a3c018401b801200ac00785a70002008c06486b3001e4a4c2d388ef114e00940138023003500ce004800f2aa204040084021801e002401b801d8b56000a007c009001e1f9c0018005003a008401980088043008c0008693005900760028001004602a402e80ad0e8e02aa00dc2d10111003e013800f012a011c0118009000a037400e805c801f009c0118009000a481406e80468003006c695801b0006001401380230002) (ReplayFast.packedGroup 3 0x8003001a035c0eb80630006000400280d706ea0dcc07c80ae800b00141ba80030002001c0eb80e5000e000c2ca80e8800f000c00080d7000a093c07c94e8800b000c0008016800701ac00180e1007e001c0008597096e1e9c3a4804100ad000e000803f001203843b68005000602fc008869900de00b2003c003000e00fc002800b001e000c00983af005d004e0018b390b66025a007c00b000a000c02180150026000c02180150756003a005c005007e000c037800b0086006c00c80288037002c021806f0006163400d88c1001d006e001806f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30344 : (runProg 6 (evenMask 217) (s30344,get4 s30344 0) p30344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h64 h78 h91 h94 h96 h102 h103 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s30344 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,(R Z7851 u64 64),(R u1 Z4 1)⟩,⟨(R u114 Z899 114),Z4645,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 Z1746 114),(R Z5668 u102 102),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2506,(R Z6991 u64 64),Z2506,Z2506⟩⟩,⟨⟨(R u68 Z169 68),Z3675,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1098,(R Z5137 u102 102),Z1098,Z1098⟩,⟨Z2032,Z5764,Z2032,Z2032⟩,⟨(R u117 Z2739 117),Z7197,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5270,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z6061 u94 94),Z2189,Z2189⟩,⟨(R u57 Z2914 57),Z7456,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4413,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1438 96),Z5398,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2350,(R Z6819 u94 94),Z2350,Z2350⟩,⟨Z3088,(R Z7666 u64 64),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z958 91),Z4697,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1817 u103 103),(R Z5689 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2613,(R Z7026 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3738,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1130,Z5163,Z1130,Z1130⟩,⟨(R (R Z2080 u102 102) u103 103),Z5794,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u117 Z2781 117),Z7278,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z456,Z4187,Z456,Z456⟩,⟨Z1311,Z5293,Z1311,Z1311⟩,⟨(R Z2241 u111 111),Z6377,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2937 121),(R Z7502 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4493 u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1505,(R Z5531 u102 102),Z1505,Z1505⟩,⟨(R u78 Z2393 78),Z6870,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7719,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3546,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z5063,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),(R Z5716 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2683,Z7086,Z2683,Z2683⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨Z1165,Z5192,Z1165,Z1165⟩,⟨Z2131,Z5820,Z2131,Z2131⟩,⟨(R u117 Z2833 117),(R Z7353 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4243,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1375 91),Z5333,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2271,(R Z6541 u94 94),Z2271,Z2271⟩,⟨(R u121 Z2976 121),(R Z7566 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4534 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u91 Z1597 91),Z5552,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6908,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3211,(R Z7755 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3613,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),Z5087,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,(R Z5736 u103 103),Z1931,Z1931⟩,⟨(R u114 Z2707 114),Z7146,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u4 Z347 4),Z3862,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1211,(R (R Z5247 u102 102) u103 103),Z1211,Z1211⟩,⟨Z2171,Z5846,Z2171,Z2171⟩,⟨Z2894,Z7425,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z581 68),Z4293,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1410,Z5374,Z1410,Z1410⟩,⟨Z2293,Z6724,Z2293,Z2293⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7637,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4586,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5582,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2472,Z6941,Z2472,Z2472⟩,⟨(R u96 Z3306 96),Z7797,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3378,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u114 Z908 114),Z4653,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1771,(R Z5673 u102 102),Z1771,Z1771⟩,⟨(R u114 Z2598 114),Z7001,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u68 Z173 68),Z3690,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1103,(R Z5145 u103 103),Z1103,Z1103⟩,⟨Z2042,Z5769,Z2042,Z2042⟩,⟨(R u117 Z2744 117),(R Z7214 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4127,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5276,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 Z2207 47),Z6145,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2920 57),(R Z7467 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4418,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1450,Z5402,Z1450,Z1450⟩,⟨Z2356,Z6833,Z2356,Z2356⟩,⟨Z3094,(R Z7677 u64 64),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4705,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),(R Z5700 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,(R Z7036 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z225,Z3762,Z225,Z225⟩,⟨Z1137,Z5170,Z1137,Z1137⟩,⟨(R u57 Z2086 57),Z5799,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2788 117),Z7295,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4212 u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1322,Z5297,Z1322,Z1322⟩,⟨Z2248,(R Z6453 u94 94),Z2248,Z2248⟩,⟨(R u121 Z2944 121),(R Z7512 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4510 u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1553,(R Z5535 u103 103),Z1553,Z1553⟩,⟨(R u47 Z2404 47),(R Z6883 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7734 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3581,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z5070,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),(R Z5722 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2691,Z7107,Z2691,Z2691⟩⟩,⟨⟨Z304,Z3829,Z304,Z304⟩,⟨Z1179,Z5200,Z1179,Z1179⟩,⟨Z2149,Z5829,Z2149,Z2149⟩,⟨(R u117 Z2845 117),(R Z7369 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4250,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1384 91),(R Z5354 u102 102),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2275,(R Z6556 u94 94),Z2275,Z2275⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7576,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨Z758,(R Z4542 u103 103),Z758,Z758⟩,⟨(R u96 Z1640 96),Z5558,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6915,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3259,(R (R Z7762 u64 64) u94 94),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3635,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),Z5106,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1942,(R Z5748 u103 103),Z1942,Z1942⟩,⟨(R u53 Z2721 53),(R Z7172 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3874,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1217 96),(R Z5256 u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2176,Z5850,Z2176,Z2176⟩,⟨Z2900,(R Z7433 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z589 68),Z4305,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5380,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u47 Z2306 47),Z6742,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R u121 Z3039 121),(R Z7644 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z859 u113 113),Z4594,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1692 65),Z5586,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z6953,Z2493,Z2493⟩,⟨(R u96 Z3310 96),(R Z7814 u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u27 27),Z4662,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1789,(R Z5678 u102 102),Z1789,Z1789⟩,⟨(R u114 Z2602 114),(R Z7008 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3726,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1118,Z5150,Z1118,Z1118⟩,⟨Z2052,Z5773,Z2052,Z2052⟩,⟨Z2753,(R Z7247 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),Z4154,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5283,Z1288,Z1288⟩,⟨Z2225,Z6260,Z2225,Z2225⟩,⟨(R u57 Z2927 57),Z7475,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4471 u102 102) u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1471,Z5415,Z1471,Z1471⟩,⟨Z2365,(R (R Z6847 u64 64) u94 94),Z2365,Z2365⟩,⟨Z3100,(R Z7688 u94 94),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3496,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4722,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),(R Z5705 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2659,(R Z7067 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R Z250 u14 14),Z3794,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1153,Z5175,Z1153,Z1153⟩,⟨(R u121 Z2115 121),Z5811,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2809 53),(R Z7306 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z479 78),Z4226,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1336 u94 94),Z5309,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2258,(R Z6489 u64 64),Z2258,Z2258⟩,⟨(R u57 Z2949 57),(R Z7522 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4518 u103 103),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u15 Z1573 15),(R Z5540 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6893,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨(R Z3181 u64 64),(R Z7739 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3586,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,(R Z5077 u103 103),Z1018,Z1018⟩,⟨(R u53 Z1879 53),(R Z5727 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 Z2696 114),(R Z7117 u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3835,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1186,Z5206,Z1186,Z1186⟩,⟨Z2158,Z5833,Z2158,Z2158⟩,⟨Z2875,(R Z7391 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z560 4),(R Z4272 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1388 91),(R Z5362 u102 102),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2280,(R (R Z6568 u64 64) u94 94),Z2280,Z2280⟩,⟨(R u57 Z3001 57),(R Z7591 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4550 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 Z1650 96),Z5564,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u47 Z2456 47),Z6923,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨(R u96 Z3294 96),(R Z7781 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3642,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1070,Z5113,Z1070,Z1070⟩,⟨Z1949,(R Z5752 u103 103),Z1949,Z1949⟩,⟨(R u53 Z2726 53),Z7179,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3878,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1223 96),(R Z5260 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2181,Z5867,Z2181,Z2181⟩,⟨Z2904,(R Z7443 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z599,(R Z4374 u102 102),Z599,Z599⟩,⟨(R u91 Z1424 91),Z5386,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2330,Z6787,Z2330,Z2330⟩,⟨Z3061,(R Z7648 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z885,Z4618,Z885,Z885⟩,⟨(R u65 Z1703 65),(R (R Z5658 u102 102) u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2497,Z6967,Z2497,Z2497⟩,⟨Z3331,(R Z7826 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z945 91),Z4670,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1805,(R Z5684 u102 102),Z1805,Z1805⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7018,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3732,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1126 u94 94),Z5156,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2076,Z5788,Z2076,Z2076⟩,⟨(R u53 Z2761 53),Z7260,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4178,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,Z5288,Z1302,Z1302⟩,⟨(R Z2237 u111 111),Z6316,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2931 121),(R Z7485 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4478 u102 102),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1496 u94 94),(R Z5523 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2384 78),(R Z6855 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3104,(R (R Z7696 u64 64) u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3506,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4732,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),(R Z5710 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2665 u113 113),(R Z7072 u94 94),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u78 Z256 78),Z3801,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1160,Z5186,Z1160,Z1160⟩,⟨(R u121 Z2123 121),Z5815,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2819 53),Z7337,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,Z4236,Z493,Z493⟩,⟨(R Z1340 u94 94),(R Z5329 u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2267,Z6509,Z2267,Z2267⟩,⟨(R u57 Z2956 57),Z7540,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4525 u103 103),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5547,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u47 Z2412 47),Z6902,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R Z3206 u94 94),(R (R Z7747 u64 64) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3593,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),Z5081,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),(R Z5731 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u114 Z2703 114),(R Z7128 u94 94),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3858,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),Z5228,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2163,Z5837,Z2163,Z2163⟩,⟨(R Z2883 u64 64),(R Z7410 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4282,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1392 91),(R Z5369 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2289,(R Z6669 u64 64),Z2289,Z2289⟩,⟨(R u57 Z3013 57),(R Z7617 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4570,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5569,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u47 Z2463 47),Z6935,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R u96 Z3299 96),Z7787,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3649,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1087,(R Z5131 u102 102),Z1087,Z1087⟩,⟨(R u47 Z1986 47),Z5759,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2732 53),Z7191,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3882,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,(R Z5265 u103 103),Z1235,Z1235⟩,⟨Z2185,(R Z5914 u94 94),Z2185,Z2185⟩,⟨Z2908,(R Z7449 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z633 78),Z4393,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1430 91),Z5392,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2346,Z6800,Z2346,Z2346⟩,⟨(R Z3075 u64 64),Z7656,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z890 u50 50),Z4624,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1723,(R (R Z5662 u102 102) u103 103),Z1723,Z1723⟩,⟨(R Z2502 u111 111),Z6973,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3352,(R Z7836 u64 64),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z901,Z4646,Z901,Z901⟩,⟨(R u114 Z1752 114),(R Z5669 u102 102),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6992 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3677,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1099,(R Z5138 u103 103),Z1099,Z1099⟩,⟨Z2033,Z5765,Z2033,Z2033⟩,⟨(R u117 Z2740 117),Z7198,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3954,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5273,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2194 47),Z6077,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2916 57),Z7457,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4414,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1439 96),Z5399,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2351,Z6820,Z2351,Z2351⟩,⟨Z3089,(R Z7672 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z961 91),Z4698,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1818,(R Z5690 u102 102),Z1818,Z1818⟩,⟨Z2623,Z7027,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3739,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1132,Z5165,Z1132,Z1132⟩,⟨(R Z2081 u103 103),Z5795,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2783 117),Z7279,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4198,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1313,Z5294,Z1313,Z1313⟩,⟨Z2242,(R Z6400 u64 64),Z2242,Z2242⟩,⟨(R u121 Z2938 121),Z7503,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4498 u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1507,(R Z5532 u103 103),Z1507,Z1507⟩,⟨(R Z2395 u102 102),(R Z6873 u64 64),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3548,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z5065,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R Z5717 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2684,Z7089,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z289 15),Z3826,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1172,Z5194,Z1172,Z1172⟩,⟨Z2136,Z5821,Z2136,Z2136⟩,⟨(R u117 Z2834 117),(R (R Z7361 u64 64) u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4244,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1377 91),Z5337,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2272,(R Z6545 u94 94),Z2272,Z2272⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7567,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4536 u103 103),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u96 Z1637 96),Z5555,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6910,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨(R Z3233 u64 64),(R Z7757 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3620,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z5103 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1935,(R Z5737 u103 103),Z1935,Z1935⟩,⟨Z2709,(R Z7151 u64 64),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z351 4),Z3866,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1212,(R Z5249 u102 102),Z1212,Z1212⟩,⟨Z2173,Z5847,Z2173,Z2173⟩,⟨Z2895,Z7428,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z583 68),Z4298,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5375,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2294,Z6725,Z2294,Z2294⟩,⟨(R u121 Z3036 121),Z7641,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4588,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5583,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2480 u64 64),Z6942,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3307,Z7801,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3380,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z911,Z4657,Z911,Z911⟩,⟨Z1782,(R Z5675 u102 102),Z1782,Z1782⟩,⟨(R u114 Z2599 114),Z7003,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3691,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1105,(R Z5146 u103 103),Z1105,Z1105⟩,⟨Z2044,Z5770,Z2044,Z2044⟩,⟨(R u117 Z2745 117),(R Z7228 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4142 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5277,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2219,(R Z6193 u94 94),Z2219,Z2219⟩,⟨(R u57 Z2921 57),Z7470,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4419,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1453,Z5410,Z1453,Z1453⟩,⟨Z2359,(R Z6838 u64 64),Z2359,Z2359⟩,⟨Z3095,(R Z7681 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4714,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),(R Z5701 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2647,Z7038,Z2647,Z2647⟩⟩,⟨⟨Z228,Z3763,Z228,Z228⟩,⟨Z1146,Z5171,Z1146,Z1146⟩,⟨(R u57 Z2089 57),Z5800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2806,(R Z7297 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z472 78),Z4214,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,Z5303,Z1328,Z1328⟩,⟨Z2253,(R Z6456 u94 94),Z2253,Z2253⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7513,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4512 u102 102),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),(R Z5537 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6884,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3158,(R Z7735 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3582,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z5071,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),(R Z5723 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u114 Z2693 114),(R Z7108 u94 94),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R Z328 u79 79),Z3830,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1180,Z5201,Z1180,Z1180⟩,⟨Z2151,Z5830,Z2151,Z2151⟩,⟨(R u117 Z2847 117),Z7383,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4251,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1385 91),(R Z5355 u102 102),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,(R Z6561 u94 94),Z2276,Z2276⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7577 u64 64),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4544 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1641 96),Z5559,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z6916 u64 64),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨(R Z3260 u111 111),(R (R Z7765 u64 64) u94 94),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3637,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),Z5107,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1945,(R Z5749 u103 103),Z1945,Z1945⟩,⟨(R u53 Z2722 53),Z7173,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3875,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1219 96),(R Z5257 u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2177,Z5851,Z2177,Z2177⟩,⟨Z2901,(R Z7434 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z590 68),Z4306,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),Z5381,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2313,(R Z6747 u64 64),Z2313,Z2313⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7645 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z864,Z4596,Z864,Z864⟩,⟨(R u65 Z1694 65),(R (R Z5653 u102 102) u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2494,(R Z6958 u64 64),Z2494,Z2494⟩,⟨Z3311,(R Z7817 u64 64),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,Z4664,Z940,Z940⟩,⟨Z1791,(R Z5679 u102 102),Z1791,Z1791⟩,⟨(R u114 Z2605 114),Z7009,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u1 Z186 1),Z3727,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1123 u94 94),Z5152,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2053,Z5785,Z2053,Z2053⟩,⟨(R u53 Z2755 53),(R Z7248 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4161,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1294,Z5284,Z1294,Z1294⟩,⟨Z2230,Z6304,Z2230,Z2230⟩,⟨(R u57 Z2928 57),(R Z7478 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4472 u102 102) u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1472,Z5416,Z1472,Z1472⟩,⟨Z2375,Z6848,Z2375,Z2375⟩,⟨Z3101,(R Z7691 u94 94),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4726,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),(R Z5706 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2660 u113 113),Z7068,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z251,Z3797,Z251,Z251⟩,⟨Z1154,Z5176,Z1154,Z1154⟩,⟨(R u121 Z2117 121),Z5812,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2810 53),(R Z7319 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z482,Z4228,Z482,Z482⟩,⟨(R Z1337 u94 94),Z5310,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2259,(R Z6492 u64 64),Z2259,Z2259⟩,⟨(R u57 Z2950 57),(R Z7525 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4520 u103 103),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5541 u103 103),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u47 Z2409 47),Z6895,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3182 u64 64),(R (R Z7740 u64 64) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3587,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z5078,Z1023,Z1023⟩,⟨(R u53 Z1885 53),(R Z5728 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2697,Z7119,Z2697,Z2697⟩⟩,⟨⟨Z334,Z3837,Z334,Z334⟩,⟨Z1192,Z5207,Z1192,Z1192⟩,⟨Z2159,Z5834,Z2159,Z2159⟩,⟨Z2878,(R Z7394 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),Z4274,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1389 91),(R Z5364 u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2281,Z6577,Z2281,Z2281⟩,⟨(R u57 Z3002 57),(R (R Z7596 u64 64) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4552 u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1651 96),Z5565,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u47 Z2458 47),Z6928,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3295,Z7782,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3644,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,Z5114,Z1076,Z1076⟩,⟨Z1978,Z5753,Z1978,Z1978⟩,⟨(R u53 Z2728 53),Z7183,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3879,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1226 96),(R Z5261 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2182,Z5870,Z2182,Z2182⟩,⟨Z2905,(R Z7444 u94 94),Z2905,Z2905⟩⟩,⟨⟨(R u15 Z615 15),(R Z4378 u103 103),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5387,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2342 u111 111),Z6789,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3072,(R Z7650 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R Z887 u50 50),Z4620,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1706 u113 113),(R (R Z5659 u102 102) u103 103),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2498,(R Z6970 u64 64),Z2498,Z2498⟩,⟨Z3337,(R Z7829 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z952 91),Z4672,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1813 u103 103),(R Z5685 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7021 u64 64),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3733,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1127 u94 94),Z5157,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2077 u102 102) u103 103),Z5789,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u53 Z2762 53),(R Z7264 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z4182,Z436,Z436⟩,⟨Z1305,Z5289,Z1305,Z1305⟩,⟨(R Z2238 u111 111),(R Z6348 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2933 121),(R Z7488 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4479 u102 102),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1497 u94 94),(R Z5524 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2386,(R Z6862 u64 64),Z2386,Z2386⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7704 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3531,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z5057,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),(R Z5713 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z7073,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z262 78),Z3803,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1161,Z5189,Z1161,Z1161⟩,⟨(R u121 Z2125 121),Z5816,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2820 53),Z7341,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4238,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1370 91),Z5330,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2268,(R Z6532 u64 64),Z2268,Z2268⟩,⟨(R u121 Z2973 121),(R Z7556 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4526 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5548,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u47 Z2413 47),Z6905,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3207 u94 94),(R Z7748 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3594,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u53 Z1039 53),Z5083,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5733 u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u114 Z2704 114),(R Z7131 u94 94),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u4 Z341 4),Z3859,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1207 u32 32),Z5231,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2164,Z5843,Z2164,Z2164⟩,⟨(R Z2885 u64 64),(R Z7422 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4285,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1393 91),(R Z5370 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2290,(R Z6672 u64 64),Z2290,Z2290⟩,⟨(R u121 Z3026 121),(R Z7622 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4574,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5570,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2465,(R Z6936 u94 94),Z2465,Z2465⟩,⟨(R u96 Z3300 96),(R Z7790 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3651,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1088,(R Z5134 u102 102),Z1088,Z1088⟩,⟨(R u47 Z1995 47),Z5760,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2735 53),(R Z7192 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3883,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),(R Z5266 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,(R Z5989 u94 94),Z2186,Z2186⟩,⟨Z2909,(R Z7451 u94 94),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z634 78),Z4406,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1431 96),Z5394,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2347 u111 111),(R Z6805 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3076,Z7658,Z3076,Z3076⟩⟩,⟨⟨(R u114 Z894 114),Z4629,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1734,(R Z5663 u102 102),Z1734,Z1734⟩,⟨(R Z2503 u111 111),Z6976,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3353,(R Z7839 u64 64),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u114 Z903 114),Z4647,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R Z1760 u102 102),(R Z5670 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6995 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3684,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1100,(R Z5141 u103 103),Z1100,Z1100⟩,⟨Z2038,Z5766,Z2038,Z2038⟩,⟨(R u117 Z2741 117),Z7200,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4122,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),Z5274,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2196 47),(R Z6100 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2917 57),Z7459,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4415,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1447,Z5400,Z1447,Z1447⟩,⟨Z2353,Z6823,Z2353,Z2353⟩,⟨Z3092,Z7673,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,Z4701,Z966,Z966⟩,⟨(R u4 Z1822 4),(R Z5691 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,(R Z7030 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3741,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1134,Z5168,Z1134,Z1134⟩,⟨(R Z2082 u102 102),Z5797,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7282 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4206 u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1316,Z5295,Z1316,Z1316⟩,⟨Z2243,(R Z6409 u94 94),Z2243,Z2243⟩,⟨(R u121 Z2940 121),Z7506,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4502 u102 102),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1509,(R Z5533 u103 103),Z1509,Z1509⟩,⟨(R u47 Z2402 47),(R Z6877 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7729 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3550,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z5066,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R Z5718 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2689 u50 50),(R Z7094 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u15 Z290 15),Z3827,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1176,(R Z5196 u102 102),Z1176,Z1176⟩,⟨Z2140,Z5822,Z2140,Z2140⟩,⟨(R u117 Z2836 117),Z7365,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z546,Z4246,Z546,Z546⟩,⟨(R u91 Z1379 91),Z5339,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2273,(R Z6549 u94 94),Z2273,Z2273⟩,⟨(R u121 Z2978 121),(R Z7568 u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z4538 u103 103),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u96 Z1638 96),Z5556,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u47 Z2418 47),Z6912,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3244,(R (R Z7758 u64 64) u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3632,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R Z5104 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,(R Z5745 u103 103),Z1937,Z1937⟩,⟨Z2710,(R Z7162 u64 64),Z2710,Z2710⟩⟩,⟨⟨(R u4 Z352 4),Z3868,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1213 96),(R Z5250 u102 102),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2174,Z5848,Z2174,Z2174⟩,⟨Z2896,Z7429,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z586 68),Z4302,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5378,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2295,(R Z6730 u64 64),Z2295,Z2295⟩,⟨(R u121 Z3037 121),(R Z7642 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4590,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5584,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2491,Z6944,Z2491,Z2491⟩,⟨(R u96 Z3308 96),(R Z7807 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3382,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z4658,Z917,Z917⟩,⟨Z1787,(R Z5676 u102 102),Z1787,Z1787⟩,⟨(R u114 Z2600 114),Z7004,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨Z175,Z3710,Z175,Z175⟩,⟨Z1114,(R Z5147 u103 103),Z1114,Z1114⟩,⟨Z2046,Z5771,Z2046,Z2046⟩,⟨(R u117 Z2751 117),Z7232,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4146 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5278,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6236,Z2223,Z2223⟩,⟨(R u57 Z2922 57),(R Z7473 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4469 u102 102) u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1469,Z5411,Z1469,Z1469⟩,⟨Z2360,(R Z6839 u94 94),Z2360,Z2360⟩,⟨Z3098,(R Z7684 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4718,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z5703 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,(R Z7052 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z244,Z3784,Z244,Z244⟩,⟨Z1151,Z5173,Z1151,Z1151⟩,⟨(R u57 Z2102 57),Z5801,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),Z7298,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z473 78),Z4218,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1330,Z5306,Z1330,Z1330⟩,⟨Z2254,Z6469,Z2254,Z2254⟩,⟨Z2946,Z7516,Z2946,Z2946⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4514 u103 103),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1568,(R Z5538 u103 103),Z1568,Z1568⟩,⟨(R u47 Z2406 47),Z6886,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3179 u64 64),(R Z7736 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3583,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z5072,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,(R Z5724 u103 103),Z1871,Z1871⟩,⟨(R u114 Z2694 114),Z7109,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3831,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1181,Z5203,Z1181,Z1181⟩,⟨Z2154,Z5831,Z2154,Z2154⟩,⟨(R Z2857 u103 103),Z7384,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4266 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1386 91),(R Z5356 u102 102),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2278,(R Z6564 u94 94),Z2278,Z2278⟩,⟨(R u121 Z2982 121),Z7586,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4546 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1642 96),Z5562,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2454,Z6917,Z2454,Z2454⟩,⟨(R Z3261 u111 111),(R (R Z7768 u64 64) u94 94),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z5108,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1947,(R Z5750 u103 103),Z1947,Z1947⟩,⟨(R u53 Z2724 53),Z7176,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3876,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1221,(R Z5258 u103 103),Z1221,Z1221⟩,⟨Z2178,Z5852,Z2178,Z2178⟩,⟨Z2902,Z7438,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z592 68),Z4307,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5382,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2320,Z6756,Z2320,Z2320⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7646 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z869,Z4601,Z869,Z869⟩,⟨(R u65 Z1698 65),(R (R Z5654 u102 102) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6964,Z2495,Z2495⟩,⟨Z3317,Z7819,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),Z4665,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1793,(R Z5680 u102 102),Z1793,Z1793⟩,⟨(R u114 Z2606 114),Z7010,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u1 Z193 1),Z3729,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1124 u94 94),Z5154,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2055,Z5786,Z2055,Z2055⟩,⟨(R u53 Z2756 53),(R Z7251 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4169,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,Z5285,Z1299,Z1299⟩,⟨Z2235,(R Z6309 u94 94),Z2235,Z2235⟩,⟨(R u57 Z2929 57),Z7479,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4474 u102 102),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1473,Z5417,Z1473,Z1473⟩,⟨(R u78 Z2378 78),Z6850,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3102,(R Z7692 u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3500,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4727,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),(R Z5707 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2661 u113 113),Z7070,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R Z253 u14 14),Z3799,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1156,Z5177,Z1156,Z1156⟩,⟨(R u121 Z2119 121),Z5813,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2817 53),Z7332,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z485 78),Z4233,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1338,Z5311,Z1338,Z1338⟩,⟨Z2264,(R Z6493 u94 94),Z2264,Z2264⟩,⟨(R u57 Z2952 57),(R (R Z7530 u64 64) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4522 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1581 96),Z5543,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z6900 u64 64),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3183,(R Z7742 u94 94),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3589,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),Z5079,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1893,(R Z5729 u103 103),Z1893,Z1893⟩,⟨Z2698,Z7122,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z335 4),Z3840,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1195,(R Z5224 u103 103),Z1195,Z1195⟩,⟨Z2161,Z5835,Z2161,Z2161⟩,⟨(R Z2880 u64 64),Z7400,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4275,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1390 91),(R Z5365 u103 103),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2285,Z6581,Z2285,Z2285⟩,⟨(R u57 Z3010 57),Z7601,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4560,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 Z1652 96),Z5567,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u47 Z2459 47),(R Z6931 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R u96 Z3297 96),Z7783,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3645,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1079,(R (R Z5127 u102 102) u103 103),Z1079,Z1079⟩,⟨(R u47 Z1982 47),Z5754,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2729 53),(R Z7187 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3880,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1228 96),(R Z5263 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2183,Z5871,Z2183,Z2183⟩,⟨Z2906,(R Z7447 u94 94),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z631 78),(R Z4380 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5389,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2344 u111 111),(R Z6792 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3073 u64 64),(R (R Z7651 u64 64) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z888 u50 50),Z4621,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1712,(R (R Z5660 u102 102) u103 103),Z1712,Z1712⟩,⟨Z2499,Z6971,Z2499,Z2499⟩,⟨Z3341,(R Z7832 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z954 91),Z4693,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1814 u103 103),(R Z5686 u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7022,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3735,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1128 u94 94),Z5158,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2078 u102 102) u103 103),Z5792,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u53 Z2763 53),Z7274,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z4185,Z440,Z440⟩,⟨Z1308,Z5290,Z1308,Z1308⟩,⟨Z2239,Z6353,Z2239,Z2239⟩,⟨(R u121 Z2934 121),(R Z7500 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4485 u102 102),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1498 u94 94),(R Z5525 u102 102),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u78 Z2387 78),Z6863,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7706,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3534,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z5059,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R Z5714 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,(R Z7081 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u78 Z268 78),Z3806,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1162,Z5190,Z1162,Z1162⟩,⟨(R u121 Z2126 121),Z5818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2821 53),(R Z7342 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z523,Z4240,Z523,Z523⟩,⟨(R u91 Z1372 91),Z5331,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2269,(R Z6533 u94 94),Z2269,Z2269⟩,⟨(R u121 (R u114 Z2974 114) 121),(R Z7560 u64 64),(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4528 u103 103),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u96 Z1588 96),Z5550,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6906,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R Z3208 u94 94),(R (R Z7753 u64 64) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3595,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1041 53),Z5085,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1926,(R Z5734 u103 103),Z1926,Z1926⟩,⟨(R u114 Z2705 114),(R (R Z7136 u64 64) u94 94),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3860,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),Z5233,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2166,Z5844,Z2166,Z2166⟩,⟨Z2890,Z7423,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z577 68),Z4286,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R Z5371 u103 103),Z1394,Z1394⟩,⟨Z2291,Z6716,Z2291,Z2291⟩,⟨(R u121 Z3027 121),(R Z7632 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4578,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5571,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2467,Z6937,Z2467,Z2467⟩,⟨(R u96 Z3303 96),(R Z7793 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3670,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1090,(R Z5135 u102 102),Z1090,Z1090⟩,⟨Z2000,Z5761,Z2000,Z2000⟩,⟨(R u53 Z2736 53),Z7193,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z384,Z3884,Z384,Z384⟩,⟨(R u57 Z1254 57),(R Z5267 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2187,Z6000,Z2187,Z2187⟩,⟨Z2910,(R (R Z7452 u64 64) u94 94),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z635 78),Z4408,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1432 96),Z5395,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2348,Z6812,Z2348,Z2348⟩,⟨Z3083,(R Z7659 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z895,Z4634,Z895,Z895⟩,⟨(R Z1735 u50 50),(R Z5664 u102 102),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2504 u111 111),Z6978,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3355,(R Z7842 u64 64),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3376,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u114 Z905 114),Z4648,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1765,(R Z5671 u102 102),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7000 u64 64) u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3689,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,(R Z5144 u103 103),Z1101,Z1101⟩,⟨Z2040,Z5767,Z2040,Z2040⟩,⟨(R u117 Z2743 117),(R Z7201 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4125,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5275,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,(R Z6129 u94 94),Z2198,Z2198⟩,⟨(R u57 Z2918 57),(R Z7460 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4417,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1448,Z5401,Z1448,Z1448⟩,⟨Z2354,(R Z6828 u64 64),Z2354,Z2354⟩,⟨Z3093,Z7674,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z4703,Z970,Z970⟩,⟨(R u4 Z1825 4),(R Z5692 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,(R Z7033 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3756,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,Z5169,Z1135,Z1135⟩,⟨Z2083,Z5798,Z2083,Z2083⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7286 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z464,(R Z4210 u103 103),Z464,Z464⟩,⟨Z1317,Z5296,Z1317,Z1317⟩,⟨Z2245,Z6425,Z2245,Z2245⟩,⟨(R u121 Z2941 121),(R Z7511 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4506 u102 102),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1518,(R Z5534 u103 103),Z1518,Z1518⟩,⟨(R u47 Z2403 47),(R Z6880 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7732 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3566,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z5068,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),(R Z5721 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2690 u50 50),(R Z7106 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u15 Z301 15),Z3828,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1177,(R Z5197 u103 103),Z1177,Z1177⟩,⟨Z2147,Z5828,Z2147,Z2147⟩,⟨(R u117 Z2843 117),Z7366,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4249,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1381 91),(R (R Z5352 u102 102) u103 103),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2274,(R Z6553 u94 94),Z2274,Z2274⟩,⟨(R u121 Z2979 121),Z7574,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z4540 u103 103),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u96 Z1639 96),Z5557,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6913,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨(R Z3258 u111 111),(R Z7759 u94 94),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3633,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),Z5105,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1939,(R Z5747 u103 103),Z1939,Z1939⟩,⟨Z2717,(R Z7169 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z353 4),Z3873,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),(R Z5251 u102 102),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2175,Z5849,Z2175,Z2175⟩,⟨Z2898,Z7432,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z587 68),Z4303,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u27 27),Z5379,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2299 47),(R Z6738 u94 94),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7643 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4593,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5585,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2492,(R Z6945 u64 64),Z2492,Z2492⟩,⟨(R u96 Z3309 96),(R Z7811 u64 64),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3385,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z924,Z4660,Z924,Z924⟩,⟨Z1788,(R Z5677 u102 102),Z1788,Z1788⟩,⟨(R u114 Z2601 114),Z7005,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3712,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1115,Z5149,Z1115,Z1115⟩,⟨Z2047,Z5772,Z2047,Z2047⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7237 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4150,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5282,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z6253 u94 94),Z2224,Z2224⟩,⟨(R u57 Z2926 57),Z7474,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4470 u102 102) u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1470,Z5414,Z1470,Z1470⟩,⟨Z2362,(R Z6842 u94 94),Z2362,Z2362⟩,⟨Z3099,(R Z7687 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4720,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),(R Z5704 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,Z7056,Z2649,Z2649⟩⟩,⟨⟨(R Z249 u14 14),Z3789,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1152,Z5174,Z1152,Z1152⟩,⟨(R u121 Z2112 121),Z5808,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2808 53),Z7302,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4222,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1335 u94 94),Z5308,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2256,Z6471,Z2256,Z2256⟩,⟨(R u57 Z2947 57),(R Z7521 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4516 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1569 15),(R Z5539 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u47 Z2407 47),Z6889,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3180 u64 64),(R Z7737 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3585,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5076 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),(R Z5725 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u114 Z2695 114),Z7112,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3833,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1182,Z5205,Z1182,Z1182⟩,⟨Z2157,Z5832,Z2157,Z2157⟩,⟨Z2859,(R Z7387 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z557 4),(R Z4270 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1387 91),(R Z5361 u102 102),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2279,(R (R Z6565 u64 64) u94 94),Z2279,Z2279⟩,⟨(R u57 Z3000 57),(R Z7587 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4548 u103 103),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1649 96),Z5563,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u47 Z2455 47),(R Z6922 u94 94),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨(R Z3263 u111 111),Z7778,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3641,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z5112,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1948,(R Z5751 u103 103),Z1948,Z1948⟩,⟨(R u53 Z2725 53),(R Z7178 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3877,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),(R Z5259 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2180,Z5866,Z2180,Z2180⟩,⟨Z2903,Z7442,Z2903,Z2903⟩⟩,⟨⟨Z595,Z4310,Z595,Z595⟩,⟨(R u91 Z1423 91),Z5383,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2328,(R Z6763 u64 64),Z2328,Z2328⟩,⟨Z3052,(R Z7647 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z875,Z4606,Z875,Z875⟩,⟨(R u65 Z1700 65),(R (R Z5656 u102 102) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2496,Z6965,Z2496,Z2496⟩,⟨Z3319,(R Z7822 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z943 u27 27),Z4666,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1799,(R Z5683 u102 102),Z1799,Z1799⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7015 u64 64),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3730,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,Z5155,Z1125,Z1125⟩,⟨Z2073,Z5787,Z2073,Z2073⟩,⟨(R u53 Z2757 53),(R (R Z7256 u64 64) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4174,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,Z5287,Z1300,Z1300⟩,⟨(R Z2236 u111 111),Z6313,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2930 121),(R Z7482 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4477 u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1495 u94 94),(R (R Z5521 u102 102) u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2381 78),Z6852,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3103,(R Z7693 u94 94),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4730,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),(R Z5709 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2663 u113 113),Z7071,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R Z254 u14 14),Z3800,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1157,Z5185,Z1157,Z1157⟩,⟨(R u121 Z2121 121),Z5814,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),(R Z7333 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z490,Z4234,Z490,Z490⟩,⟨(R Z1339 u94 94),Z5312,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2266,(R Z6496 u94 94),Z2266,Z2266⟩,⟨(R u57 Z2953 57),(R Z7538 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4524 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1583 96),Z5544,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6901,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨(R Z3184 u64 64),(R Z7744 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3591,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1032 53),Z5080,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),(R Z5730 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2699,Z7126,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z339 4),Z3854,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1198,Z5226,Z1198,Z1198⟩,⟨Z2162,Z5836,Z2162,Z2162⟩,⟨(R Z2881 u64 64),(R Z7401 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4278,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1391 91),(R Z5366 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2287,(R Z6600 u64 64),Z2287,Z2287⟩,⟨(R u57 Z3011 57),(R Z7604 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4569,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5568,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u47 Z2461 47),Z6934,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3298,(R Z7786 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3647,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1081,(R Z5130 u102 102),Z1081,Z1081⟩,⟨Z1984,Z5758,Z1984,Z1984⟩,⟨(R u53 Z2731 53),Z7190,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3881,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1231,(R Z5264 u103 103),Z1231,Z1231⟩,⟨Z2184,Z5872,Z2184,Z2184⟩,⟨Z2907,(R Z7448 u94 94),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z632 78),Z4386,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5390,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R Z2345 u111 111),Z6797,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3074 u64 64),Z7655,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z889 u50 50),Z4622,(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1717,(R (R Z5661 u102 102) u103 103),Z1717,Z1717⟩,⟨(R Z2501 u111 111),(R Z6972 u94 94),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3351,Z7833,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3424,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z956,Z4694,Z956,Z956⟩,⟨Z1815,(R Z5688 u102 102),Z1815,Z1815⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7023,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3737,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,Z5162,Z1129,Z1129⟩,⟨(R (R Z2079 u102 102) u103 103),Z5793,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7277 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z450,Z4186,Z450,Z450⟩,⟨Z1310,Z5291,Z1310,Z1310⟩,⟨(R Z2240 u111 111),(R Z6361 u94 94),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2935 121),Z7501,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4486 u102 102),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1499,(R Z5528 u102 102),Z1499,Z1499⟩,⟨(R u78 Z2390 78),(R Z6868 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7711 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3540,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5061 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R Z5715 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2675,Z7083,Z2675,Z2675⟩⟩,⟨⟨(R Z277 u102 102),Z3808,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1163,Z5191,Z1163,Z1163⟩,⟨(R u121 Z2128 121),Z5819,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2822 53),(R Z7352 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u91 Z529 91),Z4242,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1373 91),Z5332,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2270,(R Z6537 u94 94),Z2270,Z2270⟩,⟨(R u121 Z2975 121),(R Z7563 u64 64),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z4533 u103 103),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u91 Z1592 91),Z5551,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u47 Z2415 47),(R Z6907 u94 94),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3209 u94 94),(R Z7754 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3596,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1053 117),Z5086,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,(R Z5735 u103 103),Z1928,Z1928⟩,⟨(R u114 Z2706 114),(R Z7144 u64 64),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),Z5234,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2167,Z5845,Z2167,Z2167⟩,⟨Z2892,(R Z7424 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z580 68),Z4287,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1409,(R Z5372 u103 103),Z1409,Z1409⟩,⟨Z2292,Z6722,Z2292,Z2292⟩,⟨(R u121 Z3028 121),(R Z7633 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4579,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1657 96),Z5580,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2469,Z6940,Z2469,Z2469⟩,⟨(R u96 Z3305 96),(R Z7796 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3672,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1093,(R Z5136 u102 102),Z1093,Z1093⟩,⟨Z2030,Z5763,Z2030,Z2030⟩,⟨(R u117 Z2737 117),Z7196,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5269,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2188,(R Z6028 u64 64),Z2188,Z2188⟩,⟨Z2911,Z7455,Z2911,Z2911⟩⟩,⟨⟨(R Z651 u79 79),Z4412,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1433 96),Z5396,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2349,(R Z6817 u64 64),Z2349,Z2349⟩,⟨Z3086,Z7661,Z3086,Z3086⟩⟩,⟨⟨(R u114 Z897 114),Z4642,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1736 u50 50),(R Z5665 u102 102),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2505 u111 111),(R Z6981 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3357,(R Z7845 u64 64),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30344 ok30344)
