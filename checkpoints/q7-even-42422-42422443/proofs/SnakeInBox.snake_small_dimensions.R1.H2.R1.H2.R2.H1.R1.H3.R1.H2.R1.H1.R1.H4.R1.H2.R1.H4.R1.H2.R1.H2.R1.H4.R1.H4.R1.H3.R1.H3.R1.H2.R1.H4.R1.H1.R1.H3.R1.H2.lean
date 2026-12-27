import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s39436 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2007221) (lf 8117540271112959230008) (lf 90117)) (node (lf 99517145063587) (lf 12080685108) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564847) (lf 139654889193596) (lf 1564847) (lf 1564847)) (node (lf 123159866572952) (lf 140750239850558) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 1384581) (lf 3293443) (lf 8560289168072744091736) (lf 1384581)) (node (lf 26941055082509) (lf 1135002772669693998) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 7896125296833490157620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332690018337) (lf 8117315068041846112270) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14027071633) (lf 3424565) (lf 14027071633) (lf 14027071633)) (node (lf 11879702697) (lf 1080981567373705302) (lf 11879702697) (lf 11879702697)) (node (lf 14966989003) (lf 1135019264605880396) (lf 14966989003) (lf 14966989003)) (node (lf 62129454243881) (lf 1153018271696814102) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1270064576834265098) (lf 3162463) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 66524279119913) (lf 112162266251316) (lf 66524279119913) (lf 66524279119913)) (node (lf 64327403610133) (lf 720658410395402262) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718439) (lf 1153043561135718432) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1597573) (lf 13872496543863466164280) (lf 8560226102284798001212) (lf 1597573)) (node (lf 11342766243) (lf 14362402902) (lf 11342766243) (lf 11342766243)) (node (lf 12685090993) (lf 9371864818334892130348) (lf 12685090993) (lf 12685090993)) (node (lf 122610245001371) (lf 5903597691702104670220) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 9597722763) (lf 3326221) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1144013270325116980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399365) (lf 8265123228703135580212) (lf 14027399365) (lf 14027399365)) (node (lf 141302345490641) (lf 8117540248023215046670) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 12013756563) (lf 3162431) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 1144034161180262490) (lf 12148170915) (lf 12148170915)) (node (lf 1071978770662473870) (lf 1144040757645852756) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 909411) (lf 1153018271965249562) (lf 909411) (lf 909411))) (node (node (lf 14832328845) (lf 3260777) (lf 14832328845) (lf 14832328845)) (node (lf 33539064487963) (lf 131953878499386) (lf 33539064487963) (lf 33539064487963)) (node (lf 103366625961301253300994070) (lf 747685505717813280) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419363537) (lf 1153043561404153892) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1155205) (lf 14020088513050138345532) (lf 8191327250706466537534) (lf 1155205)) (node (lf 7046832169) (lf 16107233392) (lf 7046832169) (lf 7046832169)) (node (lf 1597507) (lf 9371981911925203976236) (lf 1597507) (lf 1597507)) (node (lf 68725718556749) (lf 1153009474932572172) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 11610988683) (lf 3277079) (lf 11610988683) (lf 11610988683)) (node (lf 91277957880799342247591950) (lf 1035940073407561804) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1794251) (lf 102262635135034) (lf 1794251) (lf 1794251)) (node (lf 9445746397716005126304) (lf 1153009475469443092) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1252047976952643590) (lf 3391821) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 33538661720085) (lf 1144046255808168048) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101206729) (lf 9372081014206750490710) (lf 15101206729) (lf 15101206729)) (node (lf 2056395) (lf 1153011675298037792) (lf 2056395) (lf 2056395))) (node (node (lf 990895282450497676) (lf 3424627) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224227823600260169882) (lf 15435874388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804116066455) (lf 846767996055027750) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445818464106941382832) (lf 1153040263003439142) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 204805) (lf 141304358887647) (lf 8191327255104513048646) (lf 204805)) (node (lf 3959808043) (lf 963864887317676076) (lf 3959808043) (lf 3959808043)) (node (lf 13758931139) (lf 981880384332185646) (lf 13758931139) (lf 13758931139)) (node (lf 69825364451415) (lf 1153040261258608652) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 3288473615) (lf 3309861) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 126452763508820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 1144016568390189114) (lf 112713566560397) (lf 112713566560397)) (node (lf 134156257886372) (lf 8191201126827155750932) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 10805780631) (lf 3490135) (lf 10805780631) (lf 10805780631)) (node (lf 12819308695) (lf 11543707692) (lf 12819308695) (lf 12819308695)) (node (lf 5704933443) (lf 1144052852273938552) (lf 5704933443) (lf 5704933443)) (node (lf 1941709) (lf 7674701306558673305632) (lf 1941709) (lf 1941709))) (node (node (lf 2617548835) (lf 3441021) (lf 2617548835) (lf 2617548835)) (node (lf 12685058221) (lf 138553095848026) (lf 12685058221) (lf 12685058221)) (node (lf 53332287332377) (lf 936852083230507068) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056439) (lf 1153035865627951152) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 155655) (lf 8121147479) (lf 1153049060304551992) (lf 155655)) (node (lf 99517413531813) (lf 12483338298) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 7527082324569524437036) (lf 17114325179) (lf 17114325179)) (node (lf 52232909840411) (lf 1130525566220091472) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1646737) (lf 3383707) (lf 1153049062720471132) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 918833289090400308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286983) (lf 9298077846437966217268) (lf 5973286983) (lf 5973286983)) (node (lf 53332555735073) (lf 1153018271159943182) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1543675923) (lf 3227961) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 1135024762768031830) (lf 11879686289) (lf 11879686289)) (node (lf 16040845521) (lf 1135024762163740756) (lf 16040845521) (lf 16040845521)) (node (lf 13282196222757367775272) (lf 1153025968278323222) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14698111115) (lf 3342687) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289616048152) (lf 123157382692916) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 102762974726248130400632852) (lf 1130517865746268182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718383) (lf 6936768495413189017636) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1597575) (lf 1040507) (lf 1153040264479834172) (lf 1597575)) (node (lf 15503515811) (lf 14630838362) (lf 15503515811) (lf 15503515811)) (node (lf 17248526513) (lf 94566053740588) (lf 17248526513) (lf 17248526513)) (node (lf 9224362949183415074970) (lf 1152999579327774732) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 10403045515) (lf 3260687) (lf 10403045515) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 102263507550266) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077641) (lf 8855446060660679245876) (lf 15638077641) (lf 15638077641)) (node (lf 141302345474265) (lf 1153042460416114702) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466515) (lf 1144037459580928096) (lf 1466515) (lf 1466515)) (node (lf 62128917192781) (lf 139646433427540) (lf 62128917192781) (lf 62128917192781)) (node (lf 811083) (lf 1153024869035114522) (lf 811083) (lf 811083))) (node (node (lf 14832378005) (lf 3391851) (lf 14832378005) (lf 14832378005)) (node (lf 32439015923739) (lf 13690896460) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511432038389123694614) (lf 1130506871300915232) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856689) (lf 8560081975002093977638) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1105927) (lf 139104664395965) (lf 1153049060707205182) (lf 1105927)) (node (lf 12416524455) (lf 16912523388) (lf 12416524455) (lf 12416524455)) (node (lf 13624713411) (lf 8043591159733843034158) (lf 13624713411) (lf 13624713411)) (node (lf 15101305051) (lf 7674638245168773726220) (lf 15101305051) (lf 15101305051))) (node (node (lf 13758734477) (lf 3195163) (lf 13758734477) (lf 13758734477)) (node (lf 105015240155307) (lf 1080976068271767559) (lf 105015240155307) (lf 105015240155307)) (node (lf 1679437) (lf 8855401027962940342330) (lf 1679437) (lf 1679437)) (node (lf 811075) (lf 1153012774004375572) (lf 811075) (lf 811075))) (node (node (lf 1253401) (lf 3244369) (lf 1253401) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 1144052852743716988) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16174948497) (lf 9371954915616207143002) (lf 16174948497) (lf 16174948497)) (node (lf 1941613) (lf 8117360113933724549152) (lf 1941613) (lf 1941613))) (node (node (lf 1297089471455625232) (lf 3252619) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860077) (lf 17046683732) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076770979996205891734) (lf 140749300326448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958547) (lf 8560118009296671146032) (lf 958547) (lf 958547)))) (node (node (node (lf 598033) (lf 9408965512754617893054) (lf 1153049061244076102) (lf 598033)) (node (lf 11745468587) (lf 1135001673023848492) (lf 11745468587) (lf 11745468587)) (node (lf 56630687883331) (lf 9298194936729743179822) (lf 56630687883331) (lf 56630687883331)) (node (lf 15101321431) (lf 1153049057351761932) (lf 15101321431) (lf 15101321431))) (node (node (lf 5435957261) (lf 3260711) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 8053751815) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 1080976068271833164) (lf 114912724033677) (lf 114912724033677)) (node (lf 108203214782563847118798918) (lf 8117540251321749930004) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12416393365) (lf 3277145) (lf 12416393365) (lf 12416393365)) (node (lf 12013854871) (lf 102266258800686) (lf 12013854871) (lf 12013854871)) (node (lf 6107586579) (lf 1130517865075179532) (lf 6107586579) (lf 6107586579)) (node (lf 15906480301) (lf 1153025968949411872) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476967587) (lf 3359103) (lf 11476967587) (lf 11476967587)) (node (lf 16980091053) (lf 15033368672) (lf 16980091053) (lf 16980091053)) (node (lf 66526963769369) (lf 990895278759051324) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056371) (lf 1153043562209460272) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 548875) (lf 17114783975) (lf 8117450201319434911804) (lf 548875)) (node (lf 6641602578041397330052) (lf 13691297868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819341473) (lf 7527109346167288709164) (lf 12819341473) (lf 12819341473)) (node (lf 104576584825608357357895706) (lf 999917871176597592) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 7379454317793767374980) (lf 3260681) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460059277) (lf 981883683739484212) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047028805) (lf 98964100251700) (lf 7047028805) (lf 7047028805)) (node (lf 12986944728738600452128) (lf 1153024868229808142) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 3422740499) (lf 3359035) (lf 3422740499) (lf 3422740499)) (node (lf 16174686353) (lf 1008926172358901850) (lf 16174686353) (lf 16174686353)) (node (lf 14966939791) (lf 1080983764853276756) (lf 14966939791) (lf 14966939791)) (node (lf 132506789404873) (lf 1153040261929697302) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805797013) (lf 3473761) (lf 10805797013) (lf 10805797013)) (node (lf 12416622745) (lf 138550545711156) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 846761398985261082) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 7969840206738331500580) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1335443) (lf 2089211) (lf 1153049060572987452) (lf 1335443)) (node (lf 2751782949) (lf 15033491552) (lf 2751782949) (lf 2751782949)) (node (lf 17248493729) (lf 963864886311043116) (lf 17248493729) (lf 17248493729)) (node (lf 53332555817037) (lf 7231790286609372577804) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 13624369291) (lf 3195157) (lf 13624369291) (lf 13624369291)) (node (lf 26941189349391) (lf 1135009369739460666) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107537483) (lf 9298239976024551850036) (lf 6107537483) (lf 6107537483)) (node (lf 141302345474209) (lf 6789077440436839301140) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10182981059645284720644) (lf 3293509) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538930286643) (lf 126452897874022) (lf 33538930286643) (lf 33538930286643)) (node (lf 12396644407632368042000) (lf 9371927891819419615318) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 109412288176133264657432618) (lf 1153035864151556122) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12684796045) (lf 3375473) (lf 12684796045) (lf 12684796045)) (node (lf 94905178115550791936065562) (lf 126457528238156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881991) (lf 972865487086747680) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419314385) (lf 1153024869840420902) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 581639) (lf 9445872513899808129212) (lf 1153035866970128452) (lf 581639)) (node (lf 15637749925) (lf 17046741118) (lf 15637749925) (lf 15637749925)) (node (lf 945866985711370435) (lf 918829989548884014) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15101305037) (lf 7969840193544191967244) (lf 15101305037) (lf 15101305037))) (node (node (lf 9961448974183116652550) (lf 3211553) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155279) (lf 1135019265344110668) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132727140365) (lf 8855419042361449857082) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443580613) (lf 1153018271562596372) (lf 16443580613) (lf 16443580613))) (node (node (lf 5972893719) (lf 3391829) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 102266124582956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556881) (lf 1144034160576233562) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389501005) (lf 8117396142730743578656) (lf 8389501005) (lf 8389501005))) (node (node (lf 1297089471455625232) (lf 3449251) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107381) (lf 131955757547606) (lf 12685107381) (lf 12685107381)) (node (lf 53332287348821) (lf 1130517868027969592) (lf 53332287348821) (lf 53332287348821)) (node (lf 974899) (lf 1153024870511509552) (lf 974899) (lf 974899)))) (node (node (node (lf 79791760605869320014184452) (lf 17249050865) (lf 1153040265822011472) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 918829990421299246) (lf 11745452195) (lf 11745452195)) (node (lf 12027736550504451858438) (lf 7527109350565335220276) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 17114587355) (lf 1153003977508569102) (lf 17114587355) (lf 17114587355))) (node (node (lf 9731956877) (lf 3457325) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688721) (lf 139646433132549) (lf 62125695688721) (lf 62125695688721)) (node (lf 121509793800333) (lf 8265123241897275113548) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108608413863) (lf 1153049057888632852) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14564139161) (lf 3391835) (lf 14564139161) (lf 14564139161)) (node (lf 16577257623) (lf 119858445107246) (lf 16577257623) (lf 16577257623)) (node (lf 14698569923) (lf 1130491476929937422) (lf 14698569923) (lf 14698569923)) (node (lf 7584210991) (lf 8117504229121800667168) (lf 7584210991) (lf 7584210991))) (node (node (lf 801734203301724323) (lf 3473791) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 16980091053) (lf 15436021862) (lf 16980091053) (lf 16980091053)) (node (lf 103972048137830297449857048) (lf 1044938474623098940) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389599349) (lf 1153024871048380472) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023655) (lf 1153030368875036732) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1106004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248542905) (lf 8043699245025388494892) (lf 17248542905) (lf 17248542905)) (node (lf 122610379350219) (lf 1130525567025397852) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1812062219) (lf 3195149) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 98964972961844) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 8265105214304626065460) (lf 13490512069) (lf 13490512069)) (node (lf 123710025212065) (lf 8117459183229922230286) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 14161191059) (lf 3506491) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 119855828107354) (lf 3959840803) (lf 3959840803)) (node (lf 999913480043151502) (lf 1135030259721961556) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 909421) (lf 1153049058022850582) (lf 909421) (lf 909421))) (node (node (lf 10403094669) (lf 3408231) (lf 10403094669) (lf 10403094669)) (node (lf 12416622745) (lf 117660227125306) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254343) (lf 1130525562596212762) (lf 65426915254343) (lf 65426915254343)) (node (lf 13577312605488242360368) (lf 1153030367264423972) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 106501) (lf 68727329366109) (lf 8117504245614475083838) (lf 106501)) (node (lf 3288670245) (lf 15436144742) (lf 3288670245) (lf 3288670245)) (node (lf 1153025970829459616) (lf 9371927868729675431980) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 68725718605901) (lf 1153006176397639692) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 9887797105876965343236) (lf 3326229) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 25841409253391) (lf 963882479369502796) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980291) (lf 918836584202731578) (lf 13758980291) (lf 13758980291)) (node (lf 141302345375905) (lf 6051252713483388846100) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1237015) (lf 3227975) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 1144040758250029158) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027432137) (lf 9298194958719975735382) (lf 14027432137) (lf 14027432137)) (node (lf 1941675) (lf 1153043560733065242) (lf 1941675) (lf 1941675))) (node (node (lf 846764701211852940) (lf 3482023) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150620029098) (lf 139651667968076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311441649815) (lf 1130531060557086752) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818464107210014928) (lf 1153030367398641702) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1630343) (lf 14093884496544902529086) (lf 1153042464039993412) (lf 1630343)) (node (lf 8560118009301034123428) (lf 810742499852582956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926090784102505085681668) (lf 1144009971320127534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 1153029266142167052) (lf 1826911) (lf 1826911))) (node (node (lf 783705509597364358) (lf 3522851) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 96218744414351) (lf 117656804573268) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 8855446063959214129210) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 134156258181316) (lf 1153022669609173012) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 3825475609) (lf 3359063) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 119858310889516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855446076609772716176) (lf 9298240000213807661152) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980517101) (lf 7969840204539308245024) (lf 16980517101) (lf 16980517101))) (node (node (lf 15100813457) (lf 3219847) (lf 15100813457) (lf 15100813457)) (node (lf 12685107381) (lf 123159932829786) (lf 12685107381) (lf 12685107381)) (node (lf 66526426882121) (lf 140754334187576) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023669) (lf 1153029268558086192) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1384583) (lf 3162371) (lf 1153049061915164752) (lf 1384583)) (node (lf 12550758539) (lf 981880385338818606) (lf 12550758539) (lf 12550758539)) (node (lf 14430036163) (lf 8855274923874838855732) (lf 14430036163) (lf 14430036163)) (node (lf 53332690051161) (lf 8560009904213916385294) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 10805715085) (lf 3211569) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795094032) (lf 1008923973335646294) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8707800064226900869260) (lf 9298140910026889052236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1108013067185733798) (lf 8560009908611962896406) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 50031738707979) (lf 3539291) (lf 50031738707979) (lf 50031738707979)) (node (lf 1107986675349635222) (lf 11677925422) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 48933972369429) (lf 846758100450377748) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194343) (lf 8191327234213792120864) (lf 16175194343) (lf 16175194343))) (node (node (lf 88253503491431971867082756) (lf 11543814188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 174830805049390) (lf 138554572243056) (lf 174830805049390) (lf 174830805049390)) (node (lf 1008925627905540248) (lf 972881979761164350) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566517) (lf 8117450199120411656248) (lf 8389566517) (lf 8389566517)))))) (node (node (node (node (node (lf 155653) (lf 2023543) (lf 1153040264211398712) (lf 155653)) (node (lf 99517413499043) (lf 12080021511) (lf 99517413499043) (lf 99517413499043)) (node (lf 2089151) (lf 783720901215895596) (lf 2089151) (lf 2089151)) (node (lf 1794139) (lf 1130522267685158992) (lf 1794139) (lf 1794139))) (node (node (lf 1646725) (lf 3326211) (lf 1153043564893814872) (lf 1646725)) (node (lf 33538393350157) (lf 1144009971924451374) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 8043699249423435006004) (lf 1646665) (lf 1646665)) (node (lf 53332689952801) (lf 1153012773601722382) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14027202705) (lf 3473717) (lf 14027202705) (lf 14027202705)) (node (lf 11879702673) (lf 117655797940229) (lf 11879702673) (lf 11879702673)) (node (lf 14027415695) (lf 9372081008709192351820) (lf 14027415695) (lf 14027415695)) (node (lf 66528037642313) (lf 1153022669743390742) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12550627475) (lf 3244383) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119897) (lf 12080283700) (lf 66524279119897) (lf 66524279119897)) (node (lf 51132995510293) (lf 1130491477466808342) (lf 51132995510293) (lf 51132995510293)) (node (lf 1958119) (lf 1153049058693939232) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1138823) (lf 13872496543863466033208) (lf 1153035866433257532) (lf 1138823)) (node (lf 11745435815) (lf 14630469637) (lf 11745435815) (lf 11745435815)) (node (lf 12685090977) (lf 963864884029325356) (lf 12685090977) (lf 12685090977)) (node (lf 9224371956933029675210) (lf 6493893502061884063756) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 10403029131) (lf 3162383) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 1144013269854748679) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270277) (lf 981883682867068980) (lf 14564270277) (lf 14564270277)) (node (lf 123710025113761) (lf 8560262105793049591822) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14161240211) (lf 3244351) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 123154228772960) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 131949449314388) (lf 1712209) (lf 1712209)) (node (lf 1007727) (lf 1153022670011826202) (lf 1007727) (lf 1007727))) (node (node (lf 14832607387) (lf 3309929) (lf 14832607387) (lf 14832607387)) (node (lf 34638576115755) (lf 12483231802) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038939215151126) (lf 1130500274231050272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363505) (lf 1153049058962374692) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1220741) (lf 114852565098911132447113276) (lf 1153040264614051902) (lf 1220741)) (node (lf 7046897705) (lf 1089656) (lf 7046897705) (lf 7046897705)) (node (lf 4765294659) (lf 9298239971626505338924) (lf 4765294659) (lf 4765294659)) (node (lf 12839366271999406669900) (lf 7231862344203410636812) (lf 12839366271999406669900) (lf 12839366271999406669900))) (node (node (lf 13758472331) (lf 3293463) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943850287122169870) (lf 1035940073541779532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 1135009369000935482) (lf 1663115) (lf 1663115)) (node (lf 9445746397715736690848) (lf 6493992585651732906004) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 14429659287) (lf 3457357) (lf 14429659287) (lf 14429659287)) (node (lf 64325524299797) (lf 138547525812344) (lf 64325524299797) (lf 64325524299797)) (node (lf 16174948553) (lf 8486511200076538052698) (lf 16174948553) (lf 16174948553)) (node (lf 2056363) (lf 8560036935707285307424) (lf 2056363) (lf 2056363))) (node (node (lf 990895282853150860) (lf 3473779) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1548349) (lf 16107044948) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 140748629237798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445818463007429755056) (lf 1153042462026727462) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 335877) (lf 9445881521099734106334) (lf 8560262136579375169606) (lf 335877)) (node (lf 3154468875) (lf 981879285692973100) (lf 3154468875) (lf 3154468875)) (node (lf 13758963909) (lf 9371927869829187059758) (lf 13758963909) (lf 13758963909)) (node (lf 1576312652513886294) (lf 8560280119092047478796) (lf 1576312652513886294) (lf 1576312652513886294))) (node (node (lf 5435957263) (lf 3162407) (lf 5435957263) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 126452897726548) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793849485) (lf 9372080998813587701818) (lf 121509793849485) (lf 121509793849485)) (node (lf 1892455) (lf 1153024868632461332) (lf 1892455) (lf 1892455))) (node (node (lf 12416393367) (lf 3178841) (lf 12416393367) (lf 12416393367)) (node (lf 12416508055) (lf 138550008840236) (lf 12416508055) (lf 12416508055)) (node (lf 5704933395) (lf 138001326563388) (lf 5704933395) (lf 5704933395)) (node (lf 1941677) (lf 7969849211738563002400) (lf 1941677) (lf 1941677))) (node (node (lf 3422871587) (lf 3473789) (lf 3422871587) (lf 3422871587)) (node (lf 1548469) (lf 139652607492186) (lf 1548469) (lf 1548469)) (node (lf 66526426865737) (lf 1130517868296405052) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023635) (lf 8117540266714912718896) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 548871) (lf 8523800679) (lf 7969849227131725791292) (lf 548871)) (node (lf 11611218085) (lf 12482723847) (lf 11611218085) (lf 11611218085)) (node (lf 17114325167) (lf 8043591158634331406380) (lf 17114325167) (lf 17114325167)) (node (lf 50033349713947) (lf 140754334384208) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1384601) (lf 3178761) (lf 1153049062854688862) (lf 1384601)) (node (lf 97318390292645) (lf 98964972666932) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028807) (lf 9371864822732938641460) (lf 7047028807) (lf 7047028807)) (node (lf 53332287299617) (lf 1153022669206519822) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812111379) (lf 3277113) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 1135024762902249558) (lf 16174686381) (lf 16174686381)) (node (lf 14966988943) (lf 1144031961552699476) (lf 14966988943) (lf 14966988943)) (node (lf 13282196226605859799080) (lf 1153030366324899862) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 14698373275) (lf 3375457) (lf 14698373275) (lf 14698373275)) (node (lf 1405189058262794264) (lf 126455917625396) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 102762974708232082422267924) (lf 1130525562327777302) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1958063) (lf 1153018272636338212) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1204363) (lf 1007707) (lf 8191345264005464424508) (lf 1204363)) (node (lf 15503581351) (lf 15033171973) (lf 15503581351) (lf 15503581351)) (node (lf 17248526497) (lf 1135001672419541036) (lf 17248526497) (lf 17248526497)) (node (lf 9224371956382669815962) (lf 5682263784414951669772) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 11476787339) (lf 3293455) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 963872583764852794) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 9298167918430513791028) (lf 15638143177) (lf 15638143177)) (node (lf 123709890961569) (lf 1153043559927758862) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 1080990363332509798) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418129) (lf 1144052852273938516) (lf 62127843418129) (lf 62127843418129)) (node (lf 811051) (lf 1153025968546758682) (lf 811051) (lf 811051))) (node (node (lf 12684894349) (lf 3457387) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550665770) (lf 117661435084876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110882003) (lf 1130511269347491872) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303419347153) (lf 1153018272770555942) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 122887) (lf 9445872513900345131228) (lf 1153030369411907652) (lf 122887)) (node (lf 15637749927) (lf 16912449543) (lf 15637749927) (lf 15637749927)) (node (lf 14161584323) (lf 9297969756748374245422) (lf 14161584323) (lf 14161584323)) (node (lf 139103053766861) (lf 1153018271025725452) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 7527046280383705464964) (lf 3244315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 1080976069815566412) (lf 97318524510351) (lf 97318524510351)) (node (lf 42336231399437) (lf 963872582892437562) (lf 42336231399437) (lf 42336231399437)) (node (lf 811043) (lf 6789194534027151147028) (lf 811043) (lf 811043))) (node (node (lf 1677910037) (lf 3260753) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 1144052852877934716) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 1035947769116541018) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389533805) (lf 1153018272367902752) (lf 8389533805) (lf 8389533805))) (node (node (lf 158336117121048) (lf 3375481) (lf 158336117121048) (lf 158336117121048)) (node (lf 68723570810925) (lf 119861129461846) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076798002144061472918) (lf 140749300523056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958515) (lf 1153022671488221232) (lf 958515) (lf 958515)))) (node (node (node (lf 335897) (lf 17249067261) (lf 8117540284307098763344) (lf 335897)) (node (lf 11611234467) (lf 1144008872278605868) (lf 11611234467) (lf 11611234467)) (node (lf 12027664485213765386246) (lf 1135002771931463726) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17114603743) (lf 1153002877996924942) (lf 17114603743) (lf 17114603743))) (node (node (lf 3288604689) (lf 3309863) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 9060679764) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 112158239785036) (lf 130306960662733) (lf 130306960662733)) (node (lf 108203214782563847118798886) (lf 1153040261795479572) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14563877013) (lf 3293529) (lf 14563877013) (lf 14563877013)) (node (lf 12819161239) (lf 112161863598126) (lf 12819161239) (lf 12819161239)) (node (lf 14698602707) (lf 1130525561656688652) (lf 14698602707) (lf 14698602707)) (node (lf 1957999) (lf 1153029267484344352) (lf 1957999) (lf 1957999))) (node (node (lf 12013838499) (lf 3383707) (lf 12013838499) (lf 12013838499)) (node (lf 2072765) (lf 138553498501216) (lf 2072765) (lf 2072765)) (node (lf 103971162662587912732344344) (lf 1130524465366270012) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1728691) (lf 1153049059767681072) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 286739) (lf 17114783959) (lf 8191237177614407335996) (lf 286739)) (node (lf 1368103) (lf 13691314252) (lf 1368103) (lf 1368103)) (node (lf 17248542909) (lf 8264979109117012951084) (lf 17248542909) (lf 17248542909)) (node (lf 104576584816600607743361050) (lf 1130525566756962392) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1138699) (lf 3293449) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 981883683873701940) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973352521) (lf 1135006070466052148) (lf 5973352521) (lf 5973352521)) (node (lf 123710025212121) (lf 8117423154432903200782) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 1035947770123173978) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14966907023) (lf 119854821228628) (lf 14966907023) (lf 14966907023)) (node (lf 16175145161) (lf 8191345243114743496726) (lf 16175145161) (lf 16175145161))) (node (node (lf 10805797005) (lf 3490145) (lf 10805797005) (lf 10805797005)) (node (lf 1515689) (lf 139650057355316) (lf 1515689) (lf 1515689)) (node (lf 48934106587207) (lf 1130517866014703642) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510992464) (lf 1153024869706203172) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1597587) (lf 2056411) (lf 1153029269497610302) (lf 1597587)) (node (lf 3288670247) (lf 15435874309) (lf 3288670247) (lf 3288670247)) (node (lf 17248428193) (lf 9371909854331165917228) (lf 17248428193) (lf 17248428193)) (node (lf 68725987057755) (lf 7969660049559096819724) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 7453250302387237781643) (lf 3227925) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 1144016568860000314) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107521091) (lf 1135006070466347060) (lf 6107521091) (lf 6107521091)) (node (lf 141302345441489) (lf 1153003977911222292) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 12147925139) (lf 3342661) (lf 12147925139) (lf 12147925139)) (node (lf 31339638579237) (lf 1135033558861054054) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716465226405969936) (lf 8486511197877514797142) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958125) (lf 8117540254620284813338) (lf 1958125) (lf 1958125))) (node (node (lf 14832279693) (lf 3408241) (lf 14832279693) (lf 14832279693)) (node (lf 94905178124557991190806554) (lf 131955086458956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804653084887) (lf 1130522264463933472) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303419314353) (lf 8117423167627042734118) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1171591) (lf 9335178535360133824700) (lf 8117540277710028996676) (lf 1171591)) (node (lf 12416589993) (lf 17046683655) (lf 12416589993) (lf 12416589993)) (node (lf 1613893) (lf 9371864819434403758126) (lf 1613893) (lf 1613893)) (node (lf 16980386013) (lf 8560136003903971360780) (lf 16980386013) (lf 16980386013))) (node (node (lf 1215997189164187654) (lf 3244321) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 131404458762415) (lf 1144026464464650316) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132458639373) (lf 981886981401952314) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443580581) (lf 7231952420594004721684) (lf 16443580581) (lf 16443580581))) (node (node (lf 2214797333) (lf 3424597) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 112161729380396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178579089) (lf 9372081016405773746266) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389500973) (lf 1153022670414479392) (lf 8389500973) (lf 8389500973))) (node (node (lf 1319065) (lf 3473785) (lf 1319065) (lf 1319065)) (node (lf 12685107373) (lf 14362280022) (lf 12685107373) (lf 12685107373)) (node (lf 66526426882133) (lf 990893079735795768) (lf 66526426882133) (lf 66526426882133)) (node (lf 811091) (lf 8117423173124600873008) (lf 811091) (lf 811091)))) (node (node (node (lf 1106053) (lf 17249050849) (lf 8191345275000580702288) (lf 1106053)) (node (lf 12550791339) (lf 95666437783598) (lf 12550791339) (lf 12550791339)) (node (lf 12027736550504384708614) (lf 837768492375031860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17114587351) (lf 1153006176531857422) (lf 17114587351) (lf 17114587351))) (node (node (lf 10805715087) (lf 3522861) (lf 10805715087) (lf 10805715087)) (node (lf 62125695672337) (lf 139646903238740) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886822541) (lf 8486484170782192386124) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108016365787996358) (lf 1153006177068728342) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 7969822190145161576596) (lf 3440987) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855785096216887446) (lf 123156980039726) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14698569875) (lf 846754801915494414) (lf 14698569875) (lf 14698569875)) (node (lf 8523735143) (lf 8191291205416773091360) (lf 8523735143) (lf 8523735143))) (node (node (lf 1351717) (lf 3506559) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 138553901154406) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 140750105632828) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131093) (lf 7969849224932702535736) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 1138821) (lf 2023639) (lf 7969930291925018607676) (lf 1138821)) (node (lf 10847144904496058220550) (lf 14362001413) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819243169) (lf 8265060173910305767468) (lf 12819243169) (lf 12819243169)) (node (lf 122610379350171) (lf 140752253116508) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 5033287691) (lf 3244301) (lf 5033287691) (lf 5033287691)) (node (lf 103915460010125) (lf 98964099989511) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 8486466143189543338036) (lf 14027399367) (lf 14027399367)) (node (lf 123710025179345) (lf 1153030365788028942) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10403111059) (lf 3522875) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 1135026961791287386) (lf 3959840787) (lf 3959840787)) (node (lf 1071971074081079438) (lf 1144037459110920276) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893027) (lf 1153009475872096282) (lf 893027) (lf 893027))) (node (node (lf 12684845205) (lf 3424615) (lf 12684845205) (lf 12684845205)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 140754333941786) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312604388730732592) (lf 1153035864822644772) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 172037) (lf 14020088513050675347548) (lf 8191291221909447508030) (lf 172037)) (node (lf 3825541157) (lf 16107044869) (lf 3825541157) (lf 3825541157)) (node (lf 1153025970829394080) (lf 8855446056262632734764) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 53332555767885) (lf 6493974566855176880140) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 81000834017446539126980612) (lf 3162391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 963882479503720524) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698520779) (lf 8265060181606887161914) (lf 14698520779) (lf 14698520779)) (node (lf 9445746397716005191888) (lf 6789122476433113088020) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1252013892092182534) (lf 3260743) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 33538930286613) (lf 1135039056419192944) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101206733) (lf 1080981566367072342) (lf 15101206733) (lf 15101206733)) (node (lf 2056431) (lf 1153049058291286042) (lf 2056431) (lf 2056431))) (node (node (lf 990879889287708812) (lf 3506545) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224227824150620029082) (lf 14362001492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976631447) (lf 140748226584608) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445818464107210014896) (lf 1153035864956862502) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 139271) (lf 14093884496544902398014) (lf 1153049061109858372) (lf 139271)) (node (lf 1400875) (lf 837764097616855084) (lf 1400875) (lf 1400875)) (node (lf 11953832472922519257092) (lf 8265105211006091182126) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690034775) (lf 1153030365653811212) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1187857) (lf 3178789) (lf 1187857) (lf 1187857)) (node (lf 105015105904783) (lf 119855827861588) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082885) (lf 9298167921729048674362) (lf 114912724082885) (lf 114912724082885)) (node (lf 134156258181284) (lf 7231970434992514236436) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 5972959257) (lf 3408215) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 1144037459111116896) (lf 1728595) (lf 1728595)) (node (lf 16175177933) (lf 8117414157129253093408) (lf 16175177933) (lf 16175177933))) (node (node (lf 1843361) (lf 3375485) (lf 1843361) (lf 1843361)) (node (lf 139100906021045) (lf 126458467762266) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526426882073) (lf 855787289937690684) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056437) (lf 8560181059691454447664) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1646727) (lf 3195139) (lf 8191345279398627213400) (lf 1646727)) (node (lf 6862972516324592599178) (lf 95666438078510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15503777987) (lf 9297996781644673400884) (lf 15503777987) (lf 15503777987)) (node (lf 53332690051153) (lf 1153009475066789902) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 11879456909) (lf 3260721) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914660876304) (lf 1035945570965700694) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8707854109071898132620) (lf 9371927886321861476428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1108016365720617126) (lf 1153009475603660822) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1270046982567772170) (lf 3195229) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1107989974287171734) (lf 138550143057966) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 51133264076869) (lf 1130507970007253012) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114734831) (lf 1153040262600785952) (lf 17114734831) (lf 17114734831))) (node (node (lf 10773096719422698307588) (lf 11678031918) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1564859) (lf 139654083887216) (lf 1564859) (lf 1564859)) (node (lf 123159866687640) (lf 1130522266477199422) (lf 123159866687640) (lf 123159866687640)) (node (lf 7852433461) (lf 1153029269094957112) (lf 7852433461) (lf 7852433461)))))) (node (node (node (node (node (lf 548869) (lf 8523817079) (lf 1153042463234687032) (lf 548869)) (node (lf 11611185315) (lf 12080701492) (lf 11611185315) (lf 11611185315)) (node (lf 17114325167) (lf 9297942734051098345516) (lf 17114325167) (lf 17114325167)) (node (lf 52233044189211) (lf 990906273875329104) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 1253521) (lf 3416479) (lf 1153049062452035672) (lf 1253521)) (node (lf 33538124849165) (lf 837768495663366196) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528773) (lf 8265060178308352278580) (lf 4899528773) (lf 4899528773)) (node (lf 53332555800657) (lf 7674638246268285353998) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7674638256168252850316) (lf 3178809) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686383) (lf 117656670634070) (lf 16174686383) (lf 16174686383)) (node (lf 14966988999) (lf 1080981565829988436) (lf 14966988999) (lf 14966988999)) (node (lf 66528037642281) (lf 7010609507207108591638) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14698111123) (lf 3277151) (lf 14698111123) (lf 14698111123)) (node (lf 1405154423310975000) (lf 117659824472116) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 102762974726248130400632900) (lf 846759199962005526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 1153012775078117412) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1204359) (lf 13872496542763149099064) (lf 8117540273311982485564) (lf 1204359)) (node (lf 11745419427) (lf 14630821978) (lf 11745419427) (lf 11745419427)) (node (lf 17248526521) (lf 981879282807242796) (lf 17248526521) (lf 17248526521)) (node (lf 9224371956933029675162) (lf 6936615359831718608908) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 11476770955) (lf 3211535) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 918836587491065914) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012101) (lf 9298140896832749518900) (lf 15638012101) (lf 15638012101)) (node (lf 141302345490593) (lf 1153040261392826382) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 1135030260326170720) (lf 1532083) (lf 1532083)) (node (lf 53331750395977) (lf 1135039055815114836) (lf 53331750395977) (lf 53331750395977)) (node (lf 909387) (lf 7010609509406131847194) (lf 909387) (lf 909387))) (node (node (lf 10805747853) (lf 3342697) (lf 10805747853) (lf 10805747853)) (node (lf 34638576115739) (lf 138550948364346) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511405016791359471638) (lf 1130504672277626912) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507191877809) (lf 6789194543922755797030) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1351813) (lf 141304224719069) (lf 1153042463637340222) (lf 1351813)) (node (lf 11342766245) (lf 1106040) (lf 11342766245) (lf 11342766245)) (node (lf 5033746499) (lf 1135001672419835948) (lf 5033746499) (lf 5033746499)) (node (lf 12839492374438441812044) (lf 1153011673955860492) (lf 12839492374438441812044) (lf 12839492374438441812044))) (node (node (lf 11611021453) (lf 3326231) (lf 11611021453) (lf 11611021453)) (node (lf 91277957943849737030778894) (lf 1080976068271767557) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698504387) (lf 1144016568389894202) (lf 14698504387) (lf 14698504387)) (node (lf 9445746396616225063072) (lf 7969732111551181389844) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 14429642899) (lf 3178833) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 139646903238776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16175079633) (lf 8855446081551400173658) (lf 16175079633) (lf 16175079633)) (node (lf 1663147) (lf 1153012774809681952) (lf 1663147) (lf 1663147))) (node (node (lf 1318945) (lf 3506547) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 983124) (lf 33539064504365) (lf 33539064504365)) (node (lf 8191327264458147414166) (lf 140754334040102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974965) (lf 1153049059096592422) (lf 974965) (lf 974965)))) (node (node (node (lf 204817) (lf 9445881521099734106302) (lf 1153040265150922822) (lf 204817)) (node (lf 3959775267) (lf 1080958477495304236) (lf 3959775267) (lf 3959775267)) (node (lf 918844288368394372) (lf 9298167915131978907694) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025195735) (lf 1153042460281896972) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 2214731789) (lf 3211559) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 131950321729620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301381) (lf 981896874993287244) (lf 121510062301381) (lf 121510062301381)) (node (lf 65427989127239) (lf 1153025968144105492) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 14563877015) (lf 3211609) (lf 14563877015) (lf 14563877015)) (node (lf 16577405079) (lf 139649520484396) (lf 16577405079) (lf 16577405079)) (node (lf 6107619411) (lf 1130491476795719692) (lf 6107619411) (lf 6107619411)) (node (lf 16980484301) (lf 8117423164328507850784) (lf 16980484301) (lf 16980484301))) (node (node (lf 87650737709102135901454371) (lf 3506557) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16980091061) (lf 126458870415456) (lf 16980091061) (lf 16980091061)) (node (lf 66526426865689) (lf 972880880249536572) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023603) (lf 1153040263674527792) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 155659) (lf 8523800663) (lf 1153025970828460092) (lf 155659)) (node (lf 12148088997) (lf 12483354682) (lf 12148088997) (lf 12148088997)) (node (lf 12819341497) (lf 8264952087519248678956) (lf 12819341497) (lf 12819341497)) (node (lf 104576584825608357357961290) (lf 990910671921840216) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1646745) (lf 3211529) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 98961684070407) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416069) (lf 963869282075836468) (lf 5436416069) (lf 5436416069)) (node (lf 12986944728738600517712) (lf 7010609502809062080526) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 3422724115) (lf 3309881) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833297) (lf 1144031962022789206) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040730767) (lf 1008926169741606996) (lf 16040730767) (lf 16040730767)) (node (lf 16175145191) (lf 1153035863883120662) (lf 16175145191) (lf 16175145191))) (node (node (lf 120409073868939) (lf 3408225) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511308765289616048152) (lf 131953475846196) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 102762974726246480931749908) (lf 140754333909014) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 6936804524210208047140) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335435) (lf 1007675) (lf 1153042463503122492) (lf 1335435)) (node (lf 8486285992611741450374) (lf 15033475168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12416589985) (lf 1144008871808499756) (lf 12416589985) (lf 12416589985)) (node (lf 1810525) (lf 6051198665889813790732) (lf 1810525) (lf 1810525))) (node (node (lf 13624270987) (lf 3326223) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 1080966174076698682) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 9371954894725486215220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 141302345474257) (lf 1153049057485979662) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10182836929063844724740) (lf 3227973) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 1080990363466727526) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192777) (lf 8265123247394833252438) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007659) (lf 1153030366593335322) (lf 1007659) (lf 1007659))) (node (node (lf 14832377997) (lf 3506539) (lf 14832377997) (lf 14832377997)) (node (lf 94905178124558541550665754) (lf 119860458373196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 891800693793931296) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419347121) (lf 8560118003799113007142) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 188423) (lf 9445872513900345131196) (lf 7969930296323065118788) (lf 188423)) (node (lf 11879653541) (lf 16912539772) (lf 11879653541) (lf 11879653541)) (node (lf 14161600707) (lf 9371756733043346669614) (lf 14161600707) (lf 14161600707)) (node (lf 14832853197) (lf 1153022669072302092) (lf 14832853197) (lf 14832853197))) (node (node (lf 1171471) (lf 3277083) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 112159246712908) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132727140421) (lf 9298122885732774887482) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906709701) (lf 6936768486617095995412) (lf 15906709701) (lf 15906709701))) (node (node (lf 2214797335) (lf 3342673) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 95669054717996) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 9371981937213971415130) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194637) (lf 6936804522011184791584) (lf 7584194637) (lf 7584194637))) (node (node (lf 158336117121040) (lf 3408249) (lf 158336117121040) (lf 158336117121040)) (node (lf 1423205656064114732) (lf 123159664394326) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9076798001593970114710) (lf 140754334122032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974947) (lf 7231970450385677025328) (lf 974947) (lf 974947)))) (node (node (node (lf 598041) (lf 17249067249) (lf 8191327260602071187536) (lf 598041)) (node (lf 12550774955) (lf 810743599364210734) (lf 12550774955) (lf 12550774955)) (node (lf 12027736542807803314182) (lf 1144009971320422446) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 14967070935) (lf 6936651389728249266190) (lf 14967070935) (lf 14967070935))) (node (node (lf 5436088337) (lf 3326247) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 138547391594580) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510062301325) (lf 1135019264605585484) (lf 121510062301325) (lf 121510062301325)) (node (lf 108203214782563297027211302) (lf 1153042460818767892) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12416458905) (lf 3342681) (lf 12416458905) (lf 12416458905)) (node (lf 16577454247) (lf 11677630510) (lf 16577454247) (lf 16577454247)) (node (lf 14430134467) (lf 140754333827084) (lf 14430134467) (lf 14430134467)) (node (lf 7584211047) (lf 1153030366995988512) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476983971) (lf 3408255) (lf 11476983971) (lf 11476983971)) (node (lf 12685058221) (lf 139653010145376) (lf 12685058221) (lf 12685058221)) (node (lf 103972048106303450790821912) (lf 999902478013808700) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1126035163149123762) (lf 7969840217733447778360) (lf 1126035163149123762) (lf 1126035163149123762))))) (node (node (node (node (lf 548883) (lf 2089207) (lf 8560172059089269456956) (lf 548883)) (node (lf 56628003282983) (lf 688133) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819308721) (lf 837764096744439852) (lf 12819308721) (lf 12819308721)) (node (lf 104576584825607806998102042) (lf 140751984681048) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1006739467) (lf 3326217) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 1008905281503756340) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094345) (lf 1144013269855010868) (lf 7047094345) (lf 7047094345)) (node (lf 123710025212113) (lf 1153025967741452302) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1080983766262743130) (lf 1466419) (lf 1466419)) (node (lf 16040845455) (lf 1135026961187029076) (lf 16040845455) (lf 16040845455)) (node (lf 16175145129) (lf 1153042460952985622) (lf 16175145129) (lf 16175145129))) (node (node (lf 12684894363) (lf 3514795) (lf 12684894363) (lf 12684894363)) (node (lf 1515673) (lf 112162668904506) (lf 1515673) (lf 1515673)) (node (lf 52232775721031) (lf 1130522264061280282) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510992432) (lf 7969849213937586257956) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1597603) (lf 2056379) (lf 1153030369009254462) (lf 1597603)) (node (lf 3825541159) (lf 15436128358) (lf 3825541159) (lf 3825541159)) (node (lf 855787295642878112) (lf 8265123224305089069100) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 51133398294605) (lf 1153002877862707212) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1155085) (lf 3277077) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 112159112200268) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107521035) (lf 1144013269855305780) (lf 6107521035) (lf 6107521035)) (node (lf 123709622460577) (lf 6493947549655459119124) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 12147957909) (lf 3162439) (lf 12147957909) (lf 12147957909)) (node (lf 31339638579221) (lf 1135033558995271782) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396716473473078722576) (lf 8855446079352376918102) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056429) (lf 1153040262198132762) (lf 2056429) (lf 2056429))) (node (node (lf 14832607381) (lf 3441009) (lf 14832607381) (lf 14832607381)) (node (lf 103916399648923) (lf 13691191372) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610110881943) (lf 1130524463487221792) (lf 122610110881943) (lf 122610110881943)) (node (lf 132506789224625) (lf 1153025969352065062) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1237127) (lf 2089087) (lf 8560262135479863541828) (lf 1237127)) (node (lf 15637815465) (lf 17046757502) (lf 15637815465) (lf 15637815465)) (node (lf 46734412128323) (lf 1080959575597416494) (lf 46734412128323) (lf 46734412128323)) (node (lf 16980353229) (lf 1153024868095590412) (lf 16980353229) (lf 16980353229))) (node (node (lf 11745239183) (lf 3277089) (lf 11745239183) (lf 11745239183)) (node (lf 131403519221903) (lf 1144026464598868044) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 9298140900131284402234) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15637979301) (lf 7969822183543728963604) (lf 15637979301) (lf 15637979301))) (node (node (lf 3825410069) (lf 3473749) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 11543412780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353737) (lf 8855473106447699329120) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315497005) (lf 7231970441589584003104) (lf 7315497005) (lf 7315497005))) (node (node (lf 15100813465) (lf 3506553) (lf 15100813465) (lf 15100813465)) (node (lf 1548475) (lf 138552827412566) (lf 1548475) (lf 1548475)) (node (lf 53332287348809) (lf 990893081346408504) (lf 53332287348809) (lf 53332287348809)) (node (lf 811059) (lf 1153025970023153712) (lf 811059) (lf 811059)))) (node (node (node (lf 1187975) (lf 17248952545) (lf 1153042464845299792) (lf 1187975)) (node (lf 11745452171) (lf 95666572001326) (lf 11745452171) (lf 11745452171)) (node (lf 14430052551) (lf 8043618184630142189620) (lf 14430052551) (lf 14430052551)) (node (lf 1144037465621479638) (lf 6493974567954688507918) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 11879456911) (lf 3359023) (lf 11879456911) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 139647037456468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898132676) (lf 8855419052257054507084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108016365787996326) (lf 6789122477532624715798) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1269787) (lf 3473755) (lf 1269787) (lf 1269787)) (node (lf 1107989974287270054) (lf 126455514972206) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 981902380672499858) (lf 140754333843470) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7449927727) (lf 1153035864554209312) (lf 7449927727) (lf 7449927727))) (node (node (lf 29140078338083) (lf 3539327) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216705583) (lf 139653412798566) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622509721) (lf 140754334220348) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131061) (lf 1153025970560024632) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 1204357) (lf 66527500640313) (lf 8117504244514963456060) (lf 1204357)) (node (lf 10847144907794660253702) (lf 14362386518) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17248542897) (lf 8855355984270085161004) (lf 17248542897) (lf 17248542897)) (node (lf 121510733373595) (lf 140754334482524) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 2885902347) (lf 3260685) (lf 2885902347) (lf 2885902347)) (node (lf 130303739076749) (lf 1135006071204577332) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270279) (lf 9298122882434240004148) (lf 14564270279) (lf 14564270279)) (node (lf 141302345490649) (lf 8117504219226196017166) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 12013723795) (lf 3244349) (lf 12013723795) (lf 12013723795)) (node (lf 1482931) (lf 1135026961925505114) (lf 1482931) (lf 1482931)) (node (lf 1071978771065159822) (lf 126451891093588) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 893003) (lf 1153011674895384602) (lf 893003) (lf 893003))) (node (node (lf 14832328853) (lf 3457383) (lf 14832328853) (lf 14832328853)) (node (lf 34638710399003) (lf 123157785346106) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232641372183) (lf 738678306463055904) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192074449) (lf 8117540260117842952228) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 303109) (lf 14020088513050675347516) (lf 1153035866567475262) (lf 303109)) (node (lf 7046766629) (lf 16107217008) (lf 7046766629) (lf 7046766629)) (node (lf 1153025970560958624) (lf 9298167914032467279916) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 68725987057749) (lf 6936696424625011425292) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 9887797121270128132100) (lf 3211543) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 981896878013235276) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 8855355991966666555450) (lf 13758980235) (lf 13758980235)) (node (lf 8302034753247350751392) (lf 6936696429023057936404) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10256777027746147745798) (lf 3293511) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339638464533) (lf 1135039056553410672) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948557) (lf 1135024762164019286) (lf 16174948557) (lf 16174948557)) (node (lf 1958091) (lf 6789140497428692369440) (lf 1958091) (lf 1958091))) (node (node (lf 990895282853200020) (lf 3359091) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9224227824150619963546) (lf 14630469716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 118211661586583) (lf 140754333990944) (lf 118211661586583) (lf 118211661586583)) (node (lf 8892402629997261095088) (lf 8117540261217354580006) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 204807) (lf 14093884496544365527102) (lf 1153035867104346182) (lf 204807)) (node (lf 3154485291) (lf 918828890909671468) (lf 3154485291) (lf 3154485291)) (node (lf 11953868501719538221060) (lf 963865985822670894) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 69825498701915) (lf 1153035863212032012) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1140973581) (lf 3195173) (lf 1140973581) (lf 1140973581)) (node (lf 131404458745999) (lf 123154228576340) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082829) (lf 9372026955618059157562) (lf 114912724082829) (lf 114912724082829)) (node (lf 129757942939812) (lf 7969840197942238478356) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 5973155865) (lf 3424599) (lf 5973155865) (lf 5973155865)) (node (lf 12416606359) (lf 126455380754476) (lf 12416606359) (lf 12416606359)) (node (lf 5839167571) (lf 1135033558257041510) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 8191201133424225517600) (lf 16175177901) (lf 16175177901))) (node (node (lf 15100813465) (lf 3391869) (lf 15100813465) (lf 15100813465)) (node (lf 12685107373) (lf 131956025983066) (lf 12685107373) (lf 12685107373)) (node (lf 53332287332425) (lf 882808887701962812) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007251) (lf 1153030368069730352) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1187973) (lf 3227907) (lf 8560280160873489334360) (lf 1187973)) (node (lf 1417261) (lf 95666572296238) (lf 1417261) (lf 1417261)) (node (lf 127008023044291) (lf 9371783757939645825076) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690051105) (lf 1153011674090078222) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 14026940557) (lf 3309873) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 1035945571099918422) (lf 11879702701) (lf 11879702701)) (node (lf 8707854107422429315212) (lf 9298167931624653324364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908841) (lf 1153011674626949142) (lf 1908841) (lf 1908841))) (node (node (lf 1270064574753816586) (lf 3244381) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1107989973884518550) (lf 139649654702126) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 51133264076821) (lf 1130517865612050452) (lf 51133264076821) (lf 51133264076821)) (node (lf 1974511) (lf 8191345248612301635616) (lf 1974511) (lf 1974511))) (node (node (lf 10773132748219717271556) (lf 11678048302) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819325103) (lf 16912449656) (lf 12819325103) (lf 12819325103)) (node (lf 119311374549144) (lf 1130524465500487742) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072821) (lf 1153030368606601272) (lf 2072821) (lf 2072821)))))) (node (node (node (node (node (lf 90119) (lf 8121147495) (lf 1153043562746331192) (lf 90119)) (node (lf 12148056227) (lf 12482723845) (lf 12148056227) (lf 12148056227)) (node (lf 12819325103) (lf 9371729710346070769708) (lf 12819325103) (lf 12819325103)) (node (lf 51133398212635) (lf 1130524466708447312) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 1384593) (lf 3514795) (lf 1153043565162250332) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 918833288956182580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416071) (lf 8486421107193269551156) (lf 5436416071) (lf 5436416071)) (node (lf 53332555800609) (lf 8117360104038119899150) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1204243) (lf 3211577) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 117656804851798) (lf 11879686313) (lf 11879686313)) (node (lf 14027382927) (lf 117655797940308) (lf 14027382927) (lf 14027382927)) (node (lf 13282160193960348811304) (lf 1153024868766679062) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12550627467) (lf 3318163) (lf 12550627467) (lf 12550627467)) (node (lf 1405189058262892568) (lf 119858847760436) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 102762089264516544363790356) (lf 1130507970141470742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089199) (lf 6789194542823244169252) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1335431) (lf 1024123) (lf 8191327249606954909756) (lf 1335431)) (node (lf 127005338427555) (lf 14630469639) (lf 127005338427555) (lf 127005338427555)) (node (lf 12685025441) (lf 1008900880974118956) (lf 12685025441) (lf 12685025441)) (node (lf 9224371956933029609626) (lf 7674485122781442850828) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 13624254603) (lf 3244303) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 918836587625283642) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564335817) (lf 9371927873127721943092) (lf 14564335817) (lf 14564335817)) (node (lf 123709890961617) (lf 8560280120191559106574) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 1135030260460388448) (lf 1466531) (lf 1466531)) (node (lf 62127843418185) (lf 138546787582036) (lf 62127843418185) (lf 62127843418185)) (node (lf 909355) (lf 8117414153830718210074) (lf 909355) (lf 909355))) (node (node (lf 12684894357) (lf 3359083) (lf 12684894357) (lf 12684894357)) (node (lf 34638576050203) (lf 139650460008506) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215052822) (lf 846764697520144416) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057856721) (lf 8117360117232259432486) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1613957) (lf 141304224522429) (lf 1153043563148984382) (lf 1613957)) (node (lf 11879653543) (lf 16912449541) (lf 11879653543) (lf 11879653543)) (node (lf 13356277955) (lf 9372080991117006307372) (lf 13356277955) (lf 13356277955)) (node (lf 123709890977997) (lf 1153012773467504652) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 13758505101) (lf 3162395) (lf 13758505101) (lf 13758505101)) (node (lf 97318524510375) (lf 1080976069681348684) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698504331) (lf 8265105217603160948794) (lf 14698504331) (lf 14698504331)) (node (lf 843875) (lf 1153011674492731412) (lf 843875) (lf 843875))) (node (node (lf 963853893275631750) (lf 3211601) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593337364) (lf 139647037456504) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206673) (lf 9298167939321234718810) (lf 15101206673) (lf 15101206673)) (node (lf 1126030764565676202) (lf 7674638256163890004000) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 158331889188880) (lf 3539315) (lf 158331889188880) (lf 158331889188880)) (node (lf 68723570860085) (lf 16912449620) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798002144061571222) (lf 846773493613166640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958563) (lf 6936804530807277813808) (lf 958563) (lf 958563)))) (node (node (node (lf 335889) (lf 9445881521099197104318) (lf 1153042464174211142) (lf 335889)) (node (lf 3959775243) (lf 94566926450732) (lf 3959775243) (lf 3959775243)) (node (lf 1630279) (lf 1035923579860729902) (lf 1630279) (lf 1630279)) (node (lf 15101321435) (lf 1153043559793541132) (lf 15101321435) (lf 15101321435))) (node (node (lf 3288473613) (lf 3227943) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 8926462036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323589) (lf 1008918473160163404) (lf 130306155323589) (lf 130306155323589)) (node (lf 57731273252903) (lf 1153035863748902932) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805780629) (lf 3227993) (lf 10805780629) (lf 10805780629)) (node (lf 12819259543) (lf 98967723868206) (lf 12819259543) (lf 12819259543)) (node (lf 6107586627) (lf 846753702403866636) (lf 6107586627) (lf 6107586627)) (node (lf 16980484269) (lf 8191210140623480274976) (lf 16980484269) (lf 16980484269))) (node (node (lf 11208532131) (lf 3539325) (lf 11208532131) (lf 11208532131)) (node (lf 1548461) (lf 131956428636256) (lf 1548461) (lf 1548461)) (node (lf 66526963769417) (lf 1130522266342981692) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056403) (lf 1153042462697816112) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 286731) (lf 7986798679) (lf 7969876248729490063420) (lf 286731)) (node (lf 12148121765) (lf 13690830853) (lf 12148121765) (lf 12148121765)) (node (lf 12819341489) (lf 9371756731943835041836) (lf 12819341489) (lf 12819341489)) (node (lf 104576584825608357357961242) (lf 1130524467245318232) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1646761) (lf 3227913) (lf 1646761) (lf 1646761)) (node (lf 95119232770189) (lf 98965106884660) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286981) (lf 1035926877187506228) (lf 5973286981) (lf 5973286981)) (node (lf 12986944728738600517664) (lf 7969840194643703595022) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1812127763) (lf 3326265) (lf 1812127763) (lf 1812127763)) (node (lf 16174686377) (lf 1144031962157006934) (lf 16174686377) (lf 16174686377)) (node (lf 14966939847) (lf 1035947767908483156) (lf 14966939847) (lf 14966939847)) (node (lf 15638257865) (lf 8117540252421261557782) (lf 15638257865) (lf 15638257865))) (node (node (lf 981886983751221386) (lf 3440993) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515701) (lf 12080578612) (lf 1515701) (lf 1515701)) (node (lf 102762974726248130400518164) (lf 1130491477735243802) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722499121) (lf 1153022670682914852) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1597579) (lf 2072827) (lf 1153043563014766652) (lf 1597579)) (node (lf 1384489) (lf 15033171975) (lf 1384489) (lf 1384489)) (node (lf 17248493745) (lf 8265105209906579554348) (lf 17248493745) (lf 17248493745)) (node (lf 53332555817045) (lf 6936642381429482881036) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 11476885643) (lf 3178773) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 102263507845178) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 1035926878395613236) (lf 1663051) (lf 1663051)) (node (lf 123709890896033) (lf 5903633724897170210836) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10182981044251920580612) (lf 3260741) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1482805) (lf 126452763656294) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 9298140915524447191126) (lf 62128917192721) (lf 62128917192721)) (node (lf 614443) (lf 8117504225823265783834) (lf 614443) (lf 614443))) (node (node (lf 14832607393) (lf 3285391) (lf 14832607393) (lf 14832607393)) (node (lf 94905178124558541550600218) (lf 123158993305676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748119) (lf 1130517866417356832) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057660081) (lf 1153022670817132582) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 319495) (lf 9445872513900345000124) (lf 8560226106682844512324) (lf 319495)) (node (lf 12416524453) (lf 17046683653) (lf 12416524453) (lf 12416524453)) (node (lf 14161633475) (lf 837765196256067630) (lf 14161633475) (lf 14161633475)) (node (lf 16980353243) (lf 7010609501709550452748) (lf 16980353243) (lf 16980353243))) (node (node (lf 1215980696489771014) (lf 3178785) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 131403519221927) (lf 1135019265209892940) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388872717) (lf 8265123232001670463546) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709669) (lf 7969786154746709934100) (lf 15906709669) (lf 15906709669))) (node (node (lf 3825410071) (lf 3375445) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025301) (lf 98967589650476) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353741) (lf 9298239996915272777818) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194605) (lf 7969822190140798730272) (lf 7584194605) (lf 7584194605))) (node (node (lf 1297089471455625232) (lf 3424633) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1423205656064065580) (lf 126458199326806) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1777753) (lf 846777891659677752) (lf 1777753) (lf 1777753)) (node (lf 974931) (lf 7969840213335401267248) (lf 974931) (lf 974931)))) (node (node (node (lf 598057) (lf 17249067233) (lf 8560262142076933308496) (lf 598057)) (node (lf 11611234443) (lf 837765197128482862) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 9372080992216517935150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140202699612375) (lf 8559964868217642598414) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5436219409) (lf 3375405) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688745) (lf 138547525812308) (lf 62125695688745) (lf 62125695688745)) (node (lf 130306155323533) (lf 1144026463994544204) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407277777063) (lf 1153043560330412052) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14563942553) (lf 3359067) (lf 14563942553) (lf 14563942553)) (node (lf 16577454231) (lf 117659421818926) (lf 16577454231) (lf 16577454231)) (node (lf 14430134419) (lf 720654012348891150) (lf 14430134419) (lf 14430134419)) (node (lf 8523751535) (lf 7969930276531855818784) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013887651) (lf 3441023) (lf 12013887651) (lf 12013887651)) (node (lf 16980091061) (lf 131956831289446) (lf 16980091061) (lf 16980091061)) (node (lf 103972048137830297584074776) (lf 1130525564877914172) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 8117414170323392626744) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 548899) (lf 16577781975) (lf 1153029269363392572) (lf 548899)) (node (lf 10846892702916925472774) (lf 1089620) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12819308705) (lf 9371783753541599313964) (lf 12819308705) (lf 12819308705)) (node (lf 122610379350227) (lf 140754334449752) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 1812045835) (lf 3178765) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577765) (lf 1080962875541815348) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047159881) (lf 8043744285419708792884) (lf 7047159881) (lf 7047159881)) (node (lf 141302345490653) (lf 1153029266276384782) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 12013707411) (lf 3473723) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1080983766396960858) (lf 3959857203) (lf 3959857203)) (node (lf 1071978771065159878) (lf 1144034160575987796) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1080992019110232232) (lf 1153043560464629782) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14832378011) (lf 3359079) (lf 14832378011) (lf 14832378011)) (node (lf 12416622761) (lf 12482936890) (lf 12416622761) (lf 12416622761)) (node (lf 52232775720983) (lf 1130524463084568602) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510795824) (lf 1153025969217847332) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 7158066364012550996100) (lf 2072701) (lf 7969930293024530235454) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 15435874311) (lf 7046766631) (lf 7046766631)) (node (lf 1153025970829459632) (lf 9298140892434703007788) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 68725718605909) (lf 1153003977374351372) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 9887652990688889487364) (lf 3293461) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637904994319) (lf 112159246417996) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679563) (lf 9372080995515052818484) (lf 1679563) (lf 1679563)) (node (lf 141302345441441) (lf 1153006176934510612) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 810731505810817156) (lf 3211591) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661834773) (lf 1144040758115811430) (lf 33538661834773) (lf 33538661834773)) (node (lf 101553901350691461164236816) (lf 9298167937122211463254) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941707) (lf 1153042461221421082) (lf 1941707) (lf 1941707))) (node (node (lf 14832607373) (lf 3457393) (lf 14832607373) (lf 14832607373)) (node (lf 105015911211163) (lf 138552156323916) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804250415303) (lf 1130525562998865952) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419117745) (lf 1153029267886997542) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1368199) (lf 14093884496544902529118) (lf 1153040265016705092) (lf 1368199)) (node (lf 15637881001) (lf 783720902088310828) (lf 15637881001) (lf 15637881001)) (node (lf 46734412161093) (lf 95665565368366) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232520908) (lf 1153025967607234572) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 11745222795) (lf 3326241) (lf 11745222795) (lf 11745222795)) (node (lf 105015105904807) (lf 117656670355540) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947084) (lf 9371927876426256826426) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443285669) (lf 8117396136133673811988) (lf 16443285669) (lf 16443285669))) (node (node (lf 5972893717) (lf 3490133) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 117659287601196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353681) (lf 9298194964217533874272) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974509) (lf 7674692299359418548256) (lf 1974509) (lf 1974509))) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 16980091067) (lf 139652339056726) (lf 16980091067) (lf 16980091067)) (node (lf 66526963769431) (lf 1130525564609478712) (lf 66526963769431) (lf 66526963769431)) (node (lf 111830139851395718072385586) (lf 7969876242132420296752) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1253511) (lf 1157564759124345056) (lf 1153043564356943952) (lf 1253511)) (node (lf 12550758563) (lf 963865986829303854) (lf 12550758563) (lf 12550758563)) (node (lf 127008023060679) (lf 8264979113515059462196) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843297) (lf 7674566188674247294990) (lf 1843297) (lf 1843297))) (node (node (lf 14026940559) (lf 3457327) (lf 14026940559) (lf 14026940559)) (node (lf 91882494582086001678942224) (lf 981902375571374166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8117504253868195217548) (lf 981896877006602316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071984270166769830) (lf 7969714098252183502870) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 50031738707987) (lf 3490139) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107989974287270038) (lf 131953073193006) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 51133264076883) (lf 1130491477332590612) (lf 51133264076883) (lf 51133264076883)) (node (lf 8523735087) (lf 8117540257918819696672) (lf 8523735087) (lf 8523735087))) (node (node (lf 29140078370853) (lf 117656804573189) (lf 29140078370853) (lf 29140078370853)) (node (lf 174826577149998) (lf 16107110512) (lf 174826577149998) (lf 174826577149998)) (node (lf 123159866687688) (lf 1130517868430622782) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389566549) (lf 7969876246530466807864) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1335429) (lf 13872496543863466164312) (lf 8191291220809935880252) (lf 1335429)) (node (lf 10847144907794593103878) (lf 14362001415) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17248542881) (lf 9298077842039919706156) (lf 17248542881) (lf 17248542881)) (node (lf 122610245066907) (lf 140754334498910) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 5033385995) (lf 3293453) (lf 5033385995) (lf 5033385995)) (node (lf 130304812884109) (lf 1144013269854748677) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638012103) (lf 9371909858729212428340) (lf 15638012103) (lf 15638012103)) (node (lf 123710025179297) (lf 1153035863346249742) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 14161207443) (lf 3277117) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 1144034161046044762) (lf 12550840499) (lf 12550840499)) (node (lf 1071978771065127054) (lf 1135033558256894036) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 892971) (lf 1153012774407028762) (lf 892971) (lf 892971))) (node (node (lf 12684845197) (lf 3178857) (lf 12684845197) (lf 12684845197)) (node (lf 33539064487979) (lf 126456320278586) (lf 33539064487979) (lf 33539064487979)) (node (lf 103367511432038939215151174) (lf 1130493677161185312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074417) (lf 1153040262869221412) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 565253) (lf 14020088513050675216444) (lf 8117540274411494113342) (lf 565253)) (node (lf 3825606697) (lf 16107044871) (lf 3825606697) (lf 3825606697)) (node (lf 1153024871049330848) (lf 9371954890327439704108) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 68725987057741) (lf 7674566187574735667212) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 9887797121270329483268) (lf 3227927) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 1008918475777507404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663171) (lf 1080966172667183162) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191840) (lf 7969714097152671875092) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1252047977019793414) (lf 3342663) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 64325255864341) (lf 1144046255673950320) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432081) (lf 1144031961552978006) (lf 14027432081) (lf 14027432081)) (node (lf 1958059) (lf 6936714450018637217824) (lf 1958059) (lf 1958059))) (node (node (lf 990895282853200012) (lf 3391859) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224218816401005428890) (lf 15033172052) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976533143) (lf 846766896543399972) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464107209818288) (lf 8191327237512327004198) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 335879) (lf 115457101795695841518534718) (lf 8117540278809540624454) (lf 335879)) (node (lf 3959791659) (lf 94566926155820) (lf 3959791659) (lf 3959791659)) (node (lf 11953868503918762827780) (lf 8265123225404600696878) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 69825498701911) (lf 8117540246923703418892) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 2214731791) (lf 3260709) (lf 2214731791) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 123154362794068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793849541) (lf 1135009369001230394) (lf 121509793849541) (lf 121509793849541)) (node (lf 134155989450916) (lf 8117414150532183326740) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 10268893333) (lf 3473751) (lf 10268893333) (lf 10268893333)) (node (lf 12819308711) (lf 131952938975276) (lf 12819308711) (lf 12819308711)) (node (lf 6107603027) (lf 9372081023002843512934) (lf 6107603027) (lf 6107603027)) (node (lf 2072813) (lf 1153024869437767712) (lf 2072813) (lf 2072813))) (node (node (lf 1335331) (lf 3416479) (lf 1335331) (lf 1335331)) (node (lf 16980091067) (lf 14630715482) (lf 16980091067) (lf 16980091067)) (node (lf 66526963769429) (lf 891816086956720188) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007219) (lf 8117504237917893689392) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1253509) (lf 3260675) (lf 1153042465382170712) (lf 1253509)) (node (lf 33538393350181) (lf 1135002772535476270) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503909063) (lf 918833285667848244) (lf 15503909063) (lf 15503909063)) (node (lf 53332690018385) (lf 7305658328797149446158) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11879587985) (lf 3391797) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 1080981567239487574) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898083468) (lf 1035940072535146572) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642343) (lf 1153012774138593302) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1270064576834265106) (lf 3342685) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1515577) (lf 102266661453876) (lf 1515577) (lf 1515577)) (node (lf 48933972254741) (lf 1130525562193559572) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 1153042461624074272) (lf 16175194287) (lf 16175194287))) (node (node (lf 10773132750418941878276) (lf 12080021509) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 17114325179) (lf 17046683768) (lf 17114325179) (lf 17114325179)) (node (lf 1008925627905540248) (lf 1130525565012131902) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980549813) (lf 1153035866164822072) (lf 16980549813) (lf 16980549813)))))))
set_option maxRecDepth 524288 in
private def p39436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfec1ba477b8ef621928eec77d0a8a1ee28edc77f060a1eea8ecc32506e9475e31b91509147012c4eb88a3019d475646a81cea3a71dcc374488f9392223c03848d7929a072449288d6a35346a403851d182c602428e7c9631177275c45d51b582da46d24dfc9df137e1f5a448c89100e147360e491bda37a22fa8e5c965116327644584c13878e304a60bcc0f078e305a8e4c48f0be1471e8dc888c9a33234c0e84d158c663452686c6390c662afa678cd0d0c8233c268ac6390c6e339a67ec109027933e667c8d1519fa18d468c4d158c5e18c46764cf99a8e33e431d8d14a21b071c44cd10d1131155e2ab8090a38b015402b837c938327444e087d691ff277c47f49679392259a8e1c8cf2383275c45151bf8392259c8dec9c911a546ee40587730a3a146c32c846710be44f43745125901e167c89286e8a373276444c51b782de46d607f809094b30f241e38a58a367040404851b1838a10fa8d7c89913b222f28d6c5490f7d2246448812f135e22d2889c071222625a28d4d1a9111d46ae4b391a9939225228d3c0f7012146960b88090a3470c441878090a3430bfc3bf82e4a33f053c0ae85a2a33b42643fb871d1075466e1be83750236058c0a3519990661e1c26088690fc6188a8cbc6290e8e15cc2b8826f232b09ac01b50c3865a0cac8a0496fa18625ba8b5d16b10c925764e8895ca327040c048491b924e246a4cec9b9133927a64f4891110b320a442c87d1075546464c6868ea31f432c4ed518d8f2a0bac170518b8aca196c306516587aa45928c4c80b0ee6215a8c3c3f322a146162608746a27725c489d51838f161d1a8c0c75910e221328bfc53d0a3545f625b84f4a28b12940485095906a424c1df909506560cb48a248c793ae231a8bdc8d522f3444c0385093906a1d1413b8279212545de469890993922422890c325224145d64b5890d930e24328b9c5650b4545c60ed86bea2df1d6c3dc516d8ede456a8b5c7e5077145a63b78856a2cf1dfc3df49ab93561cc28a1c75d098245524eec8350fd60cac19691430c55221644289dca26720ac25887512265222644489db1079459641a827307fa0ef28b1c2730e8d456e415897122b644ea8b0c53b0d7945763b4915ca2bf09b41ee915d81920a9a8adc96f10ae22243e289db107545664f5896ea27720ac308860f0e4a44ea42ec82910b9455e23f908e99231dec43349938fee32424b8c82713d227b4444888513b625c48ab4887910e264a8abc6110c1e1c743e4883a8bf717442d145f786fe0bac21a45cb8bee02342fd45c58b961f8c2e251558efa1d1a8a9c4c3097e00da8a8c829107644ac8a7c82910161dcc42c46ed8d8e1bb28a6c78308fe205c37d514b8496091436d514983ba0e5421c49a79112269c3984977910e25da8a3c9df12e145162639143898a00da8a0c4bd097200da89fc857218343044b8513d933627ba89dc7cf10ad250e4dc8942a2731e5489bc9dd13be26ca893d097136123d63a791270f2a23d44f589b0a1e31da487851358abe18d4306513393da22144b889e91112276c31c883b0f921832898c76f225f20a442c512d8ffa1d7c36d512ba23227a24cdc9d1133544a613082bea24f097417682be935326a43985125933a26e44af51238e6225d44dc89aaa2431cfc39d83fb0771447e06482a8a23b1ccc88e48579052215a88ec7fd0db5446e4b7911993d6276a47bc9b911ed445e0898136a22b0e2c038890b222726bc448511186521fb408f837686b7015c37782cf04590d461a887df06b5443e458910d93b223420c0c56b0c4905fe0c0800d02fd442e07281c6822f046408b87ec80c7019c0318097016d442618f83b8a20f206c0a35105863a0dda847c819211d440e8818335066e3fb2881cedd06623b52880c5ab0b661fb287fc04302d2024287ec1e7042243ee4008354a1f3015c134826b04590b5e16b83b721ef07b413d50f58a1e43cc2408505088e13d2879c499093613d2878c83504da1d1a877c171095643a2876c78321d712dc3a350e980ae092404850e7847e0e12872c6210e8d438e134876921c312ec3a350df80b2127c04850dd9f061e447ba50db883210547a550d9882e10b42188fd491bb276446e493593ae24d22a5c54b0121435e3c4840510c94356417875f0ffa2132869c4a9012143463fb8829101a1574868884313b6222448889bd07561cac3eb50d18e361c7c3eb83ab1382274448a50ad9066199c85650cf8aba17442cf50cd8f161482865c9eb122143261ca8600a18f0c9c1c9822106e94316858868ca18727ac4c550c1910a27b2848d0910c5542fe3b383e9054d42f641483f50eee098442e90a9075d42ee2e8868ca17322fc4e488a6a16f206c3f650b5906612ec31450b3905e1d9425d88530fba18a2858d097131542be419856b0cda42b62608622a15720cc2b5866d098218aa852c7f90ea60f2c41e50a1905242aa489c829214a22244ed90a1122622144f690ab90b621743e28719107942861d687cb214142a64f690a793be244a852c829122227a41d687d110b5428e18b83aaa1430ebc38f883ca13f129438b509d905225bc4b88889110a276c4f6883b0e32215a84dc73113da26a64ef89a8a13320ac2af86370c19425e4f589e8a12b18a43f583bea12718a4848c5710ae600da847c78504561bea846c81510d1) (ReplayFast.packedGroup 6 0x1bf423386f2a50325dc307527fa25620f20f5c1eb042149f60c583d5212949ee4ab89e4a447488c4f25279907a463c1d6527793ca20ea93ac11b220d49ce8a3860ca4e3119c28b526f83b61b0a936c459126601c2935c75f24d31ff44255267a122146a932c81f24c726544e552618ec2118c36c525f937e27b291fc75f247d497605480d8a4b722144e652598c6617448c8c9df2321495e44688eb042d495647e888ca4a708dc447525184e60ee2927d2470c2149367c18f7b103a3d4a17cc88d11fa0be28f0c63523c22682925c20f06a549264f6914713414496892908aa48f446c42152458ca21b124efd147110a277a921c87b1149490609e88bb110548fe3fe86d8a47b14ec25b8516a4770fac427523986060c0404852378c6212c44d752358c62487a919c317076548c631f922f8ea220ea90dc4c1243548b63f8922b8ea218e4910911b107548a62eb9082a44f177c317868ca44b19543b28850a447221c34650bb8c7a42ea910c5650c72487e258860ca43b191c31148638f0e19ac431521b8c92188a88cc8130ce64462906c23f222947e61848307012147862c291d392a625ca8ddc7f30bbe207a8dac4b10c21467644688fd05f5466e3a8863f22a1465e332856b0c45462e2eb881ea2d709841d9513584aa1c5a832c95d0b3d146639e85189f833f043739064a24b401c40e9082a23f111c24051198f0e218a15cc2b9135543f62e9881e934312c44d050f5905246ea86dc03923c1428e4199196a123014c90d4cfd8d8e44924f5d1c52335277e413919c91eb0bb447a49d9906642424ebc04521f92746418916a939f016487a49c98d8e48324e3c82d214527160268cfc93871b1c8e949bd8eba47e24dcc253236926de4149118935f20ac8c549ad8ed2447a4d0c82b2269265e20b90da875f20b41d7412d807604b2374c6c70dd107ee01e81fa83fb00f40fe41f9807a07e222dc03f08b5116601f845888bb00fc22e40bb807202ea05ec039017902de01c80b6817300e405c40bf807202fa09ec04d027905060268140827f013409f413b809a04ea068c04b01a1033e02580ce81a7012c0694219809e086210dc04f0435085e0278216843f013c10f4131807604c222fc03f08bd07fe01e81fe843b013c10e412f807604ba236c05108d911be028846e88d70144235447380a211ca238c05108e1216e414885a8dd71b1c375494193be25024a8c9df12a1224e4f58892932b27ac4cb495993d6256243fc9af10fd24be4d7892e91d326bc47448df935e237a44ec9af1139252e4d789a091f726bc47d48a9935e22a249dc9af129524e64d7893a90fb272443e492d939224b2473c9c911cd22fe4e488be916727244594927939224e20f2c92703c923ce49388f292c326544b04957932a255a4d5c9b9135526964dc89b6931327444e7490193a224024a9c9d112a52496492898892ff24944bf4933924a24ca4d1c925134925b6492896c929b24944a6493f924a24fa4c3c987134523f64c388fc91d7261c47548e1930e238243dc9d910f525ee4ec897a9257276449548c993b2232243cc9d710f126064eb89809243275c49048e393ae238a3ebc9c70fad23664e287d6912b270c3eb4893937a1f5a398c9ad0e61079646c81e480e32254038488d912601c2445c88d00e1220e44580708033220c00c487f90fe0062440c881003121f643e801890f721ec00c43ab905a0eaa1d9c82d07650eb641683ac876320b41d8483b904e20ea421c82710852106413884090bf20a442f46119056184230ac82b0c291836415860c8c1f20ac30746139056184a186c75d06191dee418877aa3ff14f48ff51fd8eb647f28afc76922bd468613491a0992320c46485181905e46028ccc6712331441e02a910686b7091c1ad51178086445a0c0c8330301442641a910885af02bc16b50d79062435a116c0570459120602c848090cb20c443248679062219a431c83110c521a64188868a11b20c484646279066189a312c8330c490f0641a83c08c5720cc31546239066188a314c8330c5142ce32590b2909f20bc427414780aa051a06cc05301b1032e02080ca826f010c09b4211808a0842232c04708c90ee641a83b8877720d41dd43bd906a0ef21dfc835077d429641390a490a720bc4294851905e2142426c82f1099212e417884a99ab209c66a5207904e481a8f5c75d23d50a0e141827f1c8921e643c8018a43703640559219815a1d1a90bc481089a1fb290ac27904ee1fb4909c56d0ade00da908cf5f20461a2c814520f838606f405180caa41b1dcc375520b80a6015c1714cd5905620b466a520997d619745f05207905620a46a951ad80b21712186c30d23594816405880d1a71480e74a82b51f6947be8f7905a98d31ddc3b98c68a40312742518450a3ff1df425b851ca3fb1df429e87bea35b1df48d64889904e22228fdc26123ef0fd48fb51f986160aaa8fbc77713d3209c4f4490382aa445241ec82710790d161a28287120623c64dc88f0a3eb3e4c771833d1fe120fe413883ea147098485151f38efa15143df51198aca198430749e9907a44644f449118cc2215a444c889122147c62d687eca3df3edc373904aa3db084c17051eb8082011417f8269054947a61f18350a3cf1cfc3df51e58926471a8f1c6690d85471e8e38070a3c301c48e380bea3bf)) (q (ReplayFast.packedGroup 6 0x1f941a95399a73227baa18d097225d50be191813306a950b63fc83c7107942c68588856a5d71b9c8444c378ad64aaa615c76325d5309e31e87f7107530966138c37184a18cc6154c378c5e18f461b4c27984e30d431b8c3ca857156407b8520a7ab4f5423254298576085aa13c33d03f150968768480823b047c08e87eca7e312dc3c593f0a84711ac456c93f1159508644d892708d5507e3c282e0a83b5034441541b82ca16e40a344ff8e661cf427c44f789fe1cdc27b48d781da235c2985419865609dc1df5417825a50561c2890d116d504e2428443025e4fbc22c5411929214c2a07c007017143ae232876121d5503645d813aa81700e40748882a813039401c804d02122242a03c7390e8a13ea3d3c16d01e645123cec4a90ab21e9c3ce8746a80b46fc2f55403869a04daa00c8010dc1147e49f88c48a33146428f53ff8f0221a217bc88d11fa0bda9fec68b21054fee22c93f9926622829fbc1030ab142167e09084a7eb13b42ac53f38276004c10b52b7a7de04ba618c64d256d30a6399873d09f5308e61485df0bae308a614cc290ba230c29f8c76926214fbe49988b8a7db05bc2ff508b8f22422a9f5c68120054fa604c88a2a2731d2c89c53e79fd21a0c7f053e58916223a9f1c8190f0a08ac37a42a38e6e1d1415153e18ffe214a1bdc4dd09de1d1a1b9c37b0fca0dca9efc15702124f762cd813ca7b712dc27d539d81e24e72090c1210fd94f66084812ea78b04249e253d78d4e17e208bc6d3022d4f5629d85f8a7a704b400680b6a7a316442fc53cf86ca0d743f653cd86d21fb244fc8e1113d4f2e9a4812ea793139423253c7821604ba9e2c9c5278722f49e0c8b1025d4efe00680b8a77b07f49ddc21b11c6236a9dcc1e104354ebe04a93aea76f46e445253b58ec61d1c14786daa6b704b49ad813ca7670ca401b53b1812a03429d7c0cf275e2292465c10f02fa04f445f88caa75f46e405c53ad82fa4eae463889690b3425c8658858a7531f343ea93a7a25e4e9685483aaa27344e441d53a3a2a64d62972c6330cba4b929d0c7f70c7a20fa9cfc14d270e043c45388bf027935c607680e31ae145160239144a73b0284065539b896e194494b5399931220829cbc66125494e5640485d70cb6167a813d02720361a0c7ac53938e3244ba9c8c89313954e3e3e883aaa71b37bc33f8de2a717043c09d538981c2037c7a353878132033a9c2c0ed01c639d27ebc493091a3f5a9c1c8bf02754e06119821ca6ff15f4097537d8ea61fdc41e537ba6f632d43fd8d28a6f71fcc3fa8c94a6f3484c2e353779016453c89e89c2a6eb1fac2e342c384c20b0a88fc499223d4dce4c489eea6e307840fc536f90ba42c4348536d8e3627029b5c75310814da641a8325216d4d9e13683bca6cb44ac4205363a25620fa9b0c55d0b114d7e3c182290df54d76096935b916222f29acc7830e8d4d5e3bb885ea6ab0c941bb5353847a45e29a8c3d726994d3e3f8883ea69b0c941fd83baa6970c9420483baa693227445a44d98962136269dd1791a754d1e402885a9a7725a42f64d239a4634142ef8d3a9a47175c2e88d22a68b48541dc5343864a101c9825341901a216a99fc22b06f94cf63a88840a677046c0a353398f9e1c94306530584e64c14928533793e6279442e885b0e321f1441d5335864a1fb2999c80526014cc63b383e910994cbe19283fb07714cb63c1881708fe1bca995c85b0e4e1f441d95329871e4c9e18e90faa64b0f1c4e353238eee2172990c3fb071e0f4421c52ad87a64ab2966c7f7107d274643583ff07ae4b344e8884ca63f0dfc1bb50d7902a435a98ec80713814c6e3ff83e510994c66193822ca62f09a4153531584d20b92989c8010fd94c461348746a61f039405f530d902a100c968530b88124c2640a92d0983b1d4460e53078abe183a1ecc20f06b10c7e1ec831ea60b068c1e048678f0e219a981d1530e8d492e400924aa60320ec895885aa5ff16244a889eca5fb157c952529f8f064a7a97dc8010db14be6394860ca5cf1fe43a992e6a5ef1d4c41d529d87fa4a7297ac2fd08754bce2e985a2a5e3174c2c252ef8ba645ca976c751248d42763fc909d22754bae10786da983b1d4c60e52e9902e1bd2973c3cb10850c7e18f83baa5cb25c442d52e384f20ef294ec27325394b863fc883ea5bf03243b4826905fa0a9a96ec71b10754b6e44989daa5b3125496bc0ed22f745ec0e352d587c610e2969c08f01161802968c78710c917ee2ae85faa59f1d1415349d18e661ce44e852cd8fb21f7c432873f07714b2e3908856a5931e1c43452c7810a1562962c31f06a94b0e2608622a58322c444552bf841e1d8c37052bd810a180295dc7f72462446c4d052b98e3a20ea84ac18b21294ade25d9296a56b097c18b83b0a5671d9c1f88852a5630fac42952af901a174442d90b10d1d4ab613683b8a55712ec3268628a553254c4c489c10b120cd441152a7892a090c8d4d1a90a654a9640287f125294a8e442883aa543195442952858abe4a1290ec4bb24394a7e23f8516a53b0f44884529b8896119294cc3fd24a14a5e3b480c909f54a5684e860d0e3a1c94949c83b2256215a948c7fb13814a163fb863713be427430689ed25094a3e4938948a51b26344c58885212e4a2e41d92898e32215a943d0970c1a4a163928856a507) (q (ReplayFast.packedGroup 6 0x2e4450894d0a61561e49f8070ab0b1b9c10e5583913602e42648464a38f025c07491c72ac55606355951782de1802155c4ab2a2d0a861508739055555fe04a8069237222c405c8457025d55f649a846aaaf7147c2375579918224e42355577a17204eaa8bc16f2a2d50de018822d065250da377c6ef045a1dfc38b54a5a94a17aaabac4f519e155ce221846aaae305c4ab7c4ab0bf952dea5b81c6aadb009400e84a1236555aeaa3812ca6270c749895569806611040a3859108d5559e223849908c9559625185f8aac703a426780b8aac303a426880b8aabf025c05c554182a65502aaec8130ce64b22a9ac949128e249c8dc95352ab7121c23555598c0a2f62aabc14d239a04f2aaac2570121554e09d838b121a230aa6cc14b27865362aa8c0dd275d553e39b8520aa9b0254aa5c0dd019d552608e8146aa8f22c446881c6aa8b0d9c1b787ecaa8723440e855418212538aa9fc59d08d554f60898146aa77094486f48a39146233aa9bd1b9125654daa9cd0b9270d294652a8a51012154de26984592a6b004405c53e580a24f92a99c01d004a0242a98c01b00460242a97c4870a614f4e8dc93d2802b005400684d327f602e2a96c4d3017154ae026917a869f13c4232434b826e0d2c1a787ecaa531e0c37a552782a64f1a052c0a5014e1d1aa92c5b52a31548e25381650b6a17e2a90c2bb01a1527e122949eaa3f234c0e3551d810e023c065802f08c9224601d8890aa3700ec0ab8493112102ee04a84cf017554660b2933aaa2f010407c8090aa2b140c2868746aa27232c0be8065119a227405c5511890a110c2358459125624daa87c519096e145c61494cf8f16533a68ac7f1107933c668a8cf099f31d5c8ee4cf199f233c431e863f19c9345668a8cf8aa1b195c0d190d485ab0b2c16a8746aa17042c2c1941289bb03f426e80a70195227e05e889f26e15426085833d0259541e01a847b0459541611a8384aa071a1c2be9404aa0305942da8146a9ff2234a7ec90d070953ee475821aa9f300f40a8804d092e4d4aa7bc14d021e473409d54f58216055c2be91cb825e472c2f554f38b76047c0a354f184760e12a77c4c10c5153b611694eb805a0362a74c23103c207f2a73c257049e1b6a9e2c14b2789001649c9179000a11aaa72c0eb28c9538e0e4910f025d434e08190d2a9c300fc2479178a79312849e454df813203421c3c159070d4e7e06f939ea9bb0cec0aa812ca9b7052ca6cc1090275535e2538600a9ab23744838384909b0fc43b388711099534e1a09370a9a303c4a67c0a101b15336022804105510e368bc881d12160e32a65c0e52993025c05b54c782d618029e9c8b127a553160b8849d0c01530e460813ca98305442cb94bf827a473c2f554bd81ba45e2a5dc0e5012e02dca5cc899039152dea0688cea96b053409e54b38cb652c62b2860ea95f46e405b53f5894203f42748558a4ab03f49fa42f5a4aa0bd2a56c3f129571ff442954a98312061401b51758ede20148974c2b900230aa02fc04d00be39c2889d1130bd517b61c591750bd94a3e9478530a94f223448690e695d31ccc39c82e4953724e44b44a8d8ec61b6202fc05f1002014474d8a8d279a3a92546d4a11cd6013c74183631d16017c546857f15363a5a546ca8d067a39f43698ead103a2ba254dd4a11cd6017c3688a9b1d59529649789689537017c0278e8306c63a2c40e8ae9153615fc19e8e970dae39f202fc0511d36017c9e6c1650b72346624e85fc80bf013c741836b00be0d8c74545c18982147202fc37f00be39ec0b0804f1d06014474d8d7506e20da48888147089b16f42e087ec80bf013c74180511d3635d402f85bd0b824f320e7c1cf11a222c4096405f9d4a52940278e8300a23a6c02d805d00be11343788ead06c63a2c40e838b12123462226c04f1d06014474d8d75089a0dac1b883632222051a226c08d090211341b893cca94b014474d868b0d023a7c2828eaaa947441c9e654a182be445aa4fc1e704214e562b29394a93b0c9440c837686570cac13b83b8a9371b8412886d8a9331d8423086e0a92f1da4154418d831a4b8aa4ac4390f6e10d2858c5df100a42c4347549381e64972a48c7af0f4a1d1aa47c4bb0c8e189a4eec7eb13b952363a2827704f22762a45c5650c29522618587baa90f12dc29e929ea90b12ec311548391522332a40c6330bbe4642a3dc9cb10454bb6406856528f54886910863925d951fe3a9947da4fe215aa3dc63325291f0e8d187c18f861ccc3e054798eb6153c3dc547782c2051a849c7eb0c2e187c84983c0a8eb202431985d728e720ec92d881ea8e31ba440f84670b9e170a434c66f10d15146a288792a8df119c2918516a8db26544ed546b93c626943c949dd8c56131c4ee54698ad6170aa33c47f102e170a488c80d122151964478d18a8c70f5c9975335906a4cd2a30c9ef1312207aa2fc801041e51761f08352a8b7199490e5459863a206c1bb48f981ce0bd405b91b911f1515e93186e8a8ab44bc39383aaa8a724044c489c1068e15e44115451931226d2a27c3250771513639583a9137d512e38687790f7151262fa86c2a88f0fcc1d5489593562252a22d373225d510e4c7868ca88320c440a943f863a1fb2a1ec76f0e9a14a43c9543b84be0eaaa1cc6fd05d61e52a1bc8190fd950d629d917ca867) (ReplayFast.packedGroup 6 0x59440c75683808a010415056818f12102c846567d818e030c06c46dba80259f436d567f889659f2979c80925e559f62528464acf714ec9ed56798066063a1ecc80107b143863ad90e0acef03ec0655675a24659ca7fbced70afa160c7fb4ed39da615ec76a548d8ca203240e149dd8dfe1e52279c27307790efea4689dd077d138627084f30e8d59ce2af84b10c2559c639e84f4acdf1dc43ca566d838603ec907566b840e00da928c40724a159a6b26965508c9599e2248464accb20242e98822acc705ac09b566180b211f401b565f849208b2a2bd457104126564ca89b0a83f1e2c17052678e7e1d14933533f82ca051a7fcc22b283d375640c933e9ba737546e988929daf400476b857f1ff159762af8612acb7559c36c849f2239113e2278574acb31c5c36d5657844a0b7aa4dc465223b526c38b86d88ddf527c377911cacab593404784a52ca9452e8a5822cacab084436d5653a89e1cfc8465263900e1db437f86eb24c62082b28c02f0ae9593e415855f137d427e36d909f0dc10f06a4689dd07815936370949b042149ce48885650cc249cc4f6564b86161d743df54338fb250cab24c163028d591e115881927c60dd437e837f104150e63c282e128721bd2b22c6fd0f29590e3249641ac7a52a431286270ae6131c01b563f845207c2b1ec571098a188a2a8c20303e1152e2a8854aac771df4333851ca7334e648ba518d8f0a4f8c11586fd231952664ed8727293158e6136944eac6f09a43ae8746a73714ec9cd50958c924252a2dc56b28b5493e2588639249d58d647989e6a4ff49fc89745578aaa155ab19d42d231e4c92a1dc317078a50ea466c87f119a05f29fcc25527f117b60ae85eca68b20d49a250f58d8e43d2090c829024102c63a080b0abcb054caf2557f82a655faa81c15b2a0554d60749534913f08c444f434b82d20d2a002c0510009538e0a994e2a32318bc8c853d589364f52a0bc155282d4abe32f92aea42b20d490a521780b2485a4d6c3ed135902fe24680beac0b0574b0255fb892e57ea9d7c0dd275d555e0879556ab0b08dcac255b1900a56c2a9bc0e52a6d58c633e9540a89b05340e45409829a5022396c72d28994ea639093a8a4b3196c92c51e18abe478247ac77111e9275e12289d6ac130544b0447a984aa1ea2af9c4972be557a60aa95e8a36701548d9545d871e5172a84c1552a1158be0719386ac5b038c06746ef84961bba9eec15127b902ee07180baa9a708c4a69562b82a604ba3d3c2570f4d509e11d942693bf18dc4ef41e58d960792b12c4a30bf957363b09624a2130fbcae643db87b64422b14c15f2a79548e34d9522869f128c1a7537184624dc2a56c75f2959500e0b49402a8971d5ca25535f90324d7aa67c0dd27614e260719388a70b03bc9c24c1d8e96307296fc3e725bd272640589c8938b052c4e249c39016270a9ffc0f1299d017e025805ea57f20449ff509b90024afa090c6c72136453a058c1210162063ab13c409289d576619195d8a18745048618183077d589632a94aca397055c8e55195819212ec85184fd0e8e06140c484612329588e1098374a62f0bfc98b562187e22142b0fc91b13ce20faa4cd0cb075549863899260935b200410789ad293209bc1358037064604cc1ac561d8c9e52aab0dc4bb0c9a189ab0cd5670de5585e38c871f274d517e18e838f28bd585640c86faac2712ac30051a584a64692b08c7850ded583e1268210a94b1a14a525597ab2e1192b06c49301de220ab05c4a70bf94fe68d18716817f03a4267845f27f202fab04c59b021e04f2b03c78b24b92a6e2ca867f2c0e2a6c2f556078b2a11aab02c81d0715580e0268151111d4bee97d8210ac0307840fd47a98f520a5c18955ff80de019c05f93f908b557f63c5851aa6ff042c0ab937eabf7090cafcc15d111d57dea4f880124c157d63ae87bcabe7057440e85f0abe300fc496888f00161162af7c0f524b957b639f87450a4157ae44c910aabd30cf409855e7a37256629d7c4d3275d57962c194e2ab4703f4ad155e389d2559a869c25521a5578605880af0e8d577e08182550f6a0c4aaeec1010ab1576e15a94deabb30c8401b55d782060c4a451c8a30391575622393c8aba71df425b875b0e8d57463a884b10c7213528d9c16123655296246857b099a529422c55cf90261deaae6c65527c1572e3ad84b723fe572616a95c781ea4242ae2d1370f2d517618e945caaef4e1c087957685cf470445d80cf001a04ea16fc2e70e7e0b7aae1c6c70eda269aa55c75f2955442688487ff0e72214a4fac9f510b9570619283fb255956ee0b095bb028e15cc31155bf840a07c2adec76109f549461929250ab770584a79933b0c5156e63f18376ab6f0e3c88255b58fbe0ddaad9c74b285956c63f8947ca9b30424a6c53d982964f62ad7d10729e61fb2ad6c5bf028d54d6a9a952eab5721b43bd55a992d217ba88fc519223e559c25b87830a39569e23295670892145aac4c0e92b1156968dc955eab4713a406555a1914e4e1aacfc4e908c95676a9484808243048c090559b89a2566604a9598ab0b0aecac2559981ba02e2acbc7610db50a3e1478746ab2b110caad55938cf61814331559183c2085aac7c03f091a45e29f4c1c927d2233aa5cd4b90171563624e8090aa570534a95558b8992557aac4c097129b)))) (q (q (ReplayFast.packedGroup 6 0x351c19287f3255a0f54928934b0656594c8908175030627ac32c8213257e4bbc98f822d1a6a1d2c41d89e113b6167c8ac96e11a5934d66a28d35260e167c4b9531f81160e4cb6e52ef8c6e3094650974f1a5a42942cf89e0a57f0e3ca9e4d5782724c7a6a3c7d11a871024aae4cd98b8e53142e64cd5847e529a3e8c4030fa22054434459f9012174c2ae895d1312167c94190fc999f32a460645f78dfe5ac42fb879499530f249be47d188061f424adc3c72c3d1f463e88cd519b25574ba68ca9257e2fac1f386590fe6333c2af863713be256c4e68be70e9620ec4f089db12a6456484c96e10e522f342e9880925e64bbcb324ccf8b961fcc6678d451a5a32843a5855d0ba620241e38317285a379496d4ca999b25574ba68ca91a8e336c6558d591a6e355c18b86ff2d16273487e4ca9902a557466c974d19aa1fcc96486591a86157c31b89df12b627345f3874b195220ec4f089db12a6456484c96e10e522f342e9880925e64bbe87e85892552043c38294169a871fcc6678d451a5a350c650874b0aba20243638d55862e4b6ca164d3384d20bf47fc4cd9a8be1f4261dd11b2dc11f46ba69753080655743e892bf0cb233545f587f317ce1d2c5ec855f0c6e277c41d89cd13c2276c4a991590c1a4c1c3948bcd0ba6202487e96650b124aa438289998216505a3e8c4032e9a20543e8865925911f4666a87f317d61f441098c3b06fe26643a58ca9139a22144ef883d199e0f2461a4ca98fe65994b588d32933333646548317133130ee3f9837506e60c5409c89990e9630ec2af863713be20ec4ad89e1263a4bcc6994c3b999e30d46968d4307924df4b7589e0933335142af8c3a8fa31fccba789df12b626644e692ef0272355418a87d106ee0dfcb3288211a6a1bfc6994d558abe30ecb618be498771fcc61d8cd91aaa0f249be931d13c14bbe97796c32e2634ca977cd551a6a201c977565984225954b2c574f986a5d3c650946d21495d4eba89752aeaf03fcbaac24706255d4e1c7831d07c6205420183752a7b5a7c09a953d2b6d5d46201955cae9f3514b618d42ae9b205420195aaae97190491753b3864e4ecaba4d029206220747f854cd8e8a131426394cd006d1b6eb3586daae8f188c0d1862a8cdf15ac337862aae8b1d143145743831642aa1acc04500860d62ba0c64f215d21a633892c89027204c434573f82ea42aab9ec77302415cee4f2922eac331de4b0c573982ea3fda89fd13f1341083e3b1820eae6f1c3499656198e1a586436c573592ee2682b99c64b10a55cc64e0914725f15cbe3be853d0f791f5e41487d6ae5b119c847572b8cc24a12b94c777225d5c9e84b9174ae4b091411653358ffa4cd2a18c76f0e9649fa9d4d43113b51f5e9d487d71382246c4f79454ae47453cb4589eca7531cac9d4561fac3e271a9b1d363225d458e3bf9162ae4340a480b857f1dc558de3bf9636ae3f128c300571d8fba1732b8dc0c9037d572eae591fcae3319c4b405717931243f2b8ac70d0f795c4e2e9880922e559f6b3e91fead4f12ec95585710ae65a9c3a357118eb614f49ed570f8a7a12dc27c570d8a7a12dc94b570b84265b0a9aec10902964d72b84c3df24a15c1eb4284fc87230c7409a839106a95c163c086f2a72320249c890fca6231d9c98856a1ad4204f2b81c55b2d495c063fe875f0dc159ae02380450dc11b6eb3586da92df25bc4d056ff81e64242b44c6fd26593d562ae96889c7b38f47ab84cf1ea95bf62ae92f2adf712ec27d56f98dfa43f2b7bc925003104960a2856f02495bd640c8374ad271c349f1531d8d8e4c72a00c5d321fa0f66b6b8584841f083ca00969307b1485640d9214ade71924b5556f18f061bcab77d5d90fd95bb609a953cadd71fdc41396e98aba5a3ab73c4c10c4d50e629186bc844f089ca1c56e58ec213e2b71c041008606eab70c637260d5b7e24a9464acbb18dcb2e56dd828e0ddab6dc495111d5b663c5851cadaf1bf422986d8adab125429856d382aa1622b68c6bd037a173cb5256cf8dfa4f8ab66c05700b21bea474c21711d22302b4bc1e32d2e58324eec76d13b95b2e45e88c902f55b2625884d6ad8f079c1bc56c583ce08b2b61c76d0dfe201c37556c18ec61b72b5fd1c303915af60a688d6a973025c07294b8ad771d8436c535da6ba04eab5cc10b0259073e0858153039d5ade88781c8ad6b00ec01f858cad672524496845aad631bfc4038820ad5f1d8436e568f8d8e5a3a440c8eb11015ab60ba96ab8982199c31356a9874e3fdab53c27504e200dab52c1270b1149864009260ad470324a03915cad4321fc46048d992ae2362b4fc9d706a15a762b587ec89b318d426c54e787da200484d8c2b041e0f6492594e7094a0a8406290fea1fb1fcc87e569b936a1e52b4cd147214e184c39783aeaccb1fccb3252f18aba4bc2b45c7f32d1546163c59184ad2f238c10b569584560dd2884c7652211397e83584cf1cbd5a4e22981270b1943f640490fcad2303b4a7b568f901e2702b46c21306fe0dd2104c65101923b5c104568b8d8e201cb27455186421542b44c5d30b1159ce08a8136a8a71fcca29548d894611927fbc6352ce53b5e1f681d5026a5232769cff71da63b5ab3ac635096259d2104c7690e7e30a4a4b94cd0412152ab43c66b259115461358550ad0b1cdc3a282a8aca3) (q (ReplayFast.packedGroup 6 0x2e722c6c10d07d652ac3278bd886ab4bcc2c683f52c3a2f64a2a961f0c5a0d545c483170ede529c3a684b124e6184c5b98d371799184e258855f100a20a43f9937d263a0e9c805458dac3e18b49798829100a1fccb0e8bd90abe51541aa8b89062e45d44f789c10e5227b48a3861302f205dc3b792730d961b2438d89891456254cb5a972317ca28bc5e68879265a1bf49c94355a5e651543b7961d17b2157c08683eb0fe60c7488487ff071e0d5409392ff29561d7ca2f83f3080218b460d91750b1a2d6c1768b72ac3f56ec086561da6960432addc3eb295554f62ad92c2a7c30fbc9f054a7821a0faca558655175d4bfe97994550ede157c08683eb295618b432a87fd23021d7c402882f0fe60c741c7945f265250bc1a981270352081c21a82eb18364bfc5d7913f0cb216348ba83f52cd62f345b98a3122ae454cb2d82d5219916364f889ef134a254c3ca96d70b194bfe2af87f30ba64bfc4884c1b8e9e1d3460d5455821a0fac3fe918117cd50ce4e089730c19474e2c491d30c194e4e8ba89ef131227c44d2876f100a4e643ca8793103e0e04b06537d90521b1c3b98894a5e74bcc5f6536d8eb221c4428534b87d6587298fc31d071e0dd2979c10d25a32054201886b25a14b56b4696b0a57f0e3c96a52b98e1a1eea8e2c77f10661d6cb535065872a074c21e500b92e63fda086c10d17d53fce18282de9f2b0c941ea92989bf346f409f4c85a0ca27ba3e8c0ed048645ea1a8d0af032e42aa086c10d07f604343e88c8507e62fb4402840106a1333e32690ae998f1cfc1534c85821a0fcc3e88bed100a10045b98b9d0eee44bc4f688851952517c5ad4b258c9a5212086cb2525de043262fc7772b610cce3ab86d884cf08941ba410d8fa2317c40282670b9604341998bcd0aba333c2e98b9d198e0fd42648b73190a1b1c70a8be52d2621da6abc7eb276613143154ccf8c822f34663c55d104e1fcc5ce8b89175e0fd418b8b7325be2d6c65489e113124c7487e96cf17c930be3a995b0984b27844a9858886671f445928c5f04ce172c08687f3179a15742e9833307c62e741fa8b73184a19345d7974b13c2254c2c4812726513096812907f185e21da199c7d118be099c0868b250c5a19041c783e3063a2e746128baf07ea0dd45b992df257d043613385cb18be2014592810d06662f342ae85d31bf240fc3268c8499774e4c41d4c85904e1fcc5d78b892e964aa44f04333821a317c402833306a32e745b98b892c660f1c18b961686671f4413385cb164a19045e685d3208621dc31683330cb21dfc4198a2d14622ebcb20827121c10cce133810d0c822f343168332821b1f4413385cb18be201459288270fe60cbc1f1838f179a15742e990431bf2402c7f98877185e2dcc3bb912f13de254c4c489c121fa090c1a8862d0b120434a0b43518fa2099c5928c2506a130be4198b9d07922d6c26096368667174c2ae82670b96317c40288270fa21fcc6fc904310b621dc4f789ed12ba26244e0888525e6599409c837f06e60ccc1f3970d201632ec1e38c848667527c7ca8333199e31da612c3e3071e0c743ec87e3103250cc1aa96ed06e6079c122822d098218a40c88439185e10d21a8c3e3071e0c741338c5f100a2c943e887f3238a56dc1ba96ed257e0d4402282032c82196442d84c113de56ec6ab8c25198d3196230845094571fcc2f283831045099e59292ef164a206c2b5859118be20144198603104e1fcc6328b9d145628bc9898b89078e0c5c41f89e113b6425c865945507ea2dcc855915702ea2f941d89189263a099413386630ac2158cb7b52018312131c31551f78eba0a9a6abc55d12ba26249798d572cc9457639f915c98cb2c9462dc62d215d30be1828876964b2c941fd87d1185e2f642af863718ca2fb2617cb250fa230ba61fc7730dd930be192881b238a2f642af8637187e4a9432c83d5289e0cac1dd874504f2060c5169213185e00da61fc637064a4ab440d91c50fe62ca461f83d50ea6513c19583bb268a20ec3a2827902ea060c3ee89db006e45649838659185f11e42e685c3028648043004c2587c60e3c21a843910ee0c2c1828c2f18b60f2412f875323ed2c965928c2517b2157c62f8c65a54a30d63308bcc984b1fcc63283f308022e746128bd90c6e2dcc4ad8b88984b209c3e887f3184a30d42af8c5f100a2dcc3bb912f13de27b44428d59107620fc1d0936c98bf1f445f64c359a92317c4028777225e27b44428ca928be30d2612c7d10c6e352462f88050eee44bc4f688851952517c6124d59a28e221495c965c9a870f9c17e843498cb209c3e887f3173a31945ec855f0c6e2e245f683c7062e201441f87d713c20fd498e8b731a6f455c5f24c65903616443e8831d07c60e3c1ba8b2517b2517c6324d2d87ea5ca2632ca2f14562fb42af8213063a209c3f9969f16b6049c1e4825f0ea632a44f189e112a616342c485e318ca2f9411591fb16e531964ce88050d8e1dcc98e86ed13560c6c18c8443096a21ec49b846a964b18dc5ec47d19a5a1f4420488152b563564ae08c3d0e9e2c9419291c507aa589c928934b0656594c890827918ca060c01b86590ee20bb46a18d3713d64c7ca83937d0de6167c37e969a9a5b1f449778d2ca6fb4944195822ca5df062c6a3c3d5269934d61c983769a5b1f4420488152b56) (ReplayFast.packedGroup 6 0x1dbc3bb8c548b53176423685a8b05b2784613582baeb22dbac14d12b10b94d862e89360b04f21d4bc3582587ea2172c11d77908fe4a7c9af814522a54e3e42e885b0e4e4e3ac10c18b0c55607e4a8898cab570ffcad552458a9e4912c0ec63b303715742e88584b033237c485581785fa0a82c0ac38f086d5cae406972ab0271dbc42e52c38c9a4b0a61dcc3b184d6046328902cb01f042cc06c1532ad55a3620188688dd727844c489e3133a201c3f787df0fb21bacb468820a1c31dfc870580bad9e46eac04c1753009601e3a58c26b00b3fdc88dd11b2e95600e3ef87d92d2960066ea93cd211d5d9e1f197669ab318dc6ac57ff80a2013c61f57fd900a5f5292dd25b2e955fee4378862aff321bc86b521b8cce486a932c80724ca2722bfbc77f060a1ef2bfac5b50b955fce403874b0dfe51caa36c74b2d8651b441d57f1838a0f8c21a57ef83b64afabf6cb7b05da2d8abf5c2eb071e5f9abf4d11b0c295f9e1f181db08695f96860852921894cde24e8480a5cb0c2c8fb52778c6244cc99b885b12ee1f3cbbe497192e244ec972885d12ee1f1438c9276afc700ac0a357e182365f7e054818eafbb100c433555589525552bedc65f2fb320348b457d790d65ed2beac65d25095f4e32e913eafa3197442e89df13d95f3e23a8518a5471fcc3a58637254643f2be6d0fd26e624429f9c8bf11ce4fcabe5c4c92acd5f260e497c7a37a536abe2cfe51da215fc7ec57c38b6e1462be0c55f0b09482e2e7857f24155efe25b853d09e92a6e2448a9aa2df14f43be916ea30709cc8c1573b92ee5ceabded10f02615ede3ad97b6a25b12c44d546f5a25a527c37a5163906a458abddc49108b5438641990e0ac771514b1d560584865812aedc0e12bb54bb632e92ecae2b1d5cb8a4d33880234ca61fc80b187d5d2e3fb974aae1f1d6cb87563f864e58fa3d3c0530f4d5e963ac97a4a5531fd495456eb97965bac5ed52f587ce4bd2b10c7672c415ee62af863725f2210c38d871d138225cc84c570590225c12bdbc54f0f7d5ed61f59224af670f1462352c38ce24b0abd8c40510d15ebe4368c908fff093421f43ef87de194c3ff57ada28e26babd5c98b244d1696028804d0b495ea63af966aa2bb5a0c419864d22b95e9e38686dcaf4b21c498d52bd81124af2bd1c63b1a0549a64399268a8a31db437f9450af431bf48ed579f8eda1e4abcec09911955e6e202955caf331d7c3fe85df0fe6254c4c482feaf2f114c37e923eaecb2fcc37f8bf8a8a351448dd52698ca649a2905c4d50a461b0a8b0c1db07b319a48b042ff87b246ea151c75d2c6e09a48f582ff24161eec3df976505454d6e084935aaf2b09841d5565382ea594abbcc8172ef15e4e3be851aa46b1f4c91a57918a521d343cb578f8ede1e4abc6c4a108c9307e3a68c1ea1c720cc3c290e2ae2b1de4b8a528da51a1a3265dc9cd1396221484b8cbaa6071df4981578b82ea5e26260862aa97f0544a5f577190ea5dc28c2c83323095e1e0ed97748fff1ffc4274cf3a65a33cab50c1512d415e163e9860b2ce320b412f874f13554c464179310a8f31d6c2a784ab094659c4a3c5249a492217abc1c25f18095dd62a29774a62b1e2c98a57818bae1a32625c3e318955dc62a79770aeff1d1417157758c925dd2bbec65d24695dee2a286672d560654360577988fe1732bbbc77d0eb614f43dc84290f79476e3ac887123b55dd633386c0aee75dbc0b886beaee31d6c517576f8d7e582c36056f382ea5bcabb6c28b052e1d1abb5d0ff03855da60ed86692eb95d9e0ed843eaecb09442ab5763822a598abb0c30b2ec11bde3bc86f6aec31d748f947118e22205c3bc975f88ee1bcabaec6512eb7153c3605759a65a2dd2b68d32d173d594eb6881bf0a46594aa1cc81f0f26173ca1c44bd818612f427d57318ec24504b988036aea7119c2d2574f83165bca2fbc76d0bed5d1637f89c2ae671924857573188c213d260dc7f318351b6e3ab88010db55c6eb0b927ea727157c9c956f784c25bda988c78b26215c4e3bc88170e1a1bcab6bc0252dad5c363ae87baadef0eac9d4d18f10854ae63bc92b8a72718dc9c9871b0e424ea441d56f1824e0d528aed15d23295bb6326971aacc3598437d4f558fe63d52b6ec74b10755b5e03b8136a2471b1c3ba9122ad3f094c87f52a18eca4a82b4dc08506255a2e23c8450acbb011c02084fcacb718042e443bd83165d141de5653816a135a325c4bb0c962d6c3ee8622ac4f561caad561f8c9e58761f5936ca94f0594b094db18eb21ff4b0c41cd8d921b2c6d8887f03994be64f089db1382456497c41cd91aa072e0e58065039951563c5932d08fe4334af68519096e0b94254830527ed089e1388226a5474a8c4e654018c9a5c3295cc75725714e9eb4789e09953097c1e48ca9231e0eaa9c9c827137e27044f689e119754e4637f86e8a18320148b449b7936e430448853458ede244297fc82b10ae27bcb9889eca5e70c5c8b3c7f30aba4e42805d5671a6f2064b784c1b8aba50025f2c98912a61fcc2c796d7103d2dce0a3837296b71d94b994a2f860a459a1aac5d30aba1fcc4a9898906aa162a309c317100a16361fa877704c24e9a1aad6d721f904362c6810d25e651541f5876f2c3e18b432a8baf096249cc1aa83fb064a2f345168a310ffa206c9a2435586aa))) (q (ReplayFast.packedGroup 6 0x28743c597a91492120451a93e30dfa290c92dd25b21f91206bd48a490c82008437187730902145c2918545147a625452143b5ae8229248558175215e15ac50b84c10082011432c83b51412333cba38a1106b25d2c50089db062e0f1c86583b104be605c4fc43b5a4a2101c1da9304afe760d4bf943ad862e1fec32087510759621640d8801063a5a729d4c041008e62121d6c3c727520eb2c41c2fd2d05513ec9886592d02648c0488401144a6484020804714a2292432e8a2d325228241399165289e05d40d18a17300a620c5085929942e455c51a880b0d8e2924415855f325218dcc9a8a3d0e9620ec4f089c1062a0c5cc968a00b26b0c1443a875723e564ce3a59150b263648c04897a98ffa5ea2c97c31d325b0e3c1ab435990020c741ac592b862e6322c94c7f31485648e32c968132462942c93c05700aa1fac3f1837cb24b015c02987450e7a0ba2c91c059211e014c02a86590a32433426084b70e6e648c40d85cd31264a6c514865d1462151488e592394421984514592194a228943308a1cb23f110c038893f27a211aabaac0f52ea9647607a8312a97b00e402594bc85f31e4424a82f8b237038cac75919848e106c1b94863902a218ac59c23f31655d4e69b975306ed17b640e85ec997720143fb8cbb1041320e641863718fd645e2c194d8b22b42bc6785913917604f2abdd57b13896446032813aa9ab5354a7454fb83c2019ca7d557980ca01a4abc813c91d323a409d590f9162643646881cab15b46e445898ad01714d269a4955eb217042ca715909890e45e2c83c48b22f15adeb5b8130b1a703d4c6955a5ab4a222ac82c10b1121640e0078216b203095c8a251ab892614c48d585eab1ff628c5df58fd821e52fac7dc32f294163e612b90fea6b7052c9ad48ab91d622aac7bc6050b3a232aafcc4892bf163d61e48842b1e7058499d58f1812a5534c77d3b7016d63aec7598ed178e18e45de58ed8c6a19045f058eb976e2eb431b8ba8b1d30394aab54b7829a043ca5b58e791765ecac72c7b727ed638e25385feb1c3044ca80544d8cfa5132c6fc16b29ad63762f598350bdd636e4e6881eb1b3234c48498d782aa08ec19e8384b1ab025405b58d385a24972c65c10b319563462c889c4b19f03b40e458cd809e08dc445554b812a633446791c12a9563360ac910ab197054c09651378f2a44dcc2e58c986ae2a82c63c0df318b0344c61d1c12f67233c0e34c17982e338cbd98cb6a2ef45dc0e358c181ca519263ec28121b514de2498536982f305c1e583c918f962fe8f58a6ab17b092c11658bb81d60beac5cc63d0c7e33bac5bc33d282d62d606b82e4b16703acc1858b18676271ac57c3df173d62b6006962ab157100421e4d1b9a362fa2c54c7390e7e1eeac53c6ff17e9629607291a782a6071a68dc10d1a3544f625391a6987f462489e8c3eb14704345f458a1aaa20b02c4fcf7f20ea1a0c843589d9efe41fc3459074b137043456e58998d121a1c838547b900a197431787f3306a4a1ca3d5897b06a208a85bd3b3216d4e5e2b29396b12b1d443f886ff28d648bac49c7d90fba6082aa7c7332a9d62463f897f2a90b15aca42586589826192c47c787096e1482c46c07b00ee17e28bfc77d00b2014c25b917e902301dc03d86008f031e0440896ccb11701dc03d85fcb1131df439b85010f71621e24e84a70a2d5d0e3be84c110661ef4ae3851aaa770114a9d43bf97425d0c1df582180aa01642e643bfb0422e841df988717cf2f4432f8be6b10f5d3c5d043bf8cb22d0459f83beb10b191cc41c53b09ed490e92180ceb0432e841ff98211741620633f8f60b043196496484c10fc66082c3fc2d521211856259861491470254451587d82a2232aac6c0592b1959763a287392cb961ee25b84e9088e146ac3ccbdf0cba2ffa1dfc18b07aa0efa409c76710a519be337873d102561de0b1933ab0eb404476f857f204961ce3a9915a8be3259c2f85871896e14ec28d586f87fe618e3359862b0db0f2412f83f530d71ddc4f441218ee6097c3aa8120b0d3094c18958678c7248ba971c0d924ba4b8ac32c7870a41618e4378866adb312dcb6c5815a29e44f44e456ef87c26052263c8011066131cb7747d78aba20343eb485f9016217ac30c2292c294a462af9290911322241d856c9a67606f29d2c7510c725b2298bc30b262e10040d2843493d327a4c3087cb2749618689787c513d1617e43590d4b0bb1d2c41e585b90ee10fac2cc4c90cad4a56b8286d108a10af62b28661101a4a5215cc2bd05715a76419969cae371004170923902860e541b95689828a0df247ac2132d1223d2a4cd6172e36526441e4d5ba11e08ac28982de9a7f60d46ad85d11a7d0d5e400804500860d5ac2bc683206d615625889a8a9cf1d8ca735853880656dac28cedd0b06403ab83c7692e0d613e2828450b09b21d4361518b9012462ac25c32f070961263ba86e8a62f1d7498b56d38bca5b4c412584783d209eaa38c80728e11bae3b686eaa9131d74a4458458a46489ac21c649232d61065d283f516f560fe1f986eaaea704e4ba9583d977a19845dd583b8efa145ac1cd8390d2203ac0728288b07303bc0748288b06f04eca7ed4fd11854a1e8ac9286b06b177c086583388f2145ac18c15903a245dc1c2563b898258eac17c6690b8531561c797668bb3) (q (ReplayFast.packedGroup 6 0x2ad4572ca5d15c92c36130986a93d30f244f44ab58082011cb878ab496131fe45454aff8cbe215a52eca5d14792a1e1ea932e94bb2974584880510162cbc3ab8ac694bb010402389ed214e2214ba5970f325e0a945388a8715fe429455295c114b92c26020804716125c3c5084b09854a2c14b9489fa960b0a944fd974b13b645641fa8a09144b4bbc1ea934d2e72289257fc3f526492b3e021804103b619240e14ac7808a011cbd343dd87ba5a0a556d11b13412a6631b87f70ea2491c4d04a97a2d2299e89596dc94cb16e42fc450f808a011c3b086e0876b1dbc3ca435787aa10ea152c35700fe01f40408083076a143c4ed90972312020403f807d01060ed415283571492143c4ed9097218227844c487f1100a299c53286fd103e1d5cb498ae1306a0c1443a91f28a1f29242878753054a1fc441e83c324a20d645424a67810201fc03e8083076a0d5c15288051052430442b885b14ca2b94595872107e61bf440c822b13d6455c98f8aad15fe4bcc54b4a65808a011c9f18b2b0eae1b72287c2a514920d5c03f807d0102020c2878a5f23d6620c57283c30ede1d2c1da95b08a1f143c1ea92510a1f292428783c33106296c1ac8a588a1f0d5c52482a50fe2201403f807d0102020c1da8a670a1e298e3b7874b28f9143e020804514c609a48f582fd0a1e2b1a531ca4906ae0a9440292850fe201040238a5d14c6299425d875b2ee213e427e989b306a148c316928c94cf020403f807d01060ed41ab8a49054a1d44ad8876f14ce2b3c5324a6786ae1dcc3b791eb1a662caa152c041008a2a64533826905fa1d8c1524a9980fe01f40408083076a29243a98ae70fee0d5c54c883d13b6425c8c48b2f2d262fdcbec915716092a661e183cb06b22a6257dc359150d2926bd48a48950b429441e83c915092bce330922095db12c431c927295af013492049eba2ca0c948ab822b103227aa567d1eb13f12b063e79168956719748604aa18bae20244114a6b8e9259aa51ac74b108124863a8924e904b3cf41a08f4c8dd7068c855450f8ed20a921abc50f06ae0cbc1c78a3486af143c5798b451f2a20945598aa107d62d241e18357010201fc03e8083076a1fcc3758b370f0a2064b498b3f30ba27842cf915716191bae5a28045008e1bac37e86ff0dba1d5c59f46eb96920c5c5a287f3105a020403f807d01060ed440397b9163e1b8c20086eb0e2e2d1440387f3158227844c4881f2f0e60d2375c045008e1b7c36e8757167e1bacc2e4825810201fc03e80831f2a143c1da8ab315e60d6441289210c5a620c53597a904be2a8418b8b4516924b9c4ed89e52196221c1d8817515da07140ed8ace9243010c02081c315e601fc023808312422b5c808902b0afe2b4c8124ad780fe011c041857d0b06404c8078ad38d3e1802490caf300fe010c020804701063b6c7178edf1dc2134c2bd8ad31dba13dc34d860086af020403f807d01063e5428783b515e62d143f98ab3008601041ab892106b22a84bd48b49078e2b044f2888715da2b5c0e04aed808601040dc4ad78c5a07143588acf965260d4347492187860d5c040807f00fa020c7ca850f076a2bcc5a287f315660ab40218425159e28d41f58b491582278c4f288f1110e2b5cc5f887504be32a43a98b290c0260d431e868f30720fe449088cf038e054c56ec1591da92b5e5a287f30786109451a8b491582276c8ac842b010201fc03e8083076a21dcb7186510c922b4c4d08b1e95834294c2e98bf167d28d6550831d31910d5e2878af3168a1fcc7ca8ab302ea0d5c4398401104a21d45a48b3f0e9661744f189db133a26948658a35084a10a456083b1159f0c54c954ac18082011412d872704be46345358b37054a5b0c39991ec946b20941ac988315424ad453543578a1e2d14579983500fe020c3008b291f2a2acc0218047104a2b3c212842903463b4c560835714692b3e0218041008a0d647c88e511dba620c5508a6b067a0a047f6842f1f9d2b060218041008a3b3c7748ec51c660a0431e8a6b07d22d2251acaa1008a0cf41f58f9d0c7a2d22412c3c306b2620c55083c514d5143e2878f95003a006cb8c818e8a1f435c521886d15ae01fc03e8041008e020404188252d020ed4437989b2f522cec5608ac7146a1d8484785050a1e13e2560d2bb0ce22c52412cad7104a21bc086482595ae01fc03e8041008e0204041882512e62784c038ac10e2e5ea4b4083b5211e5c642828b1b0abe2684317860d159e12bcb724ac195ae20944f09807008a011c9f18ac10e921b72560c86b0102020c599880728a228d42948ace904b2b5c4c488251573201c37f91ba904b177c3f98ab9104a1bf49f197a9166520962059681231620941bf8ac110d62cca560d08f04560dccbd485bf16112ae6040807f00fa020c1da840b2d02177c3f9874b0c7a309c4f288870d1a14a4560918b104a0dfc56e908f0456600c1b9966b0b7e1d8455c4add8ce62bea560c08101061bf49f18a3515812b5e573886f10d621b456e8aed15ca1fc49d889e113125a0456b86fd0dfe4f8c5704ad7a31619cc56b53b18e96010c020883d2dba0f0c31681c086af0c741ab53a98fe251d2982c09501ba63bc9d8523b8ca621cc91d4a35808a011c3b084818e2e1b721dad92301221964b40944f14a2130450b83b5143a197c51693a91422) (ReplayFast.packedGroup 6 0x1214c8f51eb9caa0a047c951d9b05261728c9c01b094e464a8e8c14f027546fe274820b2a3946de33b947a96570144595518390564a428b1c0e53159010618b8040a2bb0394a26511b80a257e2849c76f2f99404e32e92769cbf1d0c72f450f80a2143a432c63110c9404641a9182a01f012cc8d4fcf8ea663d27d9c7f325e13e763f8946c9ab31fdc6ac407d829601f27c8c10b29b93dce24295728167130c0594f4d859a5d524f5c40713d5185611895908acf159c30a4f43902a614a79ec56d2d153ba63389864824b0ca4092439190020e42770c80125893b7e400945c9dab2004a174ed3900251021a9c80106a53b3e3ed87dd0fb20d2a762c80728a13a4e3b0915c9d0f1fdc9c94e8190564be273cc80b26f9397e39c92669c6720acb3a495b8ff2256a6a5c7372999344e3ab961884130fb41044b49900a4e625a2c44727a92cfe00d84ab04aa46da59dd62d0d065afa03ec1090259001e26795f1113602e4003801100f92cde3698b338de2485a597d4f329452cae07699089647133c5004b1f829604242ce8a7329852c6e44290a7062e50b438f83aa94ab0df41ba811f2c9128c600d818b21260f02429c05300b2146452a88530cea28c4510805900a6130428d877d14821e0c51c97db13de262450c8ab91489214e52a805300b22c2428c8659215e2c7c5188a451452284c318807700f620145918a4d161a28643008853306a1fcc58d8e5f23c12c8e899918910ae28e43b588172d992c7e58f805900a612dc28d8783215e295428c865916452ca68c48a38964728c45148a391432157c40591892faa27bc526979914892c7e58f98a315bd2c7e8578afb00a6016458487fd25612c6e03a802307e2032a586c07700b2015403d87d90fba596a584c7330e6e146a582c5830212052ca094913878e244a57fc15b02b2208a57dca290c662932573c6851ee52b9629d923d0a324ffc6144ae1b00e44acbed4acf8efa572a563c835096e14f43ad877d290e11fc8b18a910a352ad61b387ec955f0acc11993f2955746fcc6e4aa9955260d45f485d117a52aa65df8bbb0bae2f12552c80129412a560b194f3279d2a4628a95c69517006caaa4a858b3a555a287c48b0a1d29fe01c95a494f70554c6c910a94e722a449c80cf002211aa538c443090a1172537c6d30fd929b6246803f01da05644454a6b82d65892534c16b2e3d29760b78ad294b703940768e5c94934c2433a4a4380a217842e89626947b0224043871683bb006c0ee91a2945b0dcc98c8376944b20144058d4a943b1fc43fb8d1293271fc43fc8992942f129cc724a11850a227a500c0e52abd27ee15b82b51f6527e67438e8105663a4a432c529246e196c8ac898b2f01163e3a7825d05da0a1a2c3c3f517e9143e01e935287bb60d4c5185d119950d660cb8195023663cca4980a924a242bc0c742a582a204f2059c27501ae02ca041c58f0f92161a040c27305c101fe00d805523a101f601f84cf091a49b200dd92f003501ce399873f0551010e73c82b51e8501063fc83c72ded00863a284f8803f1fe4b6e401b8042006c03e401d83463f9a00dc2a513f6020400d807f05d60bb41ee89f88037020403f82eb2f520a9400d807314fd006e3c380430082007400d881508065fecaae886510d2007c0c78425086206e2040c50f147901fe201955d14921e1c500807f01062054b438865003e109421785ff2d0628b45218a1d13f2175c1e58fce803f20548468659003a01fc0a38a01054a007c040837706e61f7c192822d14d60d64508942d13c2290c50e859f142d28465578aa91556167cc164a09902a10248ec450fae9a008403ec07f00fa02040418a5087a73f4472582851f150d66c4d8b2280e70bb45088a68808f0ce419d8ec6804300845244045862e1632010c2a513f601cc1ac850f00421dbc1e982ed141218b489c86fd008a011cb574a098e96010402384f72cba148c3cb89b3110a61741e1932e87a70d6403983d313f101ce1ac850f00421d2c5048a25325e29740398a5a94bb00841ac850f0ede0f9c3b4874b0082011402382a12d0a0bac27e84f90c5a148cae296dc94af0f1c52f4a25854a2894c978a6c944b0a940108a6f2b66278c4d283591412295c3b4874b0ede0104022804714220bac3cb852309f20f9cb424a1187ce5a0a504c2a513f60d6428780210e961dbc022804705da64bc54289e3134a1d84b2286dc8a1f1fbc28743d38082011413683d3292d0d665088359144a285a1acc2a506b229c45398b0500420a94539974b13b6425c8ba8a7a86b30d64010874b0086010452e992f14120fd452f963307862a2c54a81db159e06e4c048a9094bf0fd45864a5d80421d2c52f435980421d2c1528a5d06b229c452fcaa507ea2c34b1983c315f50d6615289fb325e00843a5876f0a5229741ac974b13c626943cb82ed0fee0bac020804514be296c1f382a094bf00843a58041008a0fd4586807307860a821acc0210e960a945398aa907ea2c34b1983c306b22a2a52eca1714222896ba589db22b2289252cc5050de51b6e4068afe80432b9455a875114ba0a9402280471636008458487570dba2b1c5458ae714e6297c37086fd15c20f2c85288050eee60fc93f407394b247ea010cab5099201cc00e801b00421b6a58dc041008a0f9c4de4b15901a197ca3e4ab594ba))))) (q (q (q (ReplayFast.packedGroup 6 0x50160ad9404ac671234b598530914324fc450562d81da13448ae88cf11a222ec8dc93bf2969589e08494b4ac330474a3b4d55904e355217fc7f305fd57e6045969aabb300c4015827aab971744bed865f218956fe79886831e3556963458f30ab2303d40484c35a76630d45f6558d81e603d421e5573896e1e0c28d555587ea2db2a8ec05500ae0dcaa69c98b0d1d533602b824b0121530e86298129943151c2a0809099331cdc399805300b2148264bcc990cba197c64b4c999942198464c4cad995a329c32d8c9e986b30d45ec53fda7fa41daa31c089011e0c4aa15c5970bdd3cee7908f310f223cea9d9d3b317c6196c5eb53b38cbe19745e553518d061a048384e43807e00f401c8e42a4770b6c28187469dc312c431886109a370fcc21d48398e3a1f2441c860c93a31df42e0499b900248ea374c3f512b5131e11f9464875f09841fa83ae898b131426345939012266c4c4931d0dd2164c40f45858b0a0f6e1eb83fb26a20e3c77083da8b0b346c97789d1194e518cae0873904ee32543fe964d08a632d49bd85849dc3067477050bf8fe6625a68dc3fb285525be4b7922684db09b485f4585a6a205d41eb93b313a2346ca55862d0ffa46042af98350b0a253c4ab915913aa4c1c9ea8ab917f550ae1eb832b07ae52ac32a93b313a21ff48c0875f065e4bbca3195c122421d14b2696552ace4a6c9b486752856569aa54c771134d528e31d97e48faf1fec18b87d6a4fb199c93e549787ce06e200bc01704354b1e04692c6a90f1d34294979e94cf299cbed547bad9a2cc2a3ac70d066551b613595bea86718a408c8136a7f70394a5b53f3821662da557caaf2a3d4d5e01c80e722f1473e0a884890b3663722f7c1510bde473c152534181d2557a99cc8050cba215a58dc3c716354ace32792b2a65715ac33692f0a54f03b4411881f15fe4a9a991c7250e4250ca940d55d028d43b6ab184cf27f536c6087817c8783062c1e04d1d80ae079c9334d0787be19749404c6987be1974b9a485d8cba0f7c42d885d12ee4ce262ec31d06a523a601d815301d6220a17cc24105f1003e11993f3114e0344006800f11d1315e0b59564989f043c2cb813c98770374b5f94ce958f0fd49ab4919849a0d4a42fc27307fa0b92422c27525610f7e32e89f330260f7c9a38bf687bf0f7c32e89f3268e211442f8d5d187651d442e48458cba27cc9a389e50c66313a1efc8710eb2211432e89f310be246442883c3271e62bc32e89f312324d1c422885d10b620343ac885107864e3c1ef8ac6908b30ec422865d13e64d1c42f8d071a3a21743bb915718ad313e42d880d10be216c42e87c50e321ddc41d8c5c987719744f99340908b19744f9885d0eee216c4068c4f13ca30ec422934710be317443890d498bb51b46ae4c4f93e619749a3981317ed30eebe88719184d21164f283c3274221140ba865d13e64d1c42f8919271e216c42e880d18762b1c5cf4c3b8cba4d1c8b28c4f07ae31a2422c65d265621141ea8c3a989f0f7ca3a4c3b93e64d1c42f8b9f10b621744068ac7958e1ddc6274845a65619744f99347264619749a3981310b62174401880d0e321ddc61d8845189e2b1e8ab8cca908b1dac3bb947524a220d4b668db10eca43b45fb853d18ba0c9490a8ac7108a1efa6d8cdb117ed51d63bb946d9a7a455c6355323a6564c8a61dc65d18754c8e32e89f326461974a36885f8ee6217aa36cb9f24a2319a995c65d13e62464995865d13e62172a2ec8152ff5514640a865908064b22a26c15d29fd47fe8ff94d12e214f5632c944d27a9513e093837f21f5513620193cea7ab19749ea8bf4a8931df43ac88710f710bfe2ef82fea883081c8a5542f848a5b129ead3d5055a197432d86770cb21e745eb50b9a1725532a16c0a501954fe625485588f3b20643c196cd229a11fc996822925e21f9c90984c3253e148407b80ab21221d843ce52f1a65a4534125822908fe20643c196cd25e2170cbbc814502ca454c00d8520a7ab197432d8bf516fa455c5eb53cf8f0e42329d9c3d710e643529d8c2ed2cdd44b6415912ca6cb0324b4292969f471d2c9b297da9f333e8c7cc86e71f094c663fb8637263249ecb6e53a39c6e39842cd8e5a865b0cb48a9539981f60c4a9c9d77f2bf933f62ae8cfca6fb1fdcc9953798ca21b029a9c7f915e507763ab86690a8a47748f9871303ba51248d153258ffa48ea041c03f007660d404153198abe5ad226cc7f70c6e157cb5a8955128600e401f875109b14c26087817aa607534c1a088df116a01f289ec33b282d006e00d913c898f006c26352f98036563285bc01b216d0f0600d83c0a5e7006cb8d52f18036608a3e1c01b0f854b1600d9302a577006cb3052b580365cc2958c01b2765355e00d8d56a42b006c90a51c580364712948c01b2d4d49f600d9642a4ef006cb36454b8036152a933c01b2c81425600d90948aaf006c2ab51b3803646ca861c01b218526b600d89aca49f006caec51a580364692923c01b27f1465600d9194a483006c93e523d803652a2869c01b21a548e600d93a2a42f006c9bc52138036484a907c01b247147ee00d920ea3f3006c8fc49b9803626e2851c01b2145468e00d91a2a2a7006c8a95141803645024ecc01b13b143a600d90e8a1df006c87750df8036437a01bc01b006d024600d8090a3db) (q (ReplayFast.packedGroup 6 0x15623a0c155282a04c239dc75b2f7d17fe0a99527320a22d4005892f08b10cfe419882f0cee3eb42ff833f0e761a043418d951c0635f40d9819d093a05ac32b85f91ad2364c26485910b7228046c4889b021e22fca5a473b867e17fc7d686771c1235fc3458e13093a531a19fc5ff1f5a19dc19f873b1c121a2ca628e128e7719dc3408683298a380a19fc5ff067e375c3418dd0867f17fc33b833f0e761a0c6ca8743036e068c3a04743824e20cc41887e91bc643ec19d87428e831a0c6b480e5106619dc6ca882f1b261d04c2c955e8e83054c886473b867e17fc33b8e090d16172c709433f8bfe054c7d685910e763824076868b0d12384c70c85b91b16042419f8def067655aa19fc10902a606dc0d18d6b1b32025c09e88cb26b622f419f91b911622c8c9a091e1025d1cee2c88833105e19dc34086831b2a380c2dc8d892c4e4d6c45e833b2372378c0db81a31ad2364c32b80e52b1517fe7d687412caa20cc41887e90cee36bc6db8db30cf636d439d85ff01d203bc6b28da3034206cc0db842f1b1e35dc6d490fb1b4a3e4419d88af11761d0c2c885b9138a360a3a1cc9719591cee24e81490e7629946c1473b8296531c6bb45ff893a1cec2ff8d828e771d0c24e8daf0e76367c24a96131b71367e0268d9f1aee06cc0ce85f91aca363c2c8940b021e644a6cfc04d0076220c45d98d10bf11cee3a1817102d636946bb804d1b5e20c439d8735105e21dc6fd87bd26ba00ec19e833b1b3e36a40db81a31aca363c36a91c71b5537ee2148d351b511d0e24e8831105e18040b88da5047e090c6d187431b7137de24e85ff8b7205942ff4d958d0619f47034d7b80a245ea3a1c7b310ed1d063a18833106219dc61a8d950e8637dc33b87411bce35ec70984c90d0a38640cb81a9035a06bc6cc8d7f1ad64e3408580e9012e02e444d88b329ba10c46eb47419bf620cc3a08735105e55d470c4dfb90661d0439a882f0cae06b427c4d958e86365470f4de782de55926cac8330cee5bda6bdc833105e19dc67886571af5361e0eb80909af7386433f8e0e9a6b0cec1eb47439a6a0fcc3a0873b0a2e119c94f8df70e6a105c20f841108361efc6bd87431066387c6e6865d17b62f743c893769af719ec70f474390621fa43a18735106a20bc70e8df5035206b487d8dfa9a6b1d0439d851d01e6145c23a87e70fc260846fb87e91af6361c33d867f1bce36542e3816f1a6a02426fdc2a7182d379e4188835174d361e3a0873b0a3a03cc28b847510621fa43f08735105e19dc70f8431086621dc3de837706ea0584a664d7b8e821cec28e851708ce11d494f87e70fc260846fb8d7b1bfe361c1fa80f30fd21f8470f84311bce084c61f8b7506ee088c0b080909bcf1fa43f083749b0f1fa43f08835173e387c61f84312c4535ee07987e70fc260842c88833106a20bc33b867b0cfe19749048bdb173636542e3816f25f2379c6c3914f1bfa27b40d48b1b26b635ea6f3c833106a2e6c3a1873b07ea2dc411192f29b2b16e46fd8e0f06b206bc6ca839d1bcd37de41987410e7620d433b8e092d8a1974b8c96e51736145c28e8e0b0b72380c33c841f1c0e5afc6fb57199c1220ccb7bc83118695b963f387e10e821cec2e685c70a3a05bc3f487e101e64be41c98e0b2db7107c1bb56c5906220d45d396c52db637dab71c09902f95b6e20f8e0aad8b38243a0873b0a3a03cc28b83f3106620c43f487e1105e4ecc23a8c0117c618cc70396bf06ee0df40b690e8ad7f38244198831276616e47018359035e364c1ce938cacb31d0439d851cacab382c6de86831c3d5936266950aa38f12348e350ed891a110c8764db39b6e19fc6d953efac5e22b47b94fc991064704aa64fad8e761d0428b4ab5a942200455a4fa9852a59da7d2cfa91f4a09041198fac9f4b3ea47d282371f913ea611a8243047e3ea299acfaf04663f2a90ac37b019546de9f78a70a297059497c4d0784865b6a5b9c59b27ba147c23843d7829653f4a6d426d87ae52ac32a826c8ddf0c9490a44f38abe46da136d5c107f609b226fc55f1a0d09b63af87fd07ae0cacb3480332c9a595494d826c8893205c2e4426d87ae0cac13687fd23021d7c99a9369103259648a5808b07262dca136c26d07ae0ff4195827329561ff48c0875f106a1124b26965509be1bba224c83527e109b61eb83fd065613cc13994ab0ffa460441a81a108920bf413644498ffa1d7cb2696552cd21124377c7470f0a1bbcb2c8301283d0cb61fe929920220cac196400f856a003a55ac5af156956feadf8f38a0b3055444850518352069c4274e59a0a2416473284cd1cb1416626784d120b141468288e5d09a641d28f5ce61099e415a1e9c23b047e3e2a003c48d000d0a0e1e9828323d552a613094a8ad6b4c8c97f56b389421562b57caff22f55a9e07d9868ad371bfca3844d58e9a26944a184d52f2e1e4aa1fc801103250fab45c7f923355a1e35f86bb2d0705b40808a8aaceb09a43b1874693d3097c4f4566f8c625662b36c75330d9539e1f6909b1856492ca7384a5073247e291ac82b0a5212c43cb89b3228e48d44d4401b80a6006ab35c4a127ed54fe243953eacc307a4108565d821e124cc7e965bb06a17ba9f2c243007605549f2564982ae056c0ae8ebaac8b1cec3a0851aac8700ac06c5641809a0b9c06780011105) (ReplayFast.packedGroup 6 0x43a4a0f4d65a82606aca0997412fe6503c86e819f03620fac778803b02a63592a09c3eb2fe65d0485794130ec24f6abf9c4a72e7318040b7974102ca05ac857859107d65ce2bf2c56b21695ce6bcf8f7f1dda3f9cbf280eb2e713596bcf856b0c4a42d42d8958b1b4a3592bf2ceed138a3c52becc02b2cc55f369588376ae831e34ba0560181be0722003c0e9000d2cee0768b3aa3b31dbc8ec4a558fd62952451c15311452b760a98adc89bf18bc26f4c4f82b6313a9d8c74f2761567e1c99918a77308c49dc429d902a0a726bbc0eb1aed3cf6250959e98cb08c4b0044b98972319250bc6b3142d12fe25f8f3ca41715f490556d38fe65b4a151c77f054546563b1919494ff039453f57bf8fe65fca17cc0ef05f14c5e1f393169147039445157bd8eda6252948c83325214aee40b92baa1871d1486157b99c720a0478e57a99452286451c880b25095e9e3f48376af3f4e345f58bd90c6e2efa9c6d38d177a18cc5e357978cfa55626b2d40f0d1235fc6b2905d01d609046bd4e9980a2012c74c4fdf81d603b47ef577f87c65282bbcc16b2e3e13da612c8410fee309256fcafb15be2c9c31b8b10aee34a6cab385ccab4f128cad3571d8fb25c72b8dceef2e36401abaace651dda3aa478a90b9138947c68f88518ae83104caae83eb10ed5ce645d88cf234d36c6a1281ed2b3930a604c8db0888f4f6c6148735088d3e1eaa88eac93f727ec7c381c6ae6b39ecaa88e40ae631a24c674fdb9fb6235ab8dc33d1f414d260749348a11741dc8458fe8aa673aacaa88e6689c354cc75442e58f160b9216ec2dd05b61382893d131224e0ed2399c7330e720b820f5d49f03d60dd2b7ad2b12de9389606f80e51c495c660a68e84920700ec48156f797262d3c5c88b7f2cda2d9ab72c0f724b93ae61e58eb8adbf042c77956c581c603bc74456c1ac465192b5fc48b26ad48ee91d9090a02b039c0748fe09ca740542678e529f0b405c2678e54995b08ec11a8f8483b332b40ec56b78922122c825567982a6056476c5655894e13dab28c31308753b0e1428e409d7b3b0c75e562381be039471455f19e02536476855918c3e5942ac7c3e72bf1562e5df8beb0c822ebaabac3e70385112e22585749f0f233c46891c123724e1c5008e289133071c44c8a009d972e445a783c916fd38ee71d8fea9d873e1c76583391d8532b60758cacaad705340ac8f02aacb3c6478087911e1938ee7d586e71fb9360e6c18e3aaa870a54b6054138cae504aa99d5511cc954c6a608ad10c622c72a60cabf164e18e458854af9c9639a43c88e5c9de33bc4768546b8a2261fa778cef10f223b9aa0ac23f22f5504e678940fa0ea3f9c3c89088a8173f9c76885831fb149b6c7590749fa755447444fa7a4da4c3270fc4a70ab127ee7398e1f1c7127e64fd89f91f4e3f4a86ed0dd1e954ff63a28516a71b18f43178be0a713277c4c650eb898212dc32b444789ee501c25b84a321d6111c28b400f829e003a065c0a30195008639c8020a70b186c32b5163a2c6550a9aac36905d13e9e15d8fa6a6a309ac4ec52cfa49e43ea936c86f0b953e1e75e834106763e1a8f0c08f23c1486604480850bf9478604585fc9fb7121c24a8fdaa3ab58f47a351c784aa36ba4fdc9fb13f1470e14682990e8d005600a84d328253f1e39b92ce998f1ccc6634db98fea26fcc6d4d8f9b1e36e27c4d5332a62063a766d1530a353af67c48fc7067a3b3214ec40926a90a3e14e828e85cb0b943a2851a9d772d441e38b629d7331141e38c14904b209475c8ebb06723af2887d1a7221e549a60fc74b0e9e307a89bc74b28d63bd2886c15332093bd63fc985c9cff0144027804b1cfd3abe0168ef49c7f0f9c21a4e31807600fc01c8e309b3f367c71f4db99b723abc0a78eba9f5b454c28b4e0b89a6382a6cfc0eb1b3d38fe6cf80ef01ce38fa716c03b007a00e47164f47805e59e279fc4b70a353bd6018818e9d6318c431f8be09d0b026464b4e778a5a149c5d74e7581da01340a6958f23a9392607696de9b0703ac6c14e3b9aee360a713d8e72969363e0a98d8e9bf305346fc81c69c47104caae4d7781de35da705d5f11c16384a710d10b2386553270fc0952216631446882ed295d384e01f888f1136134ca96801124d9382e44d940e9c13578401b440b88160dca701c8dd03f937fe02b824701212096412833b067a3cfa6fec5131fb937ee99d8f209bc74d449fe438d84860e3256ed64915b9375e07480ed1c813746c9295fc9b1303b46c44db982aa054c0a58ef49b6f123422e4db3873a3f526d7c0532b2136aea9880ca9b53090c5364da59b4a41e4245905c9b4b125424390689b473a24aa88e4a9b3f367c07280ed1c91367e71d80e91e8d36668a990cc83b3076473a80dd1c7536566ca8d9901d2038c7104d999c7e037473b4d9581ca03b406f8e269b2718143214d8f82b205347584d8b80a603c40484d8981be3a7a6c1d389270a3a12591c1532f7a071a3cdc4a11645076607280df1c4507560ea81d901211e663cd87190f3135fe3448fe09afb1d2c3f89136964703f459142e384ea48641714d7781c239da6b5c7170f02024224cc059093202426b4c10f2981359683c868921112abe0a68aae995b03840738e20992f630c0674b23aa62568a532c051320d24be0a996b6871b125c1c6474381fa))) (q (ReplayFast.packedGroup 6 0x3dc2573cf3315cd154e2a9854d012143763d090dca11707a412692faa0f341e434386892035421e1358036a0e741cc345907aa0ef3dfc83f8681210d3cbec4c8f7b0d0a3dd2573cf2f15ce3de27efcbb70c762f1a7b7c83322853cde83b908a9e6719e433e867b1edd3cbe343868920d93a769ce8e9d20fe3cdc754815b1d0b037c7424e9da73a437474e80db1fbe3c3e3d6942c9d3b3a747998ea12e323c3a74ec15b0d163cbc7428e9ca1bb1eac85ec0fd2859422e7c08687210541e67ac86851ead41de33c867d1ef53cb681486871ebd33865d28c01217a2dea636c7a11e59256e6708cb51ac2256c636505b8eba45527edcbb50c762f127e1c7370e7a1efa7cdd7c323e13cee32e862f1e753e1ea1d90a9268d3cee2af96b49e5b1eac3a34f199e163c643738efe9c133abc7a3811b1c113bc63a9825f11113b9e73882b51dfd3ad63be85209d4f12ac25387c09cff128cb2a49f58fea1fcc649491b923627d273cc05300b21462114c229006d39de2af91d29cd3419c9758fc29cc75e541d5825f16990486258812086470c84191827b258939765d083f516ed396e8238f690d0640f241cc841107220fa71ac8291016497c8c44e31a2664622716c75b2e5d38ae943898a80831d440204d4fa1522b1a65cccb918e65a2c5cf4d118cba2f725f6c25f1cf129ee1fa80408dd718bc6a7466f8c663442223ce5d1eea3b9c7ff8a7b1f35002e1f5800a83b356649db94ce8017002c33783e70f1a07647a684290842103c2138447273a1bac8578cf11efe40147e18e6514b60564027823500722fb483a8f7f0dc239dca32444787ce1e340ec8f4d081e10842238bed8b6a0dca223c1d9084210a420783e70f1a3d34ac6805317da111ca8794d127fe127416592f297db1e340ec8f4d036e0dcc25b81650b72145cb8f84fe8cdf19bc00581d9084e10a42c886eb215e33c45f685b524da3dfc78a80ed1bf12fb637590af19e214642dc86e124da504c5f58bbf17b214ac7bf8f1529ee6012337c3e703b21e3400584b70cde57e4a318600946b15acba3484981be52da370d89f0dc23dd433e90768dc319ec3448f8085a71d2c8b642c985920b4c3a343e99d4e554473142d58e96571451a400b8f1a076425393f708525ed416a800b29ae068c0ec8429081e067c0b5842107ce1e34857859107d23d341b943e9af3e5d5216ac00b05aa1e340ec84a727ee16d4a42816500aa464c126822f020637fc86985b9033e109c214842109920f540cd97e11c5a39fc27095331e5a5cd433e96791cb6122cb6042d58346002e3c681d9094e10a49fb97b507d2002c0ec840f084e10a421083e7094e040c16a816b0dc10b563c684a721564fdc25b8591037613bc42495f92f3e3cdc78a8e1d1efe4e7c16a8ea89093129c08186e19bfe0dca1f4c3e303b2002c21394a102ca01548c9824d21a6129c3c693f7037613bc9fa86dc80171e340ec84a727ee12dc27584e5001620bc42483e907ca180404595f90f161d1cb3086e080171e340ec84a727ee139425f92550c5a10a488c840f08420bac1e183e307ce0f540058e2b2156148c2e786590b662fb45f58a4d06ee507c05992b097db1d2c42089e313ca269444387970d1a1dbc5f64e2b8f1a129c9fb84e509d6040c1b98f4d1bfe527c12395f928aa12026b2c76f0eda2fd2005c1d9036a10a4213842100aa05948c9822f049a002c78d8ec11ea64fcc7a0400b8f1a076425393f709921084214925509ca06d42dc816500aa434c8c9822f049a38c46b2967900165adc028917b01ca38e471a8e4d27e639126b2c5b902ca129c92a84e51c6259e4734906920b603947c341d99aca06bc0ec4e23a4060acc15b8e8299cf121cabd41d99aca068c71181d8821b2fa40868ce683b335940db8d6503b242ac423c3eb0cad07660ec961302e212ac71594c7108d38aea5381d89677026459d4da5888612142374da3a37a589a6bdc6830391211e2648d8f0b2235ec7a58e4101ce211a6bdcd7b1e02392c79080e51c4d35ee0758da31af6071a6d1c0eb1d663bcc71b8da52abd367e4e2813d021e3ad26bdc8cf1176271409e93bf021e38aa4fdd0ab0cad211e7608e411e365d0477d466fabfa16c4b6c41d98cde388c6b2878d094e4af42ac84e5099218040b281492b0249540d1884703b2368c4fd9734908f142c283971d2d7519be6b281af036e1e346b28fdb0cde3cec0da8ef1007616d48458df721ba367c0a990dd31fe1a0c7f08d7b20f119be42388770cae104c0d1866e9fb735940db8f3b1bee359471185b5036a422c2648d65035e16447ed90dc9e7735940db8e231e7552beaa68e889e7735940d181af1b3e3cea8f6d76517f9388e3c68d65108e388c43b504b938a29cc4604f8780a247b2375c6eb0cad22b645680ce9e5b3e1c7344e5b9cb6554474d4da5a37229fe46898a480175adc7968e5b2096280453f889b001624b4bdd4d7b9b4a35ea7edcda51de2054c01d94af1b3e54d46bd8fe10d063f6aa9ad07920d21a0ca9a4d7b84821e446bd905caff713c4ab35565838e4efe46788d1117646e49df813c9e7743742c88f3b2aca389e0a6810f1c4d5fce8dc8a00ae8327148d7955ea987043ca5a4d57a402355aa0fcb7b18022e94a0f83f529855ce652997ff146d507e9048c009acb35942559738a82733c4c4f8baea81f) (q (ReplayFast.packedGroup 6 0x2960c484c11066187c28480a5051e48f4958826b03e21d1c1af87670532616a1e6d46327ed0ece7528e61275e415a041d24101050c8ec23827b03de0d4a16dcaa920f5092640285df25190296250849b08a1020e1248ae701061d6cb7d80c7186212f416d91c50eb65bec25d883301490b6e041824918621d6cb7d80c715ce12f425d84f51066029418290731c5a48f4252901d05ee10d2052d5d30efa1d6c27a94d1014a09ec72f987b139e43cc3868db10fb2565a124c53d0107020c0df81bd05b60922052c747014a611a124cf2f098218a4b1487e3049205a420c95b728650b967b290370d123d8a124c8331e5e1df412483b309824e7428d95670c5215cc3f5962915ce19647b8936d086a0c8c1f98353026e305c172808520f23ae4a1643b386223c3a191c6290fc61fac3ee88330666127c59b837885cb58a47978f7126da04dc60b8085285a1eb421a83f31fbe3a745e392af17a90b6e04181bf01fa20cc260877d0c5215cc124942d21ba1ebc1ee843e84931df4260875d2145080631e863f1751020e041820104920e3c3be8ae70c423cbc0c4883305b60c143d687470646611c1a942db8efa2b9c3108189106610d42008c5d308e1d5c3a3424984022b9c32c8f2f1ee2020c0c2936d2286305c16d842f0832092481c8b7f07963aea124c77d02ea0ecc12491850f7a09c412b923d079a0b9416f846708f6084c61f8bf2879b4e7406a976a84932ba4399939d01aa0924bb543b3a3a60eca16dc08304023dc49b68c1715ce1df43108659031220cc3d08c0913262364182843507e63ae41e791850f7a0b6c13886fd0a3648f423d83cc91b33dc49b68ae70cb23cbc46c89931812305c21a83f31d721ef437e83cf2e2a0f321e7cc09233645441e7875318211e86041820115ce18840c488330f420c1420084348f433dc49b68c1715ce1964797817526da0ecc3be87a111b349dc3d6841d2c521d1c87b83728f431bf43be8f328403020c0c2820107bb150c2a491fb04b305a487f8397026d080604182010a9247ec2a184c10f5620cc09a91a3012210fc636820d04b1080610084c10f5652541f98523010605d49b688330f422364182843f18da0b5c13892670cb21414b0883dc91b315242a184c107e605d4419925d11b2148c32c85051a6e0f723d0cd3f3172305c8124201a92a1004041854923f6150c26087ab03120614419925d04021e8446cd63d1e6e499c75a862318da07b43f1959c8f571ec43da843e8f43152428286590196150c69b87a084030e4462e91a3012210fc100827b18d91e869b6813701161eac60b87a08f5752540ba936d17e60ecc3d5843f1e5a524416b96611f8239a47cc8c230d0e3b0a3d5c7ab18da09ecb30803508ca1b72041c18510661d74185808311f62b9cac8862120b658dc3be826b0f7a48f446c8513093e0bdc062810491f7020c2a1854905ef0e541c9809081070c2c3ae827d030a4db43c68833086a0fcc0418ae71ee21964ac8862120b658dc3be826b0f7a48f437e971528be62f446c84672ace144c6c188fb079a43d469f98b920d640047f18f771d423ef4829823f02b2012c15a803f091a0bda47dc8fb1a5634fc6af8c6f1a821dd467e48fb9a7a4ddc4f78d1f1aba5c5c69c48d986161d743be87bd0a361144a6886d513790f365cf83c7191e321c657925b1935020e185843f086a4db43d883cd1856148c1f9827d02ea1e3441984c11ede152446c963704d64974ab392671a6e19641ee8d3f3172256c3468e9920023f8c7bb905f20fa263c11f80eb02b2122c4a9919d01062bc21eec8fb1226264c65c8b9f0c7a0f74405928c91f7264c47d9347231232ba47dc9ed13e622144439231190242ec63f48d9830a13047b7826b24ce48f4ac8984e879b0c2c21f87b1030a05d49b6883309823dbcb1b826b24ce48f432c95910a0a114469b83cd19c11e866958d3f22da340a1e6c30b087e1ec461584530cb210d4b1b826b04b61e8429183f30eba09f40ba936d0f1a23644de81c304161b5c093813721f205247d283cd1a5634fc6818d5f1ac2350431d880f17ca510a1e6cd3d240a27bc4f68989214e0f3448e8909196648cc6618ccd06aa337a46ccc2b04fa05d41478199276a1f643ef87ef11f634ac69f8d031abe35046718cb722066074363880f0aba20b446c48fb8cb20fcc69e920513de27b44c490a7079a247448f890911f6363c83b836b02923e9475e4d8f86f2363c116822f1d7b32cc75e98bb104932ce6498cb3070a42fa83ccc0920f10ecec2083b31a7940fec20903916fe0f2c5a85039878e0f245a74f65a07e40e43458f649d731d248f88eb9171d47c63f89332a3a71bf4799c7570f7934f642d9347101a34f21d9c9ef13da262485383b2981318fc1e78c71079630421e7c3c7079230221d9c3cf0f960ecc63d87f519bd0f3e1e78f33199a462c66f4f33862e0eca1e7cc9d231632ca1d9d16b2f060eca12cc43505ae09621e6c3cd24660f3a573cae71e6546f618b88051e7545b631d90249ee341e47b85155b03e1a328a1c089011a438609b91fa9a7f34fc68585d70ba234a2796cf2d205941deb1496c89e5f3cbcc4e4f379e6e41da839c27121c140763be84c1106614f43ad84f52df60b74c3d4f7d875227027b8d0251eb61a2c80e4f339e6641cc340868320d53cce7bb8f7d0cfe) (ReplayFast.packedGroup 6 0x8f47c64ec38de262f275ec8bf05493a763f585c8945b206c5164e6982ba055476e429fa04e3a74734429185220a7c3a34ebb8b8a016490b4e6d9d7639b4837849120992b5e0848ad69d77124c75d4add95ba592475e4ebf894e560275ecf4f02aa056475f4ebb891a125482a4e6d891e125c827404b809a012c7364eb984d6484a750c49322253a76340867f1ead3a6694394d29cd3407c3458f5c9ca7462c9d489cd0e3a5eb248dc3f512365e5271ac2ed05a938be2eb98909c1f20143f88a969c0f14f49084de3890e46a26dcd2a913dd36c637e82289b1f32847d64229903234dca94847b045135863f896dc996b1fc465a87f91ac1360e3a782ed04ba0a226aec6c71c69355640686612491353e43a8a2e9a831fc440f4ccb900a20346654cc18fee1fc46604d3da2564d3a69cc8052e51349693d8fb29a3f0c5c6dc4cfda4f63d524cac99513b90ebe1fa83ae99c7597c1be4ce1a0523c1c2cb902e99bf1bfc6be4cdb8e961fc43b7985d28fa278c4f0899d13121bfc4e18595103d33363fc8d54998721ac9984ac788f64ac24e3c3f51a9e271a3e1cac721520ba21d7d72921520eba007c0e1001d1cf63be8e790e6e621c3e147378e6e1cf43dc4cb99ca64082659d8892f250f5e12183d6995f5474be6491d9ef6247479a4cab80764b047c84c9b846a08fc7d54c97ac46037473d4c8f97c22e6c1e38b868dd708fc07090588cdf19bc31e86ea990f00ec01c8e2e98ff093c108466f8cde3492574cae918fd3206ad28f1a95d3378c5744c7f9bc63dea63bc7150e260242636c4a1253530fe2509666987b025c04c8e288f4b140c3d787a52b9130c6874959c985723647654c29814253441128036858f0b1c57782c70c762b42611c75910a1304e28b96070a31304625294cc858f18f431f8ab683db07b4163827a840308047ef42f5856608cc17a4c0d892212148314c09860a57ba5adc1030f6a4fe2578c7390e7e1ef2574cf810cfe3dd2546cfa9052a00b4b0743dd8f4a0f724adc0dd123f30a4a419386923b3c449fd8e60922720cc260935120b523ee07d91c32859236675d83c507962e9229bc93b0a6d22262be8bbe8f431e84c3a4203871e080c62e4813886a1eb421c47e190261f841e58c12902732ac63b83c918191f8661e83c519b51e86c28857b0afa3b6a36fc7f9062e2222041d8ff2956020a30fc33b164515c619d980c80070b9cb208883114e000c9c14001800245ea2a8c33b301d12066da84811c0d13be83f8f150b36419a273c0ed296d12063458e0e88a31f84bd343dd8f5e0c2c85e43cf8a86152487f43cd8b36412a1bdc2e72f650b6e0a681c6828f57ac987408385b6020c33a8146864321dc21d42db81060b6c33a8ae685b714f40418cf10cea4ecc16d42e987ea45aa172c7f704910b2625084fc81271e2cb3a408381263cbc04183ce83e30f245d3413584560dca063ce5d17f502961728f650d0a1a1c7b040938106024c05290b5037a06fc2b980c7026a05a409b83970a72024209ad0b50ae606fc0618571006e13bc06381bd09765bb441981f1087e10e416494632bf204d409b41f1a16621da052c093010620cc052810303e210bc1298f370a1214e487f81c327ea03241bd845104e25a9a0f8c0a5012607c40e1962905d23cdc592841d0fd656e2174c1f10386029408181850126020c284853905d204d425d88330ec246543a3813704e257e209ac321026a0d4c126809085d3024c282861f097248f216bc2e7119d09663ec95b483e30294049808310664fd422882e909de03249fa850906f609c40f495df0db90296049808305d2024c29f8539014a12ec041825909fa1d9443b81f084b31424049853f0a7202940e18e93030a12ec041883309ce1d1c16b8259087d0b5e0e1818504b210d416b81c32c5221dc5ad87d90fbe0de2052c09301060294174c64b028f21dc79b40a5812613bc04193f51d26062492088330a12141429c845106f609c4c2381ed03de029404598610901029606381f1030a051c05241f185ee10fa052c2f706f21f645ad88768127020c26080a5037a06fc31386292c524fd43a185090a161f742b984a903e20ba4b3b8093079e1b7ca018aa91ef63a94ab5835f81be325a174c299214507c631485730fba06f404183cf076610fa052c08309824b1c4198185014a07c479b843b0872142c28490d32cd61144174835f24ee20041d9d4030dbd0ba621d826b0e8e0a6455483b320fd07c60528083258e06140a384c103e2142c28680f724ce188c92e87eb0fc60ba4217837685d309c411282e083e3029404192c7030a051c0c483dd2cd610bc22881f106be0f34190878b04e20d4c0f382e883e300d4260883304d607c40f38c5d026e070c14c87470a12188c3f197cc83e309ac26088330aa204dc0e18295053207c43a387eb0a12188a1eec0a50106061421a83dd071e0d7a228c4c124ce48f430f984e87bb029421a8083030a13041ee93f50e8612a422886230fba2a32228c083030a029421a83dd27ea1304419861f0a121414228923d04d61d1c3b3887687bb070ca0182a0814b020c052840107b91886c5c97a31a550e360ae838c89eb03f406543dd830a0d7c1e6838f087e0f3ea55887686bf4b1c8a181370e86070a052d45f01064b1c0c2813703861d0c26080a51e6e188c43b87dd1025)))) (q (q (ReplayFast.packedGroup 6 0x292c5238bfd0e9a2bfc5ea93432b820fec26b8b7b2fda43e45f9846713290b4e1a481e50d5a1a5c32486510cee18b41ea87310fee5cac1698bb3176a2eac3a596dd13c627844ed89a51312425c8ba83f3065617dc5d8946707f24a7a169c3d505a51cc65d4862d0bb32f0c50a8bc5209e4e5cc1e907d09ae2f021a4c65318020d240f286ad0d2e192432992070ca219dc5e48bb90abe34a431684b10ea248bc26c980513c226245d38bfb14a62ffc0bb8179055e2fd426b8bff14a633f45eb90e520c6599440481cd0e0a3334a0b44d78f064a7ca33847f30c20fe62b79152855f48bc4f0898912a6278c4d289db0ea21bfc7ce9891263a5ac4bde95c313ba5b4c0f182350bc614ac15792568693194c600865117720f545e482d3b00a05d49a641e58c921944329862d05a607941a48bb7069219dc2588bc717f2292c5238ba50ede2ff49398bd50cd249bc29185d917220c5c1fc86fd265a47b21fcc7f3100a1d34258978f136a26cc4c49183128228ac410881f1b76135c1c085e331810d261a48bb30ede1d2c5d487f72e5620ec4f189a5175619a493785230a82151c3cb82f705d645ac4028bb48693481c3a883f90abe1fdc55686590cc249bc291834917422f44ba58bf713c217645c6831714ae4c745bb915717dd0d263fb875109621dbcc02974b13c627844a189a512024e943c98797012e1bf417582410e6231543f78a57062e0f1c47c96710502385490583488fdf2e3c5c297bd265a2e2a398cb992da25ef45d143f98ea22f0c3b7904f0cb249bc29185410a8e0bdc5e288050fe245ac91782eb2b8907963298c0105a619443168bb90cee2f243fb84d9174e2fec5ff922f155a60144f189db13ce19640bb817912862694865926f0a464e94ae897bd20da11542ec8b93078e07945b283e720523d7c2f294ba83cb0f1c18b8a5304be50ec3088b7d07f24f8c49186fd11ce21f43cc938103ea0792308c7711c6917661f197ef063a0e3c7e0976729ce100410695d685a720d43248653240e194431683d526862a1cae0932107f64d34890825b0e7209dc13c843b087205d40c195c7006e094c189810324de196439882d3260e25dc4f289f30bb218445fc90c11a0118463fb8c1d107517663168659260e25dc4f989e52e9634245fc42d38bb2184467682d319d118464db84b11a0a184437789770fde27944f9922f10ae201469347318cb218b49bd8bfb183e2484983897713ca1cc46818c8b25ce3082398c4b1155a31343988d5f08f63b32490cd2b19de325461683cb1241346e3b789e313b6269484b879722620bac68d4d09a1822ff2682d83d1a12413c6824c4d98de313460383cb15314656c748e4a8e631b1c3ba8730a2db5c9c4d8516b887e10f41e183f326c5424e5ef8bad2f7a2f6a836cbb917fe5ef45fa4f7984c248ca57fc7f3100a157c33085d321264a1c8368f790e0a1c0c4e580ed15fe51928a1c9890e961fdc3b689dd1f3a6244b5886ff0466013c2f191430f253aee0a28eba908b423c8c6964708fa21128a1c0ef289944ae96a8f9ca2072fdc9cb8bd09a531fc43fb8d28a1f30c941dc912127f91efe3be87390e8a1efa692cbb917fe2f245eb8d252e9543de5da8b8f17be4d4c5e95067a67a419a67eccfd1801252e4a595a88f7f1efc28d50f5a4ea5522879d81931ad43a65ff90e59792174c5eb50dd97aa19845f050d1860a62aa85ecbdb13d62dc282bcbb916d62e045ca8ba917560fd482b507d8fe25b744f0898913c626943a598911f3a5ef44ee96b1009e08cc295907c932b201c37f89953091176e3f896dd13c226244f189a50e96209c3b686ff31223e74bde89dd2d62164c2ed82352d2d42ce4039078958f4634847964704ea2b1a854cb7507ea2e7a851c225028a00da83ec15d1d4141ee5ef8e0f17c541e63b6939099fb2ee45ff8bd7179233f4ba54d1f8d8e1bfc68f5077a0c641cec538bfea0df264cb6e506bb26645d45f8479593c627844d289890f2a1dc45bc8b6d21fa2dba833d34f1769418e5ff8bb918022f5c92d8bc8a0bf20144068bd2a0b320144105057862e4342796d51d1e591b7e1e386dea0ab197c914491b8eee246a659ccb30a3130a60298c289a7f19dc69f50538bbe528a6abc7eb1aad325e05a8c96987f0374c784aaf81d62aba52ac7e314a9303635398de87c3123c606420387c2080a4fac7f113e9136e26d8c3ea09f18e489991690f8a12c43e7973b0c19290e2438a42a09b1d3491a4aab82b62aaa825d2ff0e471c8c9914b37893e2cda81cd51d2de940de100958a96e712245b949e98ea627a20eec87503b9409e11d93f2a04b040c25391a49a1b10c4b6d4abda98254c4686863f1579408625386a727ed407e3c59392a03b01ec03a8558a003172c0414fe3a20a31741b988192e493f7e1c7875710023174adb8373103251027e0c38f18b91efe288877d0a1657243df4fbda07a1a2c8214fb3861e154a7d6c14f02b23bea7d4d4ff02b205747bd4ef782b23bda7d2c83321c9326e64d93349f3303fc1894ef7829e057477b4ce399c60dda7c6c373293a08b2640cc811e693dde0168023005609bc9624f65a05a40a434290229ec32e541fa8b6a9ebb00d42324f57906613049ac4f4f900a51144114f33846e2992796c81b2f993c3eb118c971c813b7695e8ae89db71ce48f34ecb8486) (q (ReplayFast.packedGroup 6 0x197c50789b122d227bc4f989a72f3233da507c10d175656ec32998a30ba2197c327885510e2172c33a90829363174432f855d101a2fdc5648ac519ea1fcc4d38941250e275495397aa821b04345d589b119d619dc42a8ce90b9621c4b0f867520a926c667585d70cbe0fac406916913e64d2ca558ce50c5a2112086d3250219269e2e8862f108908a669b8059045126563f888052861258643a97749283157c490c65d1d3124068c48bee91f34dcc8dd48ab900e347a422c977110e2584a59868f0d1a139c8b948438cb615942fd85d10c5e4d742c447ef871e3f8a3dcc8ab299d1e563a9883c8e7b203448886610aca3212398c8192a511846b6280e929a2392a2fbc80719b5179613790868bc755149aa45db8a76559a2ecc62d2f3e42d481b452b82a204244e2857d2785149e345969089b317cc2fa91a287f3077402042d58fe251ca107d35d1ddd029e2558737310d0106020974d2fba1a4c0694041814e034c90c91e100820fecae083d526865942020c0a701a6083c8f086a70c92194441b86770c5a01040ba81a3034254647578f47291a0b5426c8c8f0a4e14ac1fc876f136e60145d54527977260145e444d9a0463e1482b42d5906e264c20084d925ea10ec295876f18560844175913905aa3d7c78390171f2608f473a4041814e034c10786a70d261924328862d0bb2149c90c8677106e47842f185db0a323464ab3816b072a45240dc843f07e60bac020874b20de1e5437e95428bc730ac18990231ebe3ca421d843f01da53dc1b08f068a4f20dc20092f51856149a2edd4d101b25f64a4b45d99326478490c85cf0c5a0f0c1f38c1d1086278c4f088f11312149c18990570bb2417c29590f70ede208c1bf916a8bb32df46928bfb16ca360c26786108a4f18b44c98c1d108627844c485cf106e136482f852b21ee624440f86fd27c62ec45e78af317b513665fd90632d9e41da107d1e124324afc62a83e30722100418996252135029e2a280a70d86512c10740ad87c64ca2053c6490d261a9c90c80a7034617642ed8f470bc61462053c6a70d261924328862d0a4e173c05685e509b206e41859677014e17da2f2c3c307c6419c4c989e11312179482f90f7103e1bf439b85f78efa14722f2c83720c6161e37e8cf8815b161c90c80d9005e02b4c1d85e3a8964cda2edc3fb150e448421c87392ae21ee2293c16b0a4d161e86883050b0d176692e8c0921a2161eab887c08a57440c5ee45278bfa12ac39e44d98f8255c421f44718cc22e12020cb8d16ee2e840208bb287f360f45d4904f17790ea63ef8374841f196406986490ca218b410783f90cb2194431683a9257e0fcc5d48bc90ea247c45e243a98ca25d844c986590cd20ea21fcca1d1a2e343c6728a250ee61d44949420f8cd2034c10783e307220b4a107c62d0ca6194406986950cb2083c3be964b07f20fec26c43f98a4e0fe2107c62d0ca2192406986950cb21df4b25820f0a560fec20084708a57194432486950efa592c10786590c5a136423885278eae28ba26cc835150e0f5439c87bf1db645248ee830f0622437a238c47117362f8c26c8b7088e311c466944d987ea47c2238cd51194629ec63043f998562a6482b43ed8eae31dc3dc43a997522eec5c18b55079648821d3d153306600da1cfc5450cd249ba169c8750eae33e438691f30e26491a157d6370a064682107c7530ea230620f2c3ed041d034e069886f10c6034e329864901a62f84069864917ba0b4c0f280d30e961dbc34b86490ca218b450e96dd13c627844ed89a51312425c5de8a27175a288c5ef880522ea0fcc1cf8b9b07ea2dc41d38bcb10360abc4228bda874f2dc45118a2724b6176c37e93e317b50e7e1f983d50bee2f6c54395c1269a42f413c8b59030636c49d843498dfe44ac3f5947085a7034c3248bdd03ca1d2c3b780d30c92194431682d3143a5b744f189db134a425c83d8bdf173619648ba86c307ea148c5b890932d9e1e4a169c1e50e96034c324862d07aa2874b6e907b17be196440286c30a46346a0f2c0d303c90abeba589e11312278c4ce87f70ea21b1c3b688070dfe3e74c4897bd2d6251c411a85e30bca14ac2ad8ccd29fd07963248be281a7192432992070ca218b40f286970d5a0d2416980d3176e2f1c2588bf90ede49cc5ea874d174a157c5fe84d723da2fcc15791752e7a5c8c4f683a9073e5a62157c74d0962157c15791592d52570a157c3f30fe620143a68a471496253c4d889cb2f1e0ed42fb96d3104214ac29383e719aa2d8c18b8bec81a70fe42af87f72e56034c5d98a0f172a2eac3a596dd13c6278426b89a517621b1c4058ccd22862ed2069c3f9240e034a0e6c4790b85034eba589e3300a1d443fb867701a62e8488184d717de1b1c3b99151074e44b2069d74b13b6425c4f0898913c626943a8972b0fee034c26b876f17a6417c5cc917507ea0fcc5638b6e81a71dbcba589db212e278c4ce980509b21d44258972b0fee157cb9c906b0bb20abc5cf90a917e205dc0bc83a70b0e269c36486cb039a21e443d85e30bca233c49b88a5117a23940e5847101a604fc10f8dad1ade36046d0847901ae428a157d74b13b61d443fb82af2b860e9c5d145d98fee2f4c1578bce87f319dc2ec8ba885a7194432982d3176e194c0f2834905a62f1c35686970ca619dc31683d517f2) (ReplayFast.packedGroup 6 0xcec4678fcb118e05ec1ce83611fa907de7258b5516b22d8c5a9939d2e962ab474489e3150a250c9d241f580223c040fa8ed118aa52820fac65104fa0d143d58677039e07d40fb434581ca037c725939d1d1107de085827d0392233c46381f71c9606dc9ce8fd11d120f1456241f78392233c463810b29c61fec0938175038a02d404b94b9037205ec3aa83c3062e097c143834511de0dfc8659447087907d6085803b0f5619440088f010cee07dc1a0833d03ea3f447e581b71c96039404b94b929c6115c02783631f55115e0e488d128ca21ec24184570882347e2328fd89677071421d4a8582a62cea008c1db00222a147f086a71fca1a547f485971e9619dc68f8d19833a06cc8ca8f20950b34640ed80110366392c68c81db1e9603b40a680110cee072446788d1117646e4693956301723f6426495671fba34a47f48a851a4934a60ed8011033a1a4c79096091fc9349e0ed8011012e34960ce8f209a33076c7a580ed029a19dcbe48ed09a2f06847904cf5a70e3a224a6cfe109263c840d28e4b202a025c268894c99d3064476845dba796566a008cfe71e96004468b869b0bb63f947ec86690a0a33a47ee8ed10b3614aa2edc0111e9605347f386770d363f942bd85db1d12037caa081c91da2234467a8e4b033253dc79045db8a1600467a5814d009a3f9c33b8fe90d7e1b040088d191d1203dc2ed8fd9007e346c768816b0332066c00d8e4b045e03948ae84d328ca2344248848523723fac7ee930f2a760a0a68dc14d321e28922edcd191d12346c33b85db1a3f072c6d18ed09a37167467245db9a323a240a68fe702d6066400d8e4b045e00e4072915d11aa176c7ee859d14ca4efc0438fea9a3305347f3808f119e470468c954d1c9534667f3814d011e233c45d80df03323b44b1889c528161674af18fdc9a2f3d2c0a68fe71fc21b04b9888cf11a222ec8dc8d171e423464744959b1c960664a6d8ed09a33334c0a68fe72e62235449d80ed0cee199c288853109921344725819929a24e74768931131da550268bcf4b1fc203b433b94f680233d2c7908fe70d363fa433b860500222a1448f8fdd1a1f141c7444011821e053406f8e890a0e3f742ce98f7002255e2684d015012e34162688d01a75a02e267ccfe70b223f942bd8fd919f23c043348fe90d7e1aec2e281912bc63c847258cfd8c0a025cc3e4cf99b9a044c0af94a1100245c418e95ae99ef076c7a54ce989423f9c3438ce91c9613a40cc8f210a0a3f74244859b31fa2eac32086352536599c314926b1a5d30867f3868719de3c04b14881b0b76308267ac48f0af654da677c15b1c9603940e488d312ce473c7ee88cf2382144ca574ced9fce3f9434381c51fd21afc6768f010b2e14ac768819b0332392c072915d1556233c4688497091e22ec8dc8feb1fb252d436a800d050602da676cfe71fca1a1c0e286bf1b9a046c6768ed1033258a40af8e4b103616440728aab09123f742de9313026d33b60e286bf1fce3f94675c687111133a60ad8fe70d0e03940e488cf2382142ca574ce58a0e3f7266fc1710d26584a669c4871bf90e36768803b1fca03940e8892f11a26364be288b11f165374004838d0daa3faa651c1a3087d321607680df1fc231362858e889843373498994a0983f0cec0d18fd09827122446dc5051fb91eae6e6815b02b205340a98fe51f963c0476881132c520d941ae8ecf0b5e1fb238ac1a11fcd09ce27484a12cce373407e84e9094209cc82d826b051e3e2c1488fd12c6e5c3413e92b90e2a62f47d58c6511b647043d591451b1601547448f0126063b440d281991e963c8450ec0df270d1eae6e680fd09d209cc0e98dcd051e3e2c1488fd12e1a09f450e8ed126063c040b187aa943b3734148970d02d21eaa139c757285907eea6885032c6e4e720f0c25721bd023e33e9600810f132412a82571f9609447c5824b1f56021c7ec84cd09a63f847258c2101162374c86408ba73a09f40f0808b284e3b42043c4c9010e07ea045d39d036209f47e8833926e1021e12a82571f9637341288f8b0116021c03c808f0c5a237c47088b50d9a31dc50e8c1f1da20cf4a84807d1e423c04b33956708ca02a4a9291d51826545413980d8983f095412b808b291a584c0199767026d287612a82571f9605641288f8b007a092c7d5804f045e021c0e28fe5143a4fe47f0849301da22320fdc25504ae3f2c1288f8b04963eac0f0822f0116021c0e281fb03fa09f4197833d273a3b4460f8e4a984319f42858fe8983f307c14084a5016a014c8e3990105063d2c7e5819b02b23c84a5081371e0200cc0838465281a132444b8a00983f02d47a080e5183e0a0c7c5819b2f7252dca508efc983f0954b6b9144983b0cec9ae4c199cce39043408e6097db1344a5c4bb18afa17aa57fc06903912b268e088e332060342563c39d26112b1604c817a856f0adcc634a99a04640bc3418f5e94f7129c3598600944b04242c1812e943b1b1428586be9387121c267928f1ee51e563a987952c6a0a1a377c8010dde270a507c0552359270e1e8932e936346244e1865924e12546b1480ac90871db466f460f901217ec41587f30aba451c4a8860f0c1a210c18b8729137d183e2ae914712a2183c3068f55013e043cb6594da934f0fac86a410d97562034086855d2b7618b4329864f3146))) (q (ReplayFast.packedGroup 6 0x10dc0aa81f506760dac4828907282e1d047d588e327a6004c2be828304363f94128941b1c7504960448fe100223b44092815702aa3f947e584a708ad04960088ed11e42042c0448fe1024a3f2c22b84a708a9115e0448fe10202015417b44559da2128424d8fd92f8a3f741e9d1b7025d049679080891fc2049445b890d07a6129c2548fe52c0a3faa1e9c16100aa02247f0810101223c8409288b7121a004476883d31fca409cb028f8b04a23faa1e9c161043b0024300412580223b4408580891fc205840048f91025e3f440d78fe728164dfc25086011fc902260088ed102c200240448f21021604942118fcb02aa06ac0d78e4b1fce13449a0889b116604bc9bf940b2e3e3f92092c12500223b440e289971f963f440448f211f2222dc48681f4824b02247908fd11faa0e7421b80111da2148c0b080551b9a4ca49a683630726075c17b821d024a2dfc1a08f8b08aa0f4c54a445580122e747f4867f1fca452cb098e3b2da10f4ea8095ad0da61b5c256421d9e423f541ce8009173a2e8c5cc85d70b963f920fac155078607d2044c1931c9600447688359032e06547448fe71fa2566c44d890901123f2c0aa81f481130d6474481931c96065c7f3959b112e470404a80e906c6022486c41f586fe0cec21b838506d6326a044d5211f55021e6638fc72ce900460088fcb1b9a064408981610012021ca3b9107034a2ad40d4836b1c963f947f38fab1936013c0448e89043a07d480a850b1fd20d1633c98fe843b124c2448ce51fc102260ae8fe71e42002406e80891fc207d46098fe90302181433c8bd883eb057401c98fb29fd022606e803923ca566a043c011034e10da008c11302c20d841b19107263e5282004c00903b63d2c0ac8fcb00223c040a98ed106c24afca50400980223c040048fe5010e3c84a928fe90112076c7a586771fce1b040bf8e892c02233c4c091c1126a235406f811b02ca4ceca0d85911fba29ccaa68f730cc6122c7258fd90c063fac0cf84e931d61b34428417f8236140cb7280a92a32465c0c7853b2e1263aa098c8c902fd021e0048fe500223c040b281310cee076c7a580890d363fa40fa8e89003608bc7f3860502ea5aac29d85071446289c5d68fdd010e3fac2459465068a5884c7541f581be4fa2098c08903b63d2c7f38fe12e62233c8e0867717da392c07686c102ea00247f280111e0237349c38e890a22334cc7093ff11ae06f42648291273900260ed80091da2173c04486771e961afc3628c85182604c42c88cf9280904c60088f01001258a4768408b89525332004c5cf01123f9c0088f010cee15f4004816301163d2c35f86c5190a304ca719503021607d2045c00901123f9c2be85cf00223c0402a867701163fa435d96871fd6125c098859129ea2ec4790896b12ca0d8447588b106c63f547d58237025e004c10b9429055a5b9474441319fd6125c08080891fce0044780867731e63c84a7a85951fba126c0b1947700660d94618408b80223c0400480891fce15f401d8dcd0d462a547f0849307a63c849bf810b115e22c447183631f56013c0458891319a08c47f586d31f15022e7d580670c225b1415685130c2a08747c586d31c7500260448fe70afa3f2c045937f1e420024098833b032a3f421e9c0111e0219a4c79400981163f2c0448fe70afa00ec2e786771e961afc362962b190a304c0988009039251940fbc8d3070217c2045c5cf011219dc45888d101163d2c35f8c850391022e7e581f71c9602247f3857d0cee22e44b695f31fd622d446f80111e02058407c808b09521152045c08b00223c047e581f71c9602247f3857d0cee22e44b695f31fd622d401d85cf1b9a3f8435d849317621644c7994771e42115c02f917919360f4c1b586d306e2444222bc0891fce144c0d58fdd1fa20144b268cab1fb21b541e9408b9f9607dc72580f900223c040b080891fce15f433b88b912da57cc7f5897f116a237c45788e3118e173c0348bb10b2263cc790810b01163f8435d96c50a2653447ee82ad2c9a3f6436a8c111f1618547d5408b81f20044780816101123f9c33b84a90d4646cca668fe904a23eac3028d931f16132404596e31d1107de0448fe70afa19dc45c896d2be622c446888b511be07dc22b806901ca03745d88f4b1d121a8c2838fe90b2a3f7222bcfeb09520044780867703923d2c0b0810108ab46cca6682511f563e2c151c33d29d107de45c896d116a22742e780891fce004478086771fc21b1424984d102c22ec49a081f58b2237ea044c08919ed03061218a64811319dc0608f21034206747258ed10112228c74440898f5619dc0608f210342392c07281c9119e24d40e286490ca2004478080a92fc207d499d859126865b9492e86691fc2022436193cd1fba121c4e195691a3d07d6042934301b103063d581c50ca6192432880111e02015433b8dcd03ea52ec72581b31da207dc06280c108ae3a2406c82690546059406985451f86416a151c7ab0cee07d4a5d8e4b08ae3a249ff86510c92194c0d98ed103ee031406080d9021606dc7e881c500223c0402a8dcd0546034c34986a71fc2569c0768fd9039e0724a71848d06760d0446788d71f963e2c49a8455049e362c8a584ab1fba0d8c71d846c88af1eac33b81f52976392c0d98ed1021606dc7e880111e02037c04c81cf0392) (q (ReplayFast.packedGroup 6 0x3b447f381fb215e546478082910a1609cc7f48fd90cfa346a148c17b1fca04147908dcd011e06840fd90af2a323c047f381991da2067ca6880091fc235fc0768b3b2a82502c16e829083f70414790808f03423f9c0cc8ed1033e5344051800903f63f846bf80ed071a041c928818e83f70414790808f03423f9c0cc80090a1609cc7f4940b0cfa2efa047c1051e4207ec0cc8ed11fce3a2406f87ab001211547f4808f0cfa233c8e080cf001a0e3222ac1051e4207ec0cc8e8901be05ec7f287ab2a4a3c0422a82731fc20b5c22b44559da23f9c06f87ab1fb2551c512438db146538a0fdcd17020b05ec7f287ab001204140b881bb1e02043c2e586012e3e53142c884a71fb23f7409e8fe10886230449c955a820b0e3408281b31da206dc7e581fb0aa23f421c6cdcd02f63f941c685791e02043c72587ab08aa04ea1c6ced10f5607ec0dd8f012a3e042c9c141bb82f63f940b2800931fe1804bfa84a727cd04160fd810502ea05ec7f287ab038a00246e68fe7071a392c0dd85791e02043c2c080972a5a134c44b94b9118e18bc0be438da4d60e347448fe703f605d40bd8fe500125e7c81b85d90c065f942b9933f123e3c021c6cfe7020a05d40bd8fe50f56002402993ff29a20a4426484b723fa0e34bcf86270a163f846bf8cd311ad0e3691287653146172c948862f00162f72148d39d2c4240da0fdc17502f63f940048dcd01da039406f8c851fc2392c7448fe9094e140c0ca838c820b05d40bd8fe50f5607140048dcd020a03b407280df1fc2392c74484a70a064ffc13984ad032a06f414885071fb23b447f3939d1fba1324a85410582f63f940fd816b020a3f9c0bd8fe500122efca6b8d7e820b07ec0d98dcd02f63f940fd85791e02043c3d58e4b08aa041444c457982d658a408994a1220e16bc989410582f63f940fd816b00120414a5a8fe10b22638a22ac8bb0b2904167258a19142a00245df85791d12017c0bd8fe503f605ac3d581c50a461494294810508aa2f0c75380908af307ec0bd8fe50f5600242568fe10af206cc7258899099e16065348fd88af312b40048fe71afe2efa256c17b1fca05d400485030a163fa4606838d9fce189cbcb41fba21e3b420cac4ed03f649520bdc4ad00122fa40ca858102f607143458fe1071a09cc0dc438d832a3c842c08ed1071a32142e797c50af1065639187150c221604768838d190a05ec343857d2a82065459d47238c2216040bd81c50386392c42887231fc121460bd838d00121a2c59d836119de3c02391c38d0c36160476885cf0012142c74480950e46214478093c52f8a1394a8648518f560d841b18fd51f560aecc6347238b2261dc30fcf010a0a166c7ee4581871a00242c0861f1e41160625680090b023f9c3438be88b0312b40048be902f607140d98723087e392c2c0817b06c20d3478082a10506043ca658b551136174475e47238366392c1c68c8502f63f443d58175038a071c46891b9299609f4141843f18fe50642ccd0d5185512b60bd8611095a3c842cc8b3a895b12b4768838d0012187e0ce8199184118460bd91b08b330024c1a83611e022efc08784ad1da21eac34385d71fce0a940d988bb1c961656467910a895b0e3464284ad0b0305ec59d44ad801260d42c08361095916060bd8fd10c3e3f2a256cf0102124f142eb94e282f70e34642858102f612b479081b703623f9c7688687321516060bd81b11da215f40db8fe68af316041c6417b9c9603942568f21071a165431681b51da205ec3458fe10af21606a9388af2382142c67a45798b9e5f142e885dd09ca559c28584a11fba3a24232844128464e1a0bdced10216025c072838d0cb2173c3d580091b963724a7181cf039252e4a5d88ef0b0215e446788d30eaa3f744638967091205ec0be98dd04be0c5c25885990e4622522cac38d038a002461081ba895b00240d1819b1fce33ac768438d871a16447f485971e0258a42ca8fdd0d02173c0e284ad1c9623bc7909877194633b2256cfe90d021eac1c685910b2a3f7425681c911a222c42cb8f012c523b442e786111e42549c9bf97c52ff63f9a308c1a119d912b607680df1a1e3f821c6cfe90d021eac004838d1fba122455598dd01da03944b18fe11c9624d41398f731fb10e362e78fe90d0200245e688510f56228c3088f010b7a22dc76884ad1e4206840d18e4b1fa22cec1b08fcb06760e32256c009179a1eac45186111e0216f445b8ed10b9e042c4778e4b095a01a407691cb1fc209ccbe244ad8b9e00245e687ab1146184478085bd116e23bc7258ed102162aaca71806f2f8a12b4ab348ef9da2042c3d580e52972538c26495672f8922de0048dcd036a067455293692a8a3f447908db31739184668c86109147231445d896d119e2bfcc6e48519fd200247f38ced0302556479046cd8a3e530a35dd8e7138918464e28ed08bff05349c545f19d1214149c396c51fc112b626484ed09e206cc7f08fd92f8a3b440768fd70bfd115eb988fe684e700249fa877d04e51156072822f1f9107d600492d2832b0d8478041259fb229a4768408980223c04087810919d23c8200ad3c1126d00460448fe1020200447688161024a046c0c98359032e06547258e891fce03740fa8483094e128424d8fe51fb25f147ee8157002907d67e88e4b00aa024417b822f1f96) (ReplayFast.packedGroup 6 0x3a0c118803d00aa39c40a680591d3601dc03a807900f64c0c047827d116a36ac59584c91d3e13b45828ea882f704941c78e8a825f108c73d81251d16015c74180551ce210342108e95155e001a092c0551ce205ec097812526b639aa092c12f02f6015c02a8e83046a39c40a78125034a066473d8e7329fa530a092ce29007205ec02c8e9b034e325c0dd848b090a3ab474b86d5024a39f20ddc12f00ae015474182351ce2053c02f94fe834f04bc0bd80551ce2053c0d381911d2239cc61e810f027a230c45e890d1192439c0fa412f86fe009c03c832f037639f4108812f05360a54748833b1cd6069421f412f80f20cbc01381bb1cfa08440bd805700aa3a0c11a8e71029e016474d805f1c5200e40fd8e6b138a0cec4608e910526001c073935714ca12140978eac83f70cbcb6b41f5958e001c20d8e94837705ec02a8e71029e0cf419c8e6b1d22069c0d8819b036a39ec71496231ce63aa461e95572986232c45e86312fe505ee02a8e7100b23a6c2cd8ea50b22622a098d6d71cd5049602b8e8304620154738814f024a39acb6b832f29a9049619e935a820b12a41178105046608c474580071cfa040c03f8e710b3604942bf812f8daa3a5a092c4a9020601fc9e28e70820b122473d8153192e00e402f823511162374082857f1d2e1b541518e7c820b017c64b8e7b02a600e4445892b22f222d4af48e7d0daa29c474b408f868201f2044c34d293d007639b983a8023013c9294009954a06e2003c01d1e96004478080071fca054404480091da204c47f481250b363f740478fe70afa04bc79081930a26392c0828e890bb63f82097c01d1e96004478080071fca054404480091da2023c7f3857d025e22bc8e081250b363f74098817b1fd1023e00e8f4b00223c040038fe5024a166c7ee81311fd2065c0d781ad1e423f44725809702f622944648ac7011d05ee28985f0811f00747a581af1fa2065c79080091da222c47c8808e824b0024768801d1e96001c7f28011024a3c02098c0091da2001c7f2801d1e9600447808597024b271429588bd1fce22c44648197035e06b47908fd11c96025c7c88ac7011f43647e54009800e3f9400e8f4b00223c040d281a90322392c7f38f21012e00247f485970c0a61f2004c01d1e96023c7f081a51c960644790809703523f9c04480071fca0044780810530fa0a9445e91b9001259bc6264009803a3d2c004808f1fc200447808089000e3f9408282a5118a25b48e788da820b00747a580110c3d023e00e8f4b032206a47f380071fca148c342894c800f001c7f3801d1e9606a476881af1fa2023c7e58011183a3c02047c0071fce00747a5816f00223c040048197035e06b47908fd11c96025cb8f86011fb2129c7f090d92ac64eac5634007803a3d2c004816f000e535c0474007800e00742118f4a811f3f4400381fb0c5a00747a580111e02023c7258193034a3c8476890d9073a04142c895f1003a3d2c0048de7281504160a58d9f278a22f43178130811f3f84268808f1fa607ec7f0867b1fd216c47ee859109a200747a5808900223c040048351020a18bc9e2951102490416003801d1e96105c0798fe109a202d4316816f1a122eb47908e7f280e503ca49408f9fc2134400e8f4b011207ec33d8fe900223c040048fd30a263f747d386750c06342479081911da2023c58284a31fb1001e7e58007020a3f4400e8f4b02de0044780800902f63b4419d93d126b505ee00e8f4b01123f2c00380111e02053c0fd816f001206940c88e4b1e42025c0bd86050c623fa42fc8591027a22f48dc966f01723a24285901482f7002400e8f4b034a392c0c88f21012e001c0088f01029e05bc9e888ca800f00747a580111e02053c0fd84a7094612ac24e80891fc23f647f58fdd099a090c5828ed1034a06447258f2102f6001a082c01d1e960044780862d020a069c2518ed1281653620bdc62f1a1104160fa801d1e9605bc208951d1b0d023e00e8f4b02de087200ec009038a05ec7f2808f1c9609cc7f0801d020a18b46bf84d1175e5de40e14105803a09cc7f0808f1c9603940828f210f5600247f3819d1da206ec780810905ba186c7f4868303922ceca71818b0c9a193c46883f3173a2ebc5f588b1075a01f216ec2731fc2002416e868331fd0b767f380091fd20cdc16e98fe866f06ec78081051e420674768808f1c9603943d580090cea164435d42dd83763c040bd8fe504e63f840478e4b01ca1eac16e85291f4e1644ab242dd84e60b747f3817b1fca3fa466f87c11fd606ec78081051e420674768801d1fa2372c6e48bc317ba157c9838973071a16442d8935b1fba5c141a1833717de1b944e0438d82f63f9400485ca803b09cc0828f21071a35fc00e438d820a3c840cd8ed104e63f840478e4b01ca1eac00481a31fce1344c51916285bb09cc7f0808f1c96002416e8fe71afe13445d7926b0ec25becbcf42dd9f96023c72580e5020a3c840ce8ed105ba3c04084838d0ae23f421c6c10503463c8216ec17b1fca0414790819d1da209cc7f080091b9a5494a8c816524ea3fa42d786832626307c5c4427384e606ec7804273820a3c84139819d1da2023c72580e505235f1c8d342739fce07ec33e8fe90a163a240478e4b2aa23f9c00484c924d640da0fdc00931fd023e0828f2102f63f9404781990342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190465d915116611c5e0718533128a251c8e091b9270e566479581991cad1c5626684cf208a06cc72b46e58ae6293402b805507d646043ec87df06f915ce02c80530ae6196428c46bdb12617f22b9c57308061aee03b807500f201ec528457380861e341f98e7922fe014c02c8cb30dfa5e4c26086bb0ae5184658c8acd2266462442d880328f515ce2b98b4315d62c645568acc8ae74d1c402857313de27b44c49147103e1af43088ab722662b6a308c9ef131260d487e86108d7b2b4458e89a115dd1aee029805916121a9698d80270052435493587fd07e21954b34469d9426190450c461f80b2014c79f45d9948a284c9168a28808729142ec80431cf2187c41b887710c21fc432c805900a619c4339851b096e2af434e96dd13ca221c3528abf162248b457c46a58f021a945618e2f17551a9629497bd2f022bf234ecacb162e48b4580462780ae014c7f94623950644ec53c461f8bb2010c436883700b2014c42990eb2f25176652688710bb117c602c80550fca3a722ecc86b098e39e40218057005201ec3af87fd2696135ca4d4595a182201447c44c787d6131a2b8c317123514c625884d50439131e3fe92a08087010c263887310ea2cf2263c0430ae239e4334866700f2165437185d900f61e3438b80430cb246244f7898913e226944ce87730d3a1a5c33b97452d861bfc26389dd0f321c743a7874d0a622c2ca568a608a63121c87e85f101c614c44a3897b0c8a49cc51444c780b2015c02982eb203e131c2f882b510e62a022f8c05300aa39bc2cd8ea2898f21cc58540439cf216542ec8659231227bc4c489f1134a267440586e30d4a1a7433b805900ae0124029805500f201ec2f8878d0e961c5c33386690c3e1fc4ba296b10dfe277477b881f05d635dc80f8623091229dc4fb84c70085188e3f8898910161bfc40f96b10ee620a466d85930662166cc598ef88c3f46244f68b1913be2baa2f8ce790b2a176432c91890be2184632c86670cd22c0457b917f22662aea2f8ce790b2a17643b985f115da199c43a8b168be329042edd17f1425176673c85d90cd6176a2ecc86f1cf217643348b0e8bb316545a38e7910ea2d0457a86ff2546199c59045959cf217642ca45db90e62d2a2ecc05900ae1e0cb0a45958cb22cc4335866716722c4c4028873166a4a14571458187ce5a8a2b9c7f10fe62bba2b8c873168515be12198308aa3154457585d715b11546c1a85d1160d135e8a68674895b130431181972f11115e911884088ab06fcbb181c288232014a309174881b0f8c7e043ada65a453412588170f065b349af92f1026215bc2fa8d8e871b4cb48a6824b141e050c65084d6868709748914337a742628a18fc98d139a4a9c85d42dd9002493c3f642a380a6016473c988f203909be3b4874704de3ae214dc76122390a4e3fd96e884ff1d744198f77122509ce260963b0efa57248f9421d8cba25d44f88ac10c1907ee06986bc802f122c373801708dd07d61b78ab52c5106ee3c5885e834f3ef47b4417b90a63b32098d1570f3904be40d918d0456423c3c2822704ea11f495d92b1028a3752001c04d01c6000a092c341319504160828e91024a04bc7454105824a3a2c0828e7b0262064c73981bb020a39ec098817b032604947458a0d082e0c7a0bdc1051cf604c40c98e73034a39ac0d683c3024a3a2c02b8e8300aa39c4013807902f64c0c73e82112c42069c0fa8ab103770e7420b8e94834f041473d8131034a064c0d68ea91cd6015c74180551ce205ec9818e7d00f2009c10896210192069c1e181251d160f1c0dd8aa703eb105c9b341bb820a39ec09881a5035a3aa473580571d060154738817b260639f403c8027042203240a5810900b23a6c32083d303763a5a0d3ca9d15121904547417b820a39ec0928e8b004e09f463f8e7d04fe069a098c1312dae38a40828e7b026206a4754817b1d2e134c0c88e73187a049474580571d060cbc1a68a111cf905ee0828e7b026206447398c3d1c52049474580571d0600a403d817b065e0d3473e8465050a132444f417badae04c671481051cf6049474580571d060154738802700f239ac0a5817b1cfa04c40fd821104fa07d407381a683f739ac02a8e71065e01f445a80571d0605ec73e81251d16052c0828e7b00b23a6c02f86d51d5a08dc2459357034f10b4003417b850a4c0a098ce9700aa39c40a58109020a39ec02c8e9b00f60f4c2c1857f1d52560475241058786016474d80571d060154738802700f207140a6817b034e39f4108827d026238a4b1196d71cd6070c0fa8e97088607ec11b82332bfe3ab400384c9099e3a7c0828b5b0d4e3a920fdc0591d363a5c242827d00aa39c40a6807700f6017c86d9409099e15fc74f8ea50d4e18020fac0591d36015c741805f0daa3ab411b848b21b613240dd413182f6069c73e8079004e084402b8e8301920a54003823301d604c402a8e71029a016474d805f007606ec74b848522f506ee014807b08c9069e0bd80551ce2053402c8e9b00ae3a0c03b8079007a08c40d38e9703765b5c7359303011e09f445a879b16563a7a0ddc0571d0605ec02a8e711c520a149818130834f015c7418231007a0154738814d00b23a6c02f8485034e38a4b11828521b6222c98184d3237239ac75494cb033a39ca0d3c1a71cd605ecb6b41a780ae) (ReplayFast.packedGroup 6 0x2402012c0230052000429198ff0aa2009403a880d0cbe010c56d856500f2009a021c02931fe008c2a8802500ea2034000852300862c64bea862f1686572c5fb961d0eb221c432a80488087010c03cc62d2b762b7a021c7f30002148c014865f00861574406868d0422572c4c7898b0eee26249438a79103e2c74bd08b1680eb008c01480010a462b645838af70abe18bc402865d004f38ac3464025804663fc01480010a46009432c802715b22c1c021934b1615009e014880d004a196401198ff0aa20004291934b004e0b1c80e868d0422262c3bb909710b60fcc3138a8114fa0b9453a4027805221549a5802331fe01dc00098e30c9a14f443b8027149a18f450c4025b1fe0004014807500f601e432f802507d6587c325855880f3008c5104025804a00a442a802331fe154403b800131c6148c02c805721063efc83088770f62026c84086e715c62cc4021c7f70c7a0922012c02331fe154403b800131c600a442a805900ae2c2c5a1865f20aa3efc83088770f62026c84086e71669008e012807900b2015401185c500021a9c0218a4c80f301e40298001004a098c08281db00aa008c02c85c50d4e16445148a190c6e3dfc78a80df1bf101e601280550046000402c85c50d4e42ba012c05900aa008c40885c48047008c0ed802522fe0ac2012c1bb0046076c012807900ee01ec00080750ab2333c7c482b883770f84000807500f6008c0ed8559199e132401281bb15be014c0cb819309c106ee011819702ea015c000807500f6076c8a68559199e009401488550cb2014c20f843303762ca456f89ed13f2451c3118a80804b000403a807b06f5008e012802307c219a42228ccf031e0f541518b0d25410a8e151866909ae00a442a8876854701ec33480770c02135c33482a3000201d42848501088a0f840118ccf004a063c87883d5106a132402980790be24a64189843b076e1d1c90a84eb15be138226bc0010a7a111633482b18002407422282b11499111643882a287c3000403a807b0cd20ae41bdcb0d07d64604950855885731964014885500ae29341588c3709ae5ea2158c6590052015c509866d229a28a47188a3885470004bda8b0d07d6460480e42638d661a845074211a18a215a021c6b300863264425409b80b2015c3d886f680531aec014805900a61e04435886f10da0a8c774867331fe28e45208a21149a291457d8e2e805300a443186ba808701dc03d869b0d7900a635d8001008614f402c80531dd200a43ab80498d4a195a021c05900a63ba488c80290f02000403b807500f201ec2ac92550546132432a84e50cb26234c7f8d6b0086026c0248b2c81376234000807500f61564264805900ae010c84298ff1a4601265108053020a0004291805900aa4e8c01c80dd2b32226c0248b1315c64e2485d404980b2015c02a91ef1e32421415c83e10e02580a021d88d00b2015c5938b3516162bbc2e890848053000403a805900a601ec01491191dd2010c2ac97d7164e2c2c7d38afb004d010e014961d149900a688c8029106e000402c80531dd22b7c57c807731c6009a014d119144220dc2c8805300b262340138ee915f5009e02c805509dd000601380011481000e03b8075004a0fac32983ef2f6a588487040018052000420089fc800300a402182111cf21964029810500ee01d402c805700f201ec00080031f723eec52880e3090e370c3b883f31052604c4f889ed11ee2674024800705621e443c789c91352111404d88ad08d901261f982eb08360afc7a282630a65000e000804300a6041402c82b5000e106c20a80491eda3dd47a98487046a053c00140498086014c0828d89029a0dea000c04300a6041402c8057009201547868eff1e163b9c0718487000e106c20a8efb1e0655ac11a800106bd00a60218053020a015c02a85270ae600a478482bb1dfd149e10886ba805300a402980431cf21964013807500ae01e43b785731c46001c189951d06fe10b41c795c1148a281450688050fea0c5c1fa87c3207a3da42938f4e8ae700a44fe4533829a0d7a108c027008601640298519148208443398fa731fe016402a87870c3e2884509852920ba3c342cd90708573016402b805520d242142cd8f18842319ac73c402980b2014c6e84027808615cc37280270bb6132401495cf1922196433885d9144100a602c80532f261d145438a0d00a60164bc9992500ee01d403c807b14a20fd44fe4027808615cc01388150ef5009e37288270ae6010c02c805700a6009c8bf979315aa12bc26099250ea22c845418b470fe2619c0828e011f6a0ae44f140278ae61e3402180590052014c03d8105207a40d424380271dca1c5c264871508ca40ca013c027065e15cc021903d00b240d42438053020a038c02b8fb500aa3c24372878d009200ec58f814b00fa411c45788b5238224ec7999179270e14d4299904904663cac31f84c90ea2001c82291f10f3e186c30840278ae6010c81e8059206a121c029810501c6015c7da80551e121b943c68049004e01e4a2596d71dca00ec0a587230a66378c4a38233046246e40038f972b32084414a8e568e47016481a80551e12121c029810501c62c7c823878d0e46229c4a493870a6a3cac31f9013208a186c589968b15251c8e3a880551e12052c01d80571f6a0124459888f002201f49ec82350ff2)) (q (ReplayFast.packedGroup 6 0x1b2c36486c700660514b218113055a35e40aa8dcf06c60d946e0821911da24fc2368ddf093a078461848118d961b1c10d47ef859a57ba13bd29d04ed1f3e04b80e91a091e76087942a8f330944124478f9ff21ab613a86ac8c1f273430789ca8bc304ac2f085888ecb19a43b294668c631e340ed81fa87b719dc1ed4531896e40421edc76f0c6214a4298426d87b609b2013c55f100a177c94380271396148c8dd86fd28911d9e31a8d111a8918d632e98fe8c6318c431a8bbe8d232054b4646558c6620e2329c1270159193e31b9396844304042a54205840a51b4b1f8221213d17a632c81311869135661a85cb1552420a10ed45f2b8203160628767043a1fbc26a85950ffa5734a5692b319f618b4329874d1a9214a46a88ec51a9a34cc63187710bce1e4c37e878e8bcf60d46a489b51376254c4c4888718361a343ce8d308b2b4d2c5de44d58fde08745e484d50fde08745ff44d58ece165493480c50e9a13522cac7ef043a52b432a8bb885e31dc4294904d0d1a1a4417882ef0bd2179c8bd44d5b1fe14a476283f1a7aa25ba11ec23d22190f7e3e7860c843b13545d184d5171e1654062876f0c9e63fc5ef83df096218c43cc821c87bf63fc32e8317178a1fec2af8d5d31fe0f7c1fa83f125be2de21f8ccff1a6631421efc62f0abe19741ef84df12ee05d430684af176a03143b783f10caa032494b81bf0a4607149b7464f8ece49a22cac64f2c424acc3ef87dd0fb221541f8876724d2212c3b380c509aa193c3f48595099214a45e28fdb2b9642bc5e944d5902213522cad0af021913562ca8bbd018a1dbc3b387e9267227c4062876f0ece5734a568ba90c5a13543f44595909a03143b387e910b6414c2ca86fd0dfe5734679810c90b72e6c3b387e90cbe196493498350fe603145e5813117b62ae437f89d3082226941fa943d16e24b7c5d6484d818a1d9c426885b0abe1fcc402876f105249a43f4983526723cec317865d1282009c4f7831b0a5e254cc06858890b72014062876f0ece1fa4be995cd18e121362af87f3100a03143b788290ece49a43f4983526723cec31789ef0faa4aa2062c767018a1fa693498fe8e7f0c7440096292a920d9487d430d8cea16fcbc940c58fd20fc4438830b109a5874062873f3152217c369830d05ee216c4de40c586164b9406281ad087e0bdc3be885fa91212a4b25485b835a10fa307c9590c1d214e41793e126264c9c316970290a3206c989484ba5560614857866b28ee34323f4c7e917ba20463fe92b28fd30fc4c2f87e88fdf1ff466147e997862fdc3f995c110561fa48848ba117f646f45c647e9978619dc5fb98352b8218bc2af8bb30fd2337440284f318d224841bf83f31cba07146a147e989621fcc33b98350c5e157c4158bfb100a197479d8921004e39dc18b831b01da6032151c47905451f9607b923a8f6325447a143d1871e4c7c1b9881b2c5109de1e88276842b202c1fa972913e226944ce874b14ae1fc437f90b32d8627742088b49042a0bc4244944c8f571a3c07696ae8f3f15148f1479d8cb204c23ccc63109ab12c429484d48f2b0f2412f87948f1f402c91f478190ea1aa213bc801106a2a1c6a383fb0dca0e4413b90f50fdd11fe32f918b26e646221c6c47f0cd21d941c685c48ef7026c847840130023fe42d6847d0fbe1fa413a85268ecb19a41d64737829a473409f43ad88fe0eb2391c1650aad1c5e3bb98248e2b0f144e346ada11e591c23d84e08d531a5c35686b10d5207ea380d4e51c921e5a37bc63329651bbe31987f11ca50b7613086de8003000416e426f800209ba13fc00104fd07ee00081fa825f000409746e580021bba1fcc00107f1179600085e4874f00041d343ed80020fb2169c00105a5136600084d881a7000406940418002010235ec00120491aee0008fb28d4b0004b41469d80023b32335c0012001192e0008c768c4f0004b4f43cf80020f3a041c0010105154e000855285ef000417b46238002382230fc0011aad184600092ce865b000419645f1800236620eac00103a90f0600083c083bb00040ee45db800249f22ecc001320115ce0008a308aaf00048c9455180022cfa2a5c001151514ce00098f8898b00042624527800242da284c00125e5140600092c489df000474944eb80024ad2270c0012561135e0008d4a888b00048e2441f80024a421f0c0010a9508260008208876f0004933437b80024252172c0010aad0b1e00090c2858300044d642b980024692155c00105550ac600092408547000491e42638002434a124c001228906ee0009238820b0004909409b8002483a048c00123f101ee00089b880f300048d140778002454a03ac0012281016600089d880af000487f4037800200da02ac0010121014e02990410d1640ea029c68130ad01267888efb0d163c32014c7f9245600a4ba68bb2805318cc00f87f9245627945da85d710122112012c2130581008e3b686ff20f251bc3c940038efa130429040018046000c01280010a76151402480291482413c5094023945200940ed802300ee015c02a86490cce486c3f587e3324e0de420c976e8007293401281db10e6000a024c023005201243308a20809328a432c80250052000402c80530a8a14ecba784c1193257b45208a0d143243349348f5713fa293451c83f50d3a4df2021c65f2fb6) (q (ReplayFast.packedGroup 6 0x35e401d81291bba058c027805d111a036c2ec8df10e0e0bcc42f421f86d201ac6e086cb0d8e044ca509403065e36fc11893bc82530da40358dc1025235e4089835d0462500c6df412980c23794247836906c2376c0358dc100ba1b2c363857f025224c449988eb1172086c10f8233055a0aec6e38d7301ea49741a6436980d637040308de50d961b1c6e782350436239449583691af20dc46ee8389891e04a21b8cdcf00d6370411a86cb0d8e086c47288dd06d235e40fe8dbf00c2379447689a3069e218a0fec6cb067a07f21b4c0611bca373c36586c700d6370411a821b11da268c1a78df106ba3774a5086d518b90d7636586c700d6370410d88e51256238c02780611bca0174364803f091e220c22e857b1bd206a40d98da701ca359a1a7c6c7103a090c24b8708849711b46ef406b86c6373c0308de500ba1b1c0358df1103a090c24b87091346243c1c541298d9215fc22e406b86c6373c1b883691ac61b2c03584d706e20da46b187dd06ba0e241a78dc700d6092c1b18dcf00c2379402e80510912113c6f080ef0252377436a8c5d1b7e528401e8d79067a3352227c0611bca1224028805d095246cc6d380eb02523774b3f86d5099213a46df8c7d1acd0d761a78dc700d6092c1b18dcf00c2379402e86c90d8e16442de8ddf00a21224237893d126a2434873832f294235e401d88e92c1a369c6f084a923650d3e1ae81450286098c6f0844f0b7a15b46ef834f01c603a46b98c291acd113e1ae806b06c6373c1b883691ac61b2c428844f0fd90d7603583631b9e0dc41b48d630d960d7426bc7ed2626113e36994a11b7e35e419e90f303f90d761b883691ac61f741ae834f0713377c24f8b3286bb0dc46b1835d1bc203b4b0c8da686bb092c25491b31b4e039406f8d671ae60b34a68434f80c23794244805100d60d8c6e7805d0d9604a46ee86d518ba36fca50803d1af2222c19e8e02825301846f2848900a2017436486c7007e5384038890b127e24cc237845d0ba615fc1c498fb1af101ae12583631b9e0dc41b480611bca358c033806f10c208ec11f811f1b7e371c0f386d506b637741a78b370252275c0af826300d61c4c7a6869c869f1f740308de500ba358c36486c70b2216ec22681431bda377c131846f1bc224d454d94a50cfe25142bf8de90a6a63fc6bc81a902931e340694129aeda135c227406b8d92098c02a8de101fe03ec6d38d670d16133cb19406182ca01840358dc106c6373c43082430b5e55bc6f8406b80c2358c11a8231046e01ac6e78dbf1be2206c2d7835d14dd01ae11a82371b9e55c46f84061829204a436586c700d6370410d88e311ca013c0308d7900761b24a8c8d91021621ec04b834f1acd1ade0768d7a869f54646d38d790076059402e933f006606f41a78ddd032a3784076848d1105065625393d682931b2c363806b1b82086c476893f0d920522094c6cb0d8e01ac6e0821b11da24fc3648129029316442dc84731bbd04a636586c700d6370410d88e51162013c0308d790076059436498f31b22042c43d80971ace06b46f4885b0b0658946ee406b80c235e41b881951b4e01ac09484a327da1adc6f941299bba63cc6b181290fba5862094cd910b961aac34f8de90c4a37b42c18605177901ae0ca8da706c6373c1b8836900c235e401d805d1ac61b2c36486c70b2216bc2dc87ed1bbe01440a48ddd090a11bc49b893d1256243403585831bd2065c0d683851b22359c094809710f5052625181490da237c20a4c03b02ca052444a893d01b6243402a98d7048a36fa44ac5b91bbe014402e81490916561a0cac06106c6373c6bc8165113e06546ee84a3112a469c46788d3126a2424c6b8dbf0292218a44ac1650bf906560b2889500c235e401d85831bd206544568051279a377a456c89f00ba55bc8bd84911be1227e07680eb1bc2371c1238556832b01846bc803b00ba358c2dc8ddf00a212148bd80ed01ca037c6f08d671ae61a9c2538194912b0d8c6e7806106e20da46bc81651ac61d0419e8dbf112a1fb436986d7279a37c46ee8ddf00a229c4494892b126a29b40a4960b1bc122560b287dd0b5e5522431c6d51be121866b18235048608ec6e08df11b7e0da41b88a6e90bf371c2178df290b701749e3434da78e36420a4c6c90d8e16442dc8ddf091611ba036c233046e371c2a88df080d71b2422e8db714e2120c6f08ddf0d6a16e49f640619ac615e202ec6cb0d8e01ac02e8da702a605640a68d791b9e36141b194a11b824eec365806c80bb019403586cb0d8e01746f2815702a205746bc8d851b9e0644089836306ca36446e0821b11ca46e4030406d865e0d340a440619ac606a40d28de91ace025c05c952d099213446ee8de118da0d2a02ec06d1b0a052c6bc806500c2017436586c9035206440d28de91b22359c087809710f221fc44b88c12a5a05046ee884d8b2229aa425c097107306946b34811813207860c88d90829307f46df406d80c2017403586cb0d921b1c0f08d7300da041c08d81131b2235e404c815510f6373c472836304363702036c06d00d605246b186cb0d921b1ca3b941b220e16442d78ddf262611bc49e88eb043620e20f0c06d00d605246b186c90d8e03cc0f094772836441c2c885af1bbe4c4c237893d11d6204441ccdc106c6373ca5081551af10786036806b0292) (ReplayFast.packedGroup 6 0x22ec46e893b296a16441b48ddf00df559c26488d72daa01bc6f886d52ae201c21aec35d1b210da66f081fd1b4e0174b9888cf126a1b24363848708d90d760fe8da700c236142738de083fb003c6ee80891bca128c6f080611b0a013402e86cb0d9205bc0fe8d91021e0da46b3803901d2025c43d8879112e0d746b980f300aa08bc44584872abe5f2c6ef435d80c23614087835c86d30da40d28d7886d3003c6ee80891bca06b46f484a303fa36440b7836915a637840308d851bda271446289252b250da60b7800f1bba128c118c5910bf907f60078ddd0112379425180611b0a08c42c893ed0d561a7c6f6859d03f908c60308d85001e37740c88d791bc2065c05d81fd9bbe559c3b0819327b502ee36486c719cd022605d8da71bc202246bc80611b0a07f408781e083fb378405d8da7011235e41188d7303fa0da40c8884b1b2107f60308d850b2e07f46f6436980c2361402686cb0d920a9445e836910f508c66f080bb1b4e02246bc823106ba0da601c883886bb038c0308d85009a092a118c089102235e2044c0611b0a013401d8109046237b404481fd1ae6038c12580950132359c0c98d9084971b2c3649242811308c46f680611b0a042401d8493009a1b2c36486c7138a55ec45e88c51bbe21ec4b6824b0d0a37a40d68d67012a0222125c05d31ba2ec434c8de8846301846c281090926165c33f94bf0bde15f4118983483fb01846c2859b0a26377a05dcde10d1603b4249800f1bba01846c2805d0392233c49a806d1bbe559c26488d680db1b24363859b08dd003e364806d001e3794247838908b635e40fe80ba84374f7428f824a83fb01b40078de5071235e4364848f08ba15ec6f481a91b4e01846c2819d1b22043c3638b731bbe141c2828d731bda165c9cf400f84363784253800f1b4e05bc1ae40719b9e07f46df400f843637840308d85001e35e4084806d0d9201c433b86a71bd2160caf2806908b901c610d8de1094e01c48648dce80e3003c6bc80611b0a01c4c8b8de880e31b2403683691ace01c4264845b090a377c10d8de1001e35e40308d8502120dc2038c0e5043637840308d85001e35e4084803f00e212146ef83718a0e35ccabf8a7e86d3086c6f084a7007e01740d0925509da36441b48071090a377c2838e851ae50da63be8d6301d6037c6e38d730f5e140c47d407180c23614026805d282a01c46e3421b8d9201b4246845b099e359c0078d791b6e160c6f4821b035a369a10dc6c900da123422d84cf1ace003c6bc8db70b0637a407680611b0a06846c891a7119e22ec2ff400f80da1b240b5800f1be2124422d8219017501c650b8df2801f05ac01f84ab001e01c46f082631b8e086c6e7836906ba369a1b4c23f00c23614075952a869b06746c8421b80e23784364806d001e116c0b5854b181a03f46f484d31acd086653d8df280e31b24036800f00e2116a05dcde100e3133c2668d67036637a2007c06f091a12146f08ddf043605ac1318dc7095601846c280710a6653346e7800f1b8101c636586c701fa359c0388dc1056a1ee410c40718de2152451e406d80da369c49488bb00c236140388d79069a02ec2ff8d90869b01b46d3892b11a2018416d8d8485e71b24363846c80e301b46d380711bca24ac46891a700da369c49988b9126223840308d8500ba019c07580e501da371c6b38de10d7a01f45128dcf065e37a40fe84ed151a36fa038c06d1b4e24cc45c80611b0a01c46bc81090afe58aa125c59b1b4902ee07281991acd01c601f892900da369c05d8d9100da369c496897d1256259446880611b0a0174394871b0fa601c40ce81991bd2359c34384d322ba191432191c92fd2345205dc8bb00c2361402686cb0d92530c0878c4f0b3621e46f68ddf013202262898d7280e324a401f80611b0a013436586c90af637a40ce8d91021e21e404b81b31acd01b6494803f05e601b46f2857f050235e2036c93111d60d34496889b126624a401f80611b0a013402e86cb0d920da46f0824b01b603fc07980f900e2371c6b98d6700da08fc11c80bb012a37046e78dbf04fa21e404481091af1092e1b48de102de24c4475834d125224d401f86c90d8e092c499893100c23614026805d0d8e127497c822f00e203bc6e38dff049a3704a7d8dbe86d305bc253835d8d6a18021a6c6c7091e123424884851bca37846f88ddf02de0404045953b1b824ee46df42f3926622e40308d8505e64f646bc42f3925200fc140c0611b0a013436586c9034a06446b38d91012e043c43c42319bd21ac46f9421b8a0e35ca094c25305e501ae40e849712960d3a030c05d00c237940358dc106d2058c1b08ddb0252377410d822f046e08cc6f88dc70492098c07f80f501f637846d38d731ace1a2c10fc2bb1875086e10f8d79007604a46ee836902c601ac6e0804f00c2379402e86cb0d921b1c10d88ed11d624fc118824f0502371c1798de10926223406d849904950bce250810300fd0a061b48231049e1b2c363806b1b82086c47188cf043e35e401d81291bba013c0308de500ba58346f084a1236601fc6d380fd314a359a118c6cb0d8e01ac6e0821b11ca23740948ddd06d2058c0308de51b7e319413e82310926125c6f08df104c6095c6e3879b0502359a118c6cb0d8e01ac6e0821b11ca23746df8c6506d2087c47689a311d6)))) (q (q (ReplayFast.packedGroup 6 0x5c84a3281f79fe208ec12741299ebe00ec0ad94651fe23d7c0ad81d103ee24ba030cf5f046216442da85bf20320dc4094823d1caa018410f424f849e3e4a030d029091201447af815b0cee4844343902d056a142c15b8e9109921394acc90172e42226c4968060856b484428582b4856f3fc4771803b20522d6c08190312e92090c4468d3b130e5c84b59878d0e1508f60948ff106e23b8c01d85b5205216fc80c848900a23d7c0ad8231043e19dc90886870a1640b474884ed03423ca4a0a8fd116b640c4afd95a0825304a410fc66931fd058e34a98fe825337d454a8801043e0dc42da90290b7e406424480511ebe056c11892110d0e142c8168e9109da068479480990252001c15b8361201904a60b180fd0a9640c47718129151a5c8411e8f92843f39542da821f2422058c1b88ee3007616d481485bf203212247af815b04620d84285900d06c63a447d880952a420adc4538fd10022098c818421f9ebe16d481483711bea2a540e187df1caa056c0dc836102360e2480683631d22087c7d843898c365f7c1dc92510e722a4421d43718b7637d41b4c85129410d760af81131bea08d4121823b1f6240c47c986d3165d0d3e249834d8a0a408a15ace911ebe3fc404a80b5000e08fc0ac80eb038e631c46888d3056a46e44848fb1016e09f4141984b293d0bee24486812032141481742f3821e0134076941c81e3074c131407b820215640508e550a0e4064285902f0b3a0134087813d118201ec7f885072032142c817859d021e04f446089391ee6405c46188fd0f1a02840788b5b2062122c23584412f1903c672a8039000e039c11f80c105f640c436a828280f71a9403d9031000e0904b5f40a1814203c417980d885eb034c35f42f3a73a1d8c9ce82691bea5452146d39d1bea0a3214ccdf501da03ac06f90231fa23a44179939d051b0a3414c951485e7037c74880ed204613b4816867d0503142c817424f9fe2090c36a90308497014402f8513203108e607480dd043108c607680df0433408c2858e9083fb15ec0f0c1a9205902fe0cb8f28817702fc05d842d1fe102fe2a8902901fe1b4c1268df502ce044c08a81192a76098c7838f29286e406481182cd0b364fbc74840bb8aa240a40ae837f091e041c015803308a63b8c3089721293e0a5472a80bb204602fc26484d316b61abc81640bfa56e117a05dce55293e09f405f406f9f26055c0938e550176408c0f0806f092e40c435291f51fe20e14482890711c6237430a9371055a09f4aef828283c33e4c09380dd01ce3a447e8842d23ea3fc4a828905120e238c45886152a120ab4a498f2880df013c0ab8127007601ba05dce55009e055c093803b092603a4037c06f0113013c2168417000e0a0c17a900c80df47d4a268ff080db4d249e3406b872e1ffc1a940618886121422c405d895214fc02a4057836a3cda01ec4a70d6a4fb2007c0611b0a015c6bc8109007a37940078ddd00de1b1c5b98ddf00da578c6b3403d80de00f46b980891bbe01846c280571af21b24363850b1bda1674239893f118a271201ec05d1ace01846c280571af2042401e804d00d5022602e8d6700db01846c280571af2042401e806f009a141c6b9806b81ba0254125405d80ae35e40308d8500ba24fc46289c500de003c6ee95e31bbe01846c285910b3a37b434d85ca80bb003c6ee806f2bc6377c79e802f00ba37c424582f280bb01bc0078ddd2b4609f407e80571af201846c286d51b7e017446f88b500fa0cf46e781710a95017602b8d790d963194a138dc121de373a02bc05702d60864037405780de003c6ee80611b0a379402b806b1ace01746f495d51bbe122403681a9127e369c46294c3069901ae02b806f001e37740308d852bc606940cc8ddf1b4e364424486cd00d90176316806f001e377405a80891b7e017412780ba80bb02246df800f1bba373c4318057007a0174035834f0d0e267c1408da6817705a4a0181152ada06fa044c00f1bba01bc2508089047208ec6e38dcf0206189a044c0bb0d0e02246d340bb80ae01bc0308d8500ba02ec6f8849700d6373c0f088d512d263746f986b90d42369c8ae8dec83c300f40078ddd00de12840308d85009a01748bc935701b6189c6e340bb807a01bc0078ddd00c2361402686cb0d921b1c05d8da70202059c0c88c111b223704087809711024ee205dc05700c2361407287368113078402b803d00c2361402686cb0d92043c04b96a080af01bc0308d850b2e166c6f685051bbd00f60078ddd00de00ec6bc803d1b7e00e46b380891bca03f427486c7146612840308d852bc646fc63686d51bbe015c2248df10b36373c40e8b02811303f4250816b237e0152038c2312aad01be6f081fd1b4e03b40448de5001e37740308d8500ba1b2405d8ded0d0601c46bc81090392233c46888d5126a22ec46e893b2a7e52d46ef859100dd01c66f081fd1b4e02ec6f680711ace0d740078ddd0112379425180611b0a05ac0ce8de9046258b205dc0711ace37840fe8da701da003c6ee80891bca01846c2805d01761a4c6f484d12e624efc42681c281770d740fe8da7011237946f098ff0d1237a40ce8d790b9602246f28de100c236142c885b10176377a038cde103fa369c1ae800f1bba06846f48689011237940cc8d7900c2361408480ed00ba5cc446788d111aa) (q (ReplayFast.packedGroup 6 0x346030902902aa05840d48ee302ae06b46438e55023e3ca408080f10b223fc406890271f2605748d984830952128481897210bd905767f89029048a09341288fb1000e40c4ba4804f01ce125c906415583b60184814805b205e0d1481641298a0e406208fc1db00c240a402d902f03223b8c0cb902d0cf2222207cc1a51ca903c60ed9477023e63cc02d902f2fba5e2461a40bbae42136c27296b32ace3ad2030c1db00c102260d68e5480c3016c8178089035a40b403090230cf663fa030c05b00c216bc817808901f2064c0d6818125e23ca4816860500de3b8c2dc9019094e46cc17b8ff1204e3e4c12282511f6240c43738bda8113022481680bb1d7e408a05dc0bb1e52395404b80610b7240642c880f1202e3dcc450956281e30584b8f40bb8112065c81640899caa01bc030862d038242bc316805b205e63fc1ac867b1d22408caa884a709923ac49b695dc80df37d42bc4061a8ee63cc794816100b640bc6fa811f02263b8c030873f00de03ccb2190d7095a30d2037ce551d22553472a8e9101ba017c01888a7114a01bc8dc8ff1299210b413e8c7f0505018608f805b00c240ba037c03b06fe0554037888f090617e2030d8f32fba06b43128c3480b7018402d869f2fe901be7f88235047e090c11d81f71f623f448188f930176405a02dc0f100b608e472a405b81e201bc02d901880df144c748806981c60d3202dc05b202e01840378ff1011206b40d28f291dc6042c814902d0afa05741e9405b80c201bc7f8808901e206b40d28f291dc6042c814902d0afa016c7e8937f117225b406d81611bea01a48118f6501c657cc7489031094a471a034c6a309d20f74b59405b9dc6016c03486eb01de0862083c50b204503c6814806101e239540d28061035a40b4771857d01123ca4771810b00de3fc40ae810720320144244889103ee0f4c80b410781123ca4085806101f201bc7f8815d02c2144c1a7805f112208bc12190df206103c60378ff1205205740448f2900c2058407890190b7e0d3cad69629020e3b8c2829023025201b42679017049607dc448412980723fc4814815d2e42092c28981f72ace3a4444584c92bcd03c60448f29007201bc7f8902902ba01840b094f31bea01442448129223645e4446889b116a261ca64827d01e2058c771972126fe5424b5c902d1f260cbc34c86d5293e60d48188fb10dce1c220b1c3692c5103c60378ff120520574244803900a204a48bc88b501123ca40308161278e3b8cb1481a90b2203c2094c0891e52025c0378ff100c2058411f824306ba07dc7e8903102c6098c81140f1a05a40a42448051016a00e47f8815d2236444c7098d3b11363d9480b974929920404078824904a20a0a044c06f1fe201840b098f32a4a06442c885bf205239a477190190076014424481931caa0d640cb8e91205a03742be808902020344481944d1c265d248fa8799202d0346117824300aa12a48184089a05a40a48118f6509a246aa037c06106c63ec420b900d00de3a440448f2901320aec030828f01a2229c473824f00be37d454a8161025239540d281ad1dc640b4085825720622b24457937f2b0a40a480c869f1bed0a3e070823c84af3b8c07c86a504ae176415590230f4240a4071951a849f0184119823d885a3f42094c2bb10024c14a67827d114e239c30a8f9318fe1b4c0ef9031046e50a2044c06f1d2201846fa8a9531e654940c88197032616fc1b190291dc640b480c8fb102ae15f42448e5501ba321c2168089000e08cc70586d7202d01be03080f30a2237d454a880106b23ca409494772c5200c4b218ee306c60ab43c58fb100de1a6434f902d038240a49bf88af11c618547c9828f18fd01be03083631f6251dc07996430f1658a4771836106b214446fa8a9510020584a79842d14920e4c00382e10c5208cc1349661035a172c0379028825301841ac8f2901e637d454a87df02c216d42df9029203210b420b8051000e40341dd8129035206b47718c871caa055c04b850b2aba408c0b185d920621f0417c8791055a031a094c0610b6a40a42df9019091216441ac8f291bea2a543ec816129e640b409494f51dc6044c1a54163a02e5c8487641298a163d92030cf5f00c204a40b19029242208f4c3b83611e524034285815b1d220264c6382bb043d08f611e8f291fe23d7c094867702c648448148687205a0bec0ad8061046258a477181b90076142c276805f282a3f4415b8b5b0ba240c4121910c847b3d7c094816320521a1c816867700c2186c52484030ce9058e09486772fe904a60b19019279a3d7c030812930ee3ca41b0900d02c64064118902902b6072446791c10a263a4404c9521043d04a60b190190a26058c80c823d20520d3c7af80610462017cb148128847b3d7c7f8815902c6406411895251e52072446791c10a264e1c74841cf8a263a420b1c23d1fe2058ca928f2931c23b8c7af8153007605940288231039e07248fa88cf11a647049f295232062408c2558251090e58bc02a94151d2203d47e8423d82c663847718f5f02a600ec030823103922354ab890311e66087e1b18fb082c70184b14902909123d7c0ad805100c208c4771812930ee3ca40e488d111624dfc816902909123d7c118902902b6072446a893b31fe058c06990230f1a14d2094cee300763d7c814815b0252) (ReplayFast.packedGroup 6 0x6444a96408b80ca408c02d8051011600f601e9028811701440f088bd1192013c783815101163a4404c901712560194811857b01a2126c538901881a322f4464804f1e0e05440458e910132405c247803f1182014403290230202059c026805501a208bc8bc40d19192014407c804f1e0e043c04b823902fa18148174099809e3c1c0878065204601440d28e55012e0264816817d0c0a0a0204cc06520461284028804f1e0e1abc03dc4e500f5022e028808b01ba03e2045c099009e3c1c0a888c1115222f4087805100ca408c0808167009a537c156808b1fa2098c81894f91f26093402a84a10936405c80c803f0886086c799887b0dc63ec40ef822c8117013c78381511152014403290230202059caed8fb1011640c424b8241297a03e2037d029009e3c1c0878ce12a720a92032c065009e3c1c0858f29021e148c02d8051035240b4037869f034a315c72a901709ee396404b9563112e231cc7f817d0c5e2ea2037d02d009e3c1c0858f29021e01448178605034a1f3c72a406580a206a42918f6500a201860ed98fe80b701440c8805b202e0184814848f009e3c1c794806f205e03440328d6881a30184814806f205e014433c81e080df013c7838f29021e018402d90170b22014403781a51caa025c8169029009e3c1c15288bd237208e4a96406f83520142032c0612052016c80b81fd00a1018602d901700c2127480c8443094e408c241805103223ca42c881a51caa025ca10956280c301440c88f2900b6405c2c8804f1e0e06a481681a51caa134c0308a5d205d018604b810f0c0a544a02dc59100a2013c783805b03223ca408781a9205a018433b86b50d3e408c817806f0b6e4064ac98983130a249c45f893b2ab604f42208065291a1324a97406f80a2016c0c88f29094606a481680610d3e40bc302804f1e0e1ad4811810f2ee206942648e55012e03a4680406194d2016e02880f9009e016c81790290b22014478381911e5233f40f0405b809e3c1c81481510b22014402d8e5500de034433b86a32046124c2f589652372018408340d180b63954814859100a263fc068810700a2013c7838151021e0a9445e91b90352142c8168e912cde5e72085c19100a1041e0c88f2880df016c72a8039009e3c1c81481510b2201440b3804d03223ca4087806f0bba034408084a100aa08e411780f1910622ec15240d180a206a47b240718926041a037c04f1e0e01440c88f29021e016c72a90290b220a9445e91b931fe018604b86a30d32408cab0902c80b70694028c04f1e0e3d7c0308f2900a219dc07394f680a33d7c028805b00c23ca4037902d0366395403890292422013c78380d10b3603ae282901881a303940278e271e0d01c6072804f29ee3c1a037c06f2051018602d90291ebe01840ce902d00df1a1cc7f4061833a3d7c073867700b601440278f07029a1b142858e910392233c8e081992a9a395202dc06f202e128c0308f5f01ce19dc0b5804f1e0e016c0388f2880b701bc80b84a300c205ac2fe80510d36408c349902d033239542688f5f01ce19dc2c8805a80df0144030869b20461a4c8168f5f0cee1334246804f2d7a3c1a030d8ff02d63d7c030902d0d1203c2030c5cb1ebe013c783819d1e5205342c894c3117a06cc8dc8e55012e280446584c90c06435432b40519ebe40bc02886830cfa1a04811902d181a40a2028c05131fd016e0278f07029a0724aab93bf1e52066472a40519ebe039c028816b009e3c1c817814d0392233c46888bb2372016c2c8859d203253dc09d8f29001a06740cc902d0d823954a968b45202d016e0278f0700b63d7a028c04f1e0e3d7c670805100b7039c39b4051809e33848148f5f205e013c783814d00c2228c81182a529860034794819d033240b472a915d01ca23449df8aab237213242698497016e405c81886d516b60a0a027c06f009e3d7c02d902f00a21a0c33e8681204640b4814816503290146c7f80d120524f3406890290216408c80c848700a2013c7af80e702ca01bc2fe96250956405c818803f01d651940ac81531fe23b8c0898aa5076503ae121823701d5042e068902902ca01bcb0540eb843e3fc2073c0ed01ce408a068c04f00b6173cc7f80eb0d8501be02d902f009e3d7c03790290d02034207ec0e505323952037c06f02ca013c7af805b205e034434180f1a9ae408a068d8ff00df013c7af806f1dc6054c02d80d10d8616e480c90230cee1644243804f1ebe016c81786b711ae233c26489352b2a556c80b8441291901be068805b009e01bc36140d1809e016c06880eb8d7e151406940d18b2237d42dc85f30d4e40642bc80d1009e3d7c6fa85791dc6054c0b286a7205a039c33b81c902fe070c46788d111aa3a4407e8935238222c453980cf00aa3dcc245800d202e40c409691bf0a9647d2073c0eb01ca037c7e88e551d2214ec14640d1809e06f2030c0ed09262aaa027c0d103223ca40309029009e408c249805b205e19fc0d481a5205a3954268958881a3076c03090291dc6055c02790230926016c817867f01e21644c6e896523720344794819306b2065c72a8e912b3640b2068d0291dc616448118493205e19fc08598a32395013e08f8f2902aa06a4771810b00c240a40ab81ad1caa040406886a5085a0d8c17b9031000e3ec424184a101ce090402797211121))) (q (ReplayFast.packedGroup 6 0x50da050c41b00c210b40ed842708664ca48829459035206443f194ef14921352045c2fd1855018e19592511f1901860b0842701fe10b420d806100c63b547e0932728ee09341e8805501160c4c04cc711285d022e0b080ff084e10b40318fc1049a015424181db1daa51dcc42841b264e0f440d481a5065e01840458433059a017c04c95f719e239948028e1d21123aa401c82430af20374a26907e8133106c031842d084e4c9c1e882cf059a3f040f3816101fe09340ed8ed50352098c86f817a80c701842198427017501860b0809105fa076c0458427085a106c21980611daa3f0418e93270406441ca3b829505160a5c1ba81a901ce6214a178cf11c3a06ea030c30b05fa01840508433084e016c0458099085a106c175806301d603a405f98410c7a0f1c5cb40e98866109c02d842d08363fd40748b9101e318f45c140e986765284772406384fa018c06380e901d72e4c5d383c7180103a603180bf30821dbc1e387f9003e299c89c89e313b62e6437e89a5212e5e445ca96d1186e462432e8b9a80c73fd48228f2b035206b47728e571f220cec4cc88b5113a018a050c1db02c210cc213805b01160264216841b0322065c99480a105fa024407480d1a08a034406040e9823663cc07483511d5d03a60cb819301ce0d4467840e78ed201d4164929681a33bb419d900481832e4c05fcb7f07ea2d9a05dc05b0116026461540a18866109c02d808b013206449948c2a8133058421380ff085a106c1958d4724a258e419298f324ea0dd41238dff2eae1c44116408b8866109c86a40899dca3fd47cb90271e5501ee2138433266246047cc40719fea410c40e904880df1f641d4406d88064232034c0c905424d94b8384a10121019640283f51a7a5ca2028d7f710ed013e0a682f2807b14343f24015809e3c1c01e8ee3029604240289029002a016c7af80e701fa08c467088a32969016e0289029009e3c1c02d8ce10b3640640e780512052013c783805b0b36406467080690029016e00a80512052013c783803d1dc6052c29593c5205a5c840cb81ad1e52395407480dd20463a4435784a100f500560289029009e3c1c01e8ee30212019400a8e9100da48447b2805b0ba206b472a90b9054901b600a8e9100a240a40278f07007a3b8c036806f079a4062037c01500ca19dc0289029009e3c1c01e8ee30a0a40bc67086810cf23d7c816810101764f12036c06500a240a401e8ee3009e3c1c2ea85dd278900560328051205201b4817867f204600542448128802b0144814806500da40bc33f902301ee19e481686811ebe013c6708f07007a3b8c0a5803b009a0054b9084e5279201bcab38441110655f480c401580a240a4032806d205e19fc81180f70d023d7c0278ce11e0e00f47718109029600ec0268507203200547b9901700de03c200ac04f1e0e00f4771810902960052037c4a1011501b6028902900e2019402885132032142c81192111eca065c07980512052013c783859b007a3b8c0a5803b1e5206b472a806d00de12948188ad7011207da037c06d00ca0144814803d1dc6013c783808b0212052c01d804d012e224403784411485022e11781f702da0152037c03b2c06560a036c051009e3c1c01e8ee30296405cb9084cf00d901960289029009e3c1c01e8ee30132406403288bf27bd019601e8ee3009e3c1c0a588d3129201940e48f5e80cb014481480992032122401e8ee300ca022c2be902d009e3c1c084806f20461abcb2d406f80a240a401e8ee300ca022c2be902d017e0144814803d1dc60194045857d205a013c783806f0d325972037c0512052026480c8489007a01940459721009e3c1c7718109029600ec026902f00de1e747488535054a2dcc46086ff22f240c43d381f681330144814803d1dc60194045857d205a5c84ab384c909ca408c2499411009e3c1c01e8ee3117e2712045c04f1e0e00f49e28ee280cb013c783803d1dc60194a6c4089848208f2032c0512052174c5f480512052013c783859b203200f477197210afa6044ab3405180a201947af80e70cee013c783803d1dc6052cbe4406583b60146028805b809e3c1c01e94d91dc50146028804f1e0e00f4771805b0946127425590172032160c81694db2062408c0278f07007a3b8c0a5803b118222ec467806514ca03041208ff11fa210b48d38f5e80cb03b407480891ebd016ea8b805120463d7c076805a80a3013c783803d1dc6052c0288f2900ca022c0e281b909da02847428e908117129ca8b8f5e80cb014401e81bd02de535a028c051032e01440c98e5500ca172c2c8804f1e0e00f47718109029640b404584c9027a22f48dc95991d22142ca42979e80a3172c2c8803d1dc6013c7838f5f278a02640288e55034213a48168583202d01460278f07007a3b8c08480508133172c2c8804f1e0e00f47718109029604f445d88cf1ebe019404c98a51ca902660d0808bb22a40b2032d225094e18040b78f5f257a387c61181a11caa039402dc04f1e0e00f41488ee280a352d445d88cf314900f60288107009e3c1c087808b00b600f480b405b80ca408c02d8051009e3c1c04c9029054a4f740758ce081331ad462b403d80a2069472a8097035240b4045804f1e0e043c032902300b6026444b88c702fa1814817803d00ca408c0278f0727ba03aa04cc04f1e0e) (q (ReplayFast.packedGroup 6 0x2ff45d195b313b6425c9a28bd32196278c4d2874b14ae2de418b83c70ede2d840f08401025e2fc4363880b199908265fe8209079657045b0422f835a2ff2104c3d5002901a61f18649106612ec1048ed718aa5db40344221897e00da0efc38f03bd087e34980d2843b0e3c18e881908025a5210dc1db06ad086614a93988417076c9bc42058ed203241f381bf03a6016c0eb80690b023f1c27e84a104160152100c26b064e08120fec81b2d3907ee18b87f5138106068cb81810ad605d4262899324f1041e5fb8b8f16c21d2c08341cf895612a40fd41c5ac524ca20cdc295049a13749cc83dd29221ebc274908a82ab16bc428410db09a07ea062c78d03f5010e0cd8154804f09b41f58027021a010c06281cf18f231ccc7f81c5035a2acc4f788050c5e157cbcc41cf898e0314013810d31fe07140d694ab0c5a07f465e8ba90ede073a0fec1ad0fea009cc7f81c5021a197440284b103fa32fcc1a808b09e60cd473b40c5835a071440298ff021a05fc01380c483c3097cbc283b0818b07143fe92a117520f6c5e14027a6da18b4c7f81c5021a197402181ad018a009c0f08b972aaa2e0c7c38b5483c31d64438840123b628bc182809908764194110410d8b2a1ff48c0810d26962f72086c10d0ffa4d2c9508bac821b0714c7f81ad20a61d342948ec510aa4d2c1014043b1fe071442a81ad105e0f94884934b00860434428855b03c22ef4100874d0a52414c76282038bd22f6a100d1091759078655989ed228e5df45d4983503ed04360e281ad2696442442a810d186a414c1ed8bbc80874d2c1f2838f264e049c88497a5035a0714c7f8805008607840bf8bc283c35e945ee4043997e32f4c1a863b00860784664988519a107f61ed81c483ef18bc0f04043900a197c7aa894f12ae425c4ac89d510ae010c86791bb0ed6206494141e18fe6201432e808b0abe13cc18a928706fe43ec4a796a4839f60d43fa8805105219742af9339039e36e20efc4010131073e3e987d52095071610e820125a207142c281ad0ebe4d2c3f481cf0a52077c61683f11871077e9688bc9038a08043af87e90a5206b42c292d1043a4d2c0e781f703be0fc465341df835a16140e292d103ee080410e934b0ebe1fa40ef831703c1077e29481cf03be132466b81fd12de4cb48a68659293e4bc4b3f970083c31d7c93481ad0b0a071496887e907d60804294934b043a073c0ef94ab0c5a07dc41683c5001e078440c87fd0ebe179c3c186f50dfa459c9d88d3122ae318a100d2d117f621c44d341f7af4a4b445fd83e5265207144cd98ff0a5206b4099821d07ca4b442c2882f0ebe4d2c0e781df03ee34fc0fe8bbd1a621fcc1c7943f1032214c2ba8957005e2754b7c822883fb14a443283f11a1507de0d68585038a4b444cd98ff0a524d2c10e81cf03be0f94a55862d0ebe07dc40b98ff07ca4b440d68bbd0fe660d41c788530bd245520fbc1ad0b0a0714968899b31fe4d2c10e81cf1792078629483f083bf34841f88d4c839f14a43a686c70dfe1db47629487198a30b45de89b3105a097cc2a41c5a5a2131c5dc41c18cbe2f4a0d6d34b035906eec42873e835b2f7c0d684c7176906b64d3887117ee06b443983db17d106b64d3886b17fd009e32e802683530e641cb805480d70b9443a806a834b20d42808279006d0656129891883231b8436098fe82ff157c32e862f250e272c4a787f3306a13cc8dd808b0b12090c18b831b282d05f6363877310163df44d5416fa8b6199c0b7417b93c227bc945416f898220cc3238761291e4874a1a8ae50a7613ecb1e80a30246118ca1284eb223e09c4a68416d929e254c84b89e12515059e193826682bb206c9ba837682af0b7c9ff82e0810f09a41538735010d05560ce808282a302a4b729833006d05363ad84f8800305440a6816b00f2128c187855706224be4185805b0b96055421487a30f5a14648be96452f2612fc2d985ab285a130c000845482ab05ac187855700f212ac18892f9196505460b5807909560c3c2ab944902a205ac0d9807909465c3a0a8c14d0b9606744fd414d82d601e4255830f0aae0c4497c88751965052e20197ae80a7014c7b198811ecd04f65f38bfa825b4374600412981a61b12071ce8f01c6406a08fc02b0062206c75d411990ee0052085c0410d81041e12f86de82031a9c35780d281ff58a499d81b881fb1a6434b8669008103e679786c531fd03de3be909081e71fec2f040e9905a52a200bc237002d039e419827280f7145403d40dd8fce09ba068c14b144902ee2b983bc81430ca4018811b19c5026621b805b0871022e4158f3a811344047cd407b81ea51aa008c4910021018e0dc938503850186182809880b710cc98680a100c2567c20d842d084e018c219805b00f60bf42cc407b8176076cc7f808b01420184acf80ff03a6015420d842d084e018c12c843300b60bac03d8c2b0616037404480e7035a032410080d081cf018c0638c2b038201cc31680eb017e61043b783c70ff2299c89c8b990dfa206cbaf8a2c81bb01541b98259285e0a5c38786d9093234da05dc08b01420184acf80ff03a6015420d842d084e018c1b982590866016c0ed8193032e213c61582fd01a25e7c81b818500d2079c073408b8142074c20d842d084e0184acf806306e6114412c843300b6414409b81190116) (ReplayFast.packedGroup 6 0x1742188279006e1d1413b92ad2a0e146c27a96730385017613c80370e8a541c28d805d045105866a38183081205841ca928082c3351c1ea8183081210d40b09280841b175c0348d22840f19743198a9682671d8499483911f8204cc103820d07c212f427541cd8f020da20d5cc35049100ce0ed83f8805700cc0158145195d02ce3c6865905ea63fc0598635049e18cc5e480690bbe62449ea40b38cb24464c7f834f17c602cc0d584230b9e0eb45ed81cd0dc218b4c489878839b0f9c25381cd040a1d0c0df4423b1fe3cdc57481cd854a148c1f3876f069e1d2cc7f853f0a722ef4c0389e3134a1e5c17582f7087d06ae5ac80b322320d3c0d580150792351c5cd41ab97c61dbc1a798ff0cb20f0c1f1800b170e2ba4291913704061bfcc3c40b38cb244645f1876f069e016c003843916b20bb45b89165173627a41e483f3002a108c00581ab1036059c08f80b3006e04140e64439a232016c1a7874b17c60f9c00a95c108360f6c5de87f72dde461c10143bb864a0eea21bc65902630e3409844338c4e0c2c8fd417182d6155a096c4ab02e20152010c50b0041009e013812c8233009c08c4051804e0142031c02700c510b601390ea884f009c65a441b804e323a20bc02718550ffe013866e87e3009cc2043ef804e40fa1f5c0270c410c86013832087d3009c3f043e5804e27d21edc0272f3d0f4e01391ec879b009c9c643c5804e40da1dec02731d50ee601393848767009cb7b43a9804e23621d2c02731d90e8e0138c168733009cbb24397804e312a1c5c02719e10e260139208870f009c9034377804e292a1b8c027148d0da6013887686c7009c5ea4361804e2dea1aec02718890d5e0138c7a869f009c5f0434d804e32c21a5c0271a550d160138bc68653009c5d24327804e2fca17dc02718d50be60138bf885e7009c63742df804e357a167c0271a050b260138c468577009c6a942b7804e32da15ac02717210aae0138c9c854f009c65242a5804e195a14cc027176d0a3e0138c88851b009c6024283804e2d8a140c027188509ce0138c9281d7009c075426f853e63fa136ce4f1e4a3a344ad8f0484d73dc430d829e84cf445c0dc420f841e3c5a12bc3272d8d024e260809284a71afc2ab86c083b3399c0ec8eaa84a31924bbd411d823a4cfa127c0271801092e40390be849319d47c04245a086411c3408f68848320c48b795d30a7a47f456787bf0622100c24f81a9013108fe47a914c847b20a484b92cb112508e6c1a862f2f8108de32d860e804f4c9401342318abe1594646421f9e063d4ca7b8f22841340147ff84d11c99078680190050afa3b620e5c76f22da1e4a0d6c6fd0dfe4f8c5c54179871a2fba083c699043d02f632c83f3078101a60838ba300d24bbc5ef4069820e2e8c0d68bfd03961d2c0bc883b13b6456405e8bff00d22fa432e913b02ea351a083c1ad17fa072c3a581791076276c84b806917d202f45ff8a6717a6041cc3c91890e2e2fc40c0d15716f1041e05e8bff0f1a06b45fe81cb02f201a45f48a6717a662145c783c702320f9cb9f810682f306b45fe806902f22fa205ec1ad17fa01a45f480bd02f318f45e240bdaea220540f0806917d206b45fe81cb17a61d2c41d89e5110e276c8ac89e112ba278c4788181174620c43488bdf246e196c2b289af176a1cbc05e93f116c20f24c1c8179108a1a3c40794b717e25cb42d0417980d22aa205ecbd300d206045d18fa703c21a445ef878715522de42b281ad17fa072c3a5883b13c2276c8ac806917d226bc392872f246e2ed425981790cb62794443895d13c6269447b88450d1a1a3c40785230a5a14bca5b8bf10b42119c23695730de61bec49b80cd29a21bf410991b927620b1405e8b61073a0f9c72841e180d22fa40d68bfd03962f4c3c3874b1076276c8ac94b317be19c40364181835a2ff40e5874b00d22fa40f0818110750786316863305622f7a0c0c3ff030255745e9418193b645640d68bfd00d22fa46a3817503161bdc5ef406980d206044398bfc8303072c104974f174606041f981e1171e0f8c1c78fc128be5f9c0f98b6105d61e520f0cbc528ba20dc1048bff03965d3c5d1973317a6157482f8829078e0784ad98317001e4b6a0c0d45d17fe1dbc3a5878d03960824ba78ba313d22d8403486a9178a517c5c783c70fae0c5c93f91d917a6200c32c818084132f145ef945d17fe08243c681cb30ba276c84b934517a6278403481db0e961aa43b788290cee157c31b866910360e345f886c71016453c4e083f302a22e8c18b8a5f074a2e3c5bc83e3015a0e3cadb878b1bd63d6c7e08f2703323fbcbf08623074638cc36783e91c4a15ba0a8c3d51f2a4cbc6a3912106561d1413c818302a200dc23c8520841308245b083cb07922e3c13b8ba284130f0c3c681cb00d251740ed874b0d522ffc5e2855f2e5618dc5e9883b13c62784334939b1286254c5da84b12ca660120e5c7f7178901a6034820904ee2e3a034d45d17fe08245c783ef17fa1e345d18bc503b60f8c00a83c916c201a45ef972b17a619a417a85f30bea024462a4069974608245c783ef17fa0f8c00a83c916c2076c5e286770c9201a45da86411efe072c4698909070e0e3c8024209835a2ff41048ba3078e00540f0cbfd17460cbc3c681e117be19241f396ad020d0786a2e8bff07ce))))) (q (q (q (ReplayFast.packedGroup 6 0x108402d8f37016606d40a18172816710a402d8ae90166026c79b846b0a72211a059c42900b6103c1228ae91e6e00742358421075a098c1ea81a3018e02cc8928196875b563c00ec46b08521084207805b003a3cdc574849300f2050c0ae401d861e0c4418284290842103c00e8165075a28b200ec55725f2584c00e44938a9a211a247c1031db9121e3b38bfa880b63fc5e4863d049d088606b8220849f008412741c982b6072429b88d484ab00cc076c7f101ce18e491789db22b2076c7bf86770a8a1b0483a86590cd203b48da8aad245a487caab85691e2a538cb148eec835f06bc020403390ea2ffc0198bd301ce5cac5e2403390ea151401981db0cd21b020eac3c91de1058670d81611c29039e0ee840501fa039cbc38bbd1796161c92d40fdaf0e0d3a073c0fd0532039c1a740fdaf0e2eb4a2e976917c6123c5e58405100a153c3f8916f0dfa129407e81d52eb61b1432c85cf103e272c84b918928962f6a0ead1fd22de09540ea40fd81fa01043558bbd090e2b3a247c6510e75121e2e98e1688970f0c1e4837b1729039e3ad80e6880b5e1c5ef43cd845e093c14182b5100a1c5211bd0bf068901b632c9789004d00861178403102a5174c7f974d05f20dc41bb87872aba21a49648363069e1964404820d00421bf41e987050e0634dc2338345079a4e542cf87f312b2263c4e587ab0d190086117974d05f25174c7f8403102a21a41a7955d06c6083440492c90cb200844d2823706c24ec4141945f056a1fd48c589d5079a2112010c02128ba63fa010c40500420ca4ba6878713a6257c4aa8917046e0d8440a806d080621a432c8673069e0d8c1178565041a20242d181391e860d141e682b52cca62c47aa4405ae9a0be420287870a5e26444ba895f07e655741b1822f102a01b4106880910d219641a79173068a0f3498394b70d1d0086ba6823700411016a288405069e26441a29227045d101633b8991080a1a341179835068910163168403233108deba682f9046e0a64b4090d710de63fc117979b06c62194338834e846f5fe411b979b06c508de11b834f080a1f8cbd84405846e4b0c1a7429bad9e0c9a11bc22f0c0616443c4974d05f220c4202848700da2054194823710023b4cadb838f043a4444a79844b011a0a6a11bc80931fe0d142e8860307b6159441582b5115608dcc058326890f1e3402e415587f6351c0ba815513b64564b70865902a10b360ed88752eb905566a3818707aa0fec1958183006e05d4c0295c10c6e1fdc97b8b5308c212fa044d88510aa065c40287f101120e3c1f1815506d263fc1ed8099040e2a5c1f9993304050556c4283e302aa18b409983bc82ab1d2c3b787f1100a5b744f189e113b626944c4909710ae44bc32c83f3090e148c33b832f10360e3c0ed95b7263e5fbcbf3810d0f020b342e78155287235c4411856f1b69121e3a5876f2fd61e5a044c197100a1b945d0988517ba2f0c42a92850ece0e345f786590abe1fc4400881b1052076c1f180ad090e4c4c24780890926182424c8bb32e961d444f1817d13c1126657285ad07b1124e5ee8bc30c6e2e84793980507922ecc1608b5e891f2f0c5ee8175033206740589805176614ecade4487832e20143728ba1310a2f745e192850ece02b439a848702ea06640ce98052cf62eca243c3e30c6e21540448deb1b2e0e841ce8e8681130f8c1c881db063a07340698c550be602440444411900a207c4e590970926453a0cac1970b9e0be41a287f3103606541b0848f056a0c742438399064e1044249d26507e6084c98f448f832a0d840cb83450fe60ca440285f50be6173c18b877b07320c9c40f86c7139a593cb99834e890f173c9f198010dfa0fcc2084195832e0d143f982f90652173c1fa8411071a0f4a083cb771742184c5c6408987c617cc2fa809b100206546d78557273206fc0839659011112165e8865b17b911ce3ee974688df30541f08b8e88db25e44f3865488d7130451a44638a865f3a0ddc833072206ea22fc83f10821f14944445d83160a920a9cf7b20e203b479781a3036a06dc6408eeb1cc2054c44c84c92ace47aa22cc23530610b3607a82cd048e04c4a76445585ca353a227c3e30ca204ca224c2f916be2f0c6548ba0888718f43fb816d0b1111063e392dc887318dc9664023900e008a211c5d32cca1574a27858a88133d54a27966483971d2c41388070dfe1db43fa9175302a64cc89381cb1692104420489ef04661a1407783830662164c7504409904e1bfc3fa917532662d2420889ef0aee0cc498e4081933a2694b6189dd04260bac04043e1963627b41e3938f231e42821c9cf531d163934ab58e2086fb19a40a8429d902a56aa13cc26107ea1ddc42c42498f020102116d147110a19520cbc06917ed0586355804080bb3e54010c409064a4ab4418930b07aa2a1c6a3912100da0cac3a28279030600dc010805d085e57e414e8a092b5e53ccad68247252a08b2010ca8704f2351c0c1840930de0f5419580370e724484036827710625344b7f925d010a59cc03184610041017654382791a8e060c204986f07aa0cac01b912100da4bbc0b08197033a068421a8393072a0174a7995ad0972018a02ec40906564484192881506fa338c02e82a482c305849858325150e0f5489084090656351c0c1881506fa338c14e8393072a) (q (ReplayFast.packedGroup 6 0x3b5479180b51db1004600b8415083a016c7a9819f001239340358e8b01be071c46791c111aa234c803801131fe04d433e8fff200a1c8c276830f2041004620a841d02ca016c7a9806b1d16037c0cf80b3022203e432880c30416094cad18263048e3fec8048faf007e0042088c16501f6107420a805b060e0a54048914b1f1e073c7fe850f201103e607d80cb0173287479140b382ca016c18584d92eba5f8cb3b4017882a10740048e4d1bb2016c7a99003002e401c34098ff05ea1b0c92283dc802f105420e805b1ea6067c0048e4d00d63a2c06f81c711a222c446788e3126a103c05983fb1e463d4c00a836b1f5e005c0d98ed9264e02d60928417052a3e3a00bc1bd01f2057c089962904c656b42c89009002e3ff2059c41d082a016c7a980091c9a01ac74580df081e00540cc81a11db20784591834107f63e3c14a83a880d70b44a6840098012105420e805b1ea6067c0728dd9081e005488588d1237205cc13e806b1e060fec1b78417262602b41c894f30af202ca035c41d082a103c00a805b1ea603940cf910b11a246e40b982851f1e093446788bb001219dc05a8403052204ec6fc93fb1db200342c88f230172010c0ce81710411002620a841d00b63d4c0cf80e5016a103c00a83f303a2233c46888bb237205cc13e82851f1e09340048f0331fe10041fd821f027606440d18417033a0034088839101721124104855500f1002620e8415081e005402d8f5301ca067c0e888d1237205cc1428f8f04fa02d46ec83fb0356068cc7f8415083a3764089815f06ce103c00a805b1ea603940b982851f1e093405a81b1037e099c00480d300d656bc93741b1ac5237640af819d04a616ec0b141a3a64e0fa4b0781a3037106ae0b281f5264e0fa4b0782670347070c3248eae833f37640ad96792ad607d4801419184fa107420a805b0f1a64741c94173a99202dc791809531a63a2a0b5c24d0431054e04c800b087902fe3c6836881535db484540859fbe105a029d5ef29a210ec21a837f24ba0214b7280a92fbe1304b3981c30c92073495e98ff0efa60ec14f805308ce105c07582a123ee57d41f880bf03d25c5437e83c70ff20e9c8548b691746332c3ba9456827f1e340e64135a00e1a0c7a9411d974e2e4c5b287f903a9015e02b8305072d031e9a389ed214e20141e1891b2c2e0eac393825f2b62031c18583050519031e1f3828080af0f8c1a6400b827e04d41ea80c700ae0c1400586590786047417d83e30ae22e3a08ec3050616196408e8c0307c60fd4237411d860a1964214966d07c62e3c85289db212e462408e8c66827f031c402813507aa015c182830b003a002c32c842907860f8c1d989c706c22d341f087532b621dcc08e90a8826b0f54063805700160f0c32c830b060a2da43bb8b51174630bc19440c787aa0f8c00e8ba700ae0c2c00e8b650016007402b8305049e103c09f8b93084e0c3c2108bff179260d409a85b50b62031a09fc00b003a015c18598ff049e109c32c84290842016c17583c30b9634fc7bd900302b204fc5c78c0f15462a7c64f8c950ea61e54404863d08ae08ec96c82d4827f10a42e5830b003a109c413800b07860c5c09a8c33185a047419b855d274e310209ac317084210a4801805b05d61e540ea833d02ea3bac0d8977f12390476386877910322964a2540c7ae2628b202bc057032d025e4ed909713c626941da97db0dfa4f8c5b7405780160f8c1ea83e7003a19641758057049e0a0c19482f90e9e0f34860836113e226944ee829b0769015e00583d507ce0074c7f865905d60f0c3f88057012e2fec5b28ba70e96617412f89e313c223c44c48289018e1dc45be93e322ae1bf48c58bd6818f1fc4c2e89e3134a23dc6be97910dfa55449f18731004a2df204bc3c305d6002c32c801d07ce015c3f8880514c6002c1f183d531fe10a4210840f00b60f0c0838301060604d484785bf22961414691815280af1fc402b8bef17f62d7c403877328fd015e6b2874b108656c45fa401d88524c32005c429081e219c214842100b6002cc7f801d00ae091479b8ae9036a06dc56e8c1915523dec79a8e17012e1e941af8ea480af068c2e58f36803b002c00e98ff0852016c02b93b31066031cbc487dd0fc6552408e848f011a2ba4b0d8558818f63fc005801d0852016c063405780160074c7f842900b6015c063d519018d015e21496291dde1084803840f1e72409c1f383e31f420934b0781eb006220648838197267e023489a9124803b103c214805b001610841b98247003a3bec7a98f810356053c2608057033e1fbc7208e7b2a9a229c45f94db027e3b042cb83ff1ef5015e315861f2b71007620784210852016cc7f83ad003a015c79b8ae902e606dc0cb8263123a1a04892405780b6103c210842931fe0eb400e83730016015c0c881031c3e5b9c10283e3186a083a02bc05b081e108421498ff075a0074ab58373048e002c1f383e3036e3d34a4f9623038e233c45d80570206387c18984c92c360ab461a81d880af56fc22385ff0d063c5a00ec373048e015c0b581b500390ffe0ce817103210eb6214805b31fe0914063420fa93e5c6c10742458016172a063c1a31e6d02ce9f59006814f1df42a180a715d1007679b85570dc1002ec7f80b3003a002c5fb846b090e0ffc5e182f917ba4bf45fd40b38852) (ReplayFast.packedGroup 6 0x100c1f98143007203ec14a816b00aa105c009871124c2621400b832705320d3c1418121065100e6006814306de0fec200836b081e107400a840307e6016c1758039082e03ac1858091007600fc01e8196807f280c1e38a0a807b201401e8b8d13fe2dfc5b3874b042a449c5c586fd08ee1be201ec3c7140e2e840e58b9f08ee1c3c37c403b856a0ca4117836105f22014130913113da429c919817504cd00e6201840f083a00541fd945f002610549938127310a0cbc0068143080200441b5824d00120fcc02d82eb002e0a0c1b88377065208bc1b0834f068a20143bb855f0fe634b44f889ef11ee26944a99129058608d40668f0f00720c4c17c810327621bf440e83d30b12162c97483bd08a613fa01cc05b00f200042418fa8802f621404480790e22005c5a88b55169a2d645b08b5d1a725c8c4f683a11ab1005e1e4875319822e6c5cf91d7172d004e5b281f1049d003600b801100260a5413e805b083a00247d680391e1e00347208c3f1cf5003614a827d05b6233c00682e71c5100e60088013052e0a5420e80390076039452d8d6d007900ee20e801100260a5402d80391bae0a2c14b8dbd2a2a3dd201cd8d3002e0044009829504fa002420e805b0072390478d810f299246bc8e84039807252dc71c403985b6003646891b9119e22ec05b800d23a1005e0088013052a09f402d841d00123eb477d8e3701ca071c46891b9016e532c04a8ef331a639c2009c41d002e36342008011049a004c01c8e708027107402d80171df6004c71b80091f5a388200bc4010022103c00b803b00ce00fca4f942f06da4ca4a5b841d100200441268403081e016c6fc85910722010c08183130d76344a021d44b28c617f409498ff0086320201fc009007608d41218067002e10040098011083a3f1472395df1f7600fc74182db012a23448dc95630daa3eda01fc41d001200ec11a840104863f146e28011049a03d418987a901ed00ee00b840100b610740048fad00220934207801500760c4c06d82db11a6242401f83848077005c200801300b610740048fad00763c3c02391770709011e207841d002a00fe1fd83a880770c440088009083a634c01d8385065e53acb07403b920a242445d88d30bfe442c71c40178802004c02d841d00123eb4008824d1b7a005c01cc0f506261d5c07b401780b6107472080391b7a0044004840f082a3c3c00b803b048608d47c18f4503ce527c1b68ec306b64c9c08b869c8077016c20e8e4100723c3c00b8f751cf6025402680110012103c00a8d351d8200ec7c18047091a00fa023c039111646e4ab1803f8daa3daa01dc05b083a3dd47208e7b012a3c3c01c80110012105437e84951a0e4454a7f889b249a0cbcacc95630002583c2648f6b28c63d7200bc04d00220934004840f083a005420a805b0206577c1898f83048634d476080011ef6493424b911480271004008816b00d61074009805b0012103c00a80171ce2363406f803f289650bc77f8235007660c4197833b151a3acc000924531fd00ee786805b00921a240008f151d66068419d96df282d005e008816b0026002420e80170146066401d95df007e568c3ed83328077016c7d68d8905220b6c16b8e6a802f05ac01d803f1b1252dc00b829100023ada00bcd89296e3cc40b5878d00b6005c1978f3519022a3426481c8807f577c0cd403b9aea21246cd40179b12512ca5b942f1e3e320422c401380b610740048fad00223bec200816b00d600ec73d801703323c6c087800923a22304008841d082a016c0099553249a1b54aef8f6b201e3dd200bc01102d60024207841d002a016c00b403b80b610740088009081e00540b5806b0002005e7608109227a004e12182351f063d14386942e80231074008840f002a0fec7e08416802309f4004840f083a005402d801700223bec7a0814f067208ec1c28905120e22ec46e81f900264742008c0170022634c185827d0012103c20e80150806016c0ac803b022a3b7c0cc81372cc65a140399623033a023401f81d111a2234c8dc8909008e0ce4a7840479cfa6354722403f8cee3cdc797808327ee141440d80dd0b9100ee00b801131a609f4004840f083a00540ac803b067208ec1c28905120e22ec46e81f90026505c8e88eb280773bf473e8ec701be0a4200bc41d0022634c02f827d0012103c00a841500b63b7c1b594a1195a005c0ac803f1cfa3b1c06f803b06761d04a7f98310906177404881651f3d00fe19c8385120e22c446e803e802f3d047a28ec1104a43cc9b840119dbe0c2417e827d0012103c20e801500b6005c00894d101b202ac3b182a8802f52841b5801702b2011c6568385120e22c446e803f1d8e3e4478e403f83f24dc400994dd1d91005e7608f1b204e3d02008c011067208ec00b8efb1e36053c0879836802f08ec0ac8385120e23740ff40119e823bf473e88491e39002620a841d0012393402d8f53081e00540cf806b1d16037c0e388cf11a2470445880111e06005c14a8f8f011e3b640cc80b8802f105420e80111e06016c7a9819f001239340358e8b01be071c46888b1119e470407d840f002a287479181990342032c76c900500fa034404783a91ff63e3c1fe86d522de05aa008c415083a016c7a9819f001239340358e8b01be071c46888b11bb2103c00a801700225404a9283fb03ea))) (q (ReplayFast.packedGroup 6 0x5c8b7401d809a00343ad830506220074005854f0416194425e80d90eb61df4bbb98710e1a273a00ec015001a0c44004805b0786026400e854f0ca21b14a3c82b8803b00241e180990022003402d98ff0b9619ac326867515d20e5435d4011801a0c2c004805b30c6007401e98ff0b9621b4703886d053a090420b400d80220024023800d065620d401c803531fe0c2c182831100b64b8c01d807b0f461eb4a1681bf0306069423c869c807700340048011006a0a9433683c08023011c00680350022215402d92ef00bd00be2ae8442801b00e401a98ff00222154023830b060a0c44004805b001a032caf7802f0772018c3358001014a3dc41f7881b10023f7cc4280b1061900be182800d2bde00e401a98ff008e0c2c02d802f24ee0004573402f93a20a92006c039006a63fc008804706160c14004805b001a00bc0208e5a805f00d4023800900b60034c7f8039067e0c2c18283110f461eb4ae3942d037e06e41528001053e105c0dd8084801b00e401a98ff008e0c2c188805b001a0a941c5877d24ee01ec01d81bf00021eb401f400d807200d4008804706160c1418783110012016c3018833008610bc3d187b30f5a571ca168063037e365400086190c2e1d1c0b195d9010a012c1368fdf04b20dcc09b966103da023401795971cda00347b04043807200d4c7f8011008e0c2c182800900b601040d3866d0b9500e601c854300f1010695f83ef002900e602387b70012016ca4a803531fe0c440468433054a20cc035807e806b002443a804700e10046023800900e65d3400882a50072011c182805b05e6318c6298c590cd62ab432c8048802300d401c8305008e0c2cba692ef05e6301c5b483c9002100d602086590cca00d2020c009060a15ac023830f0622016c02b920101b2020c02190aa807300e403380408107206c66c8a2d0b9a11f46574067808e019cc7f88330cb20c14188800900b61df403f87b70f5a03dc2e0407f8132029c17b406780b62582020c0390cb2052c023800900b6012402f887501325dcc020802680bf0a943354049808e012402bc30f00b621d426c810d00ae0b92024c04706160c14188805b31fe0a9403f92770f6e1eb419f8ae701ee000201cc04900ce00e421787b70f461ecc3d6803500b6011c18582a524ee002401e98ff060a0c3c188803b00024cb47b8805f008628b202fc1bf285a20d4009403f890250b201ad0ab00721eb441987a3001200f4c7f83eb008e0c2c0c580350e8e3e9430e8013205500d60c4818b00721eb418587b30f6e10bcc7f8009007a011c182805b064609ecc2383a3006a09aca4686dc807363fc004803d008e0c2c02d807f010600fc01c90ab08ba0ee40098a98807f00fcc7f807f0106011c0048099007a0c2c02d8ae92422186c1dd805e807f01fc2b58833008e002404c831100b60f74047806305ee126c01f408f861e0f3a041c047001200f418580bb0026005203fc04700120264c7f831100b60a94219854300f500ee023830b00b600ea03dc05b008e0c2c93b8f2f000200ee9ce803a80cf0024024803d008e0c2c187805b10ea136402b807905ca1c44362864907f20e1c167834b05920aec16f84b10eaa0d0c4d04049808e0024024806700e721d4038d14905a5019e3be8047060a016c2e580670cd60a94216883300e21edc3d987ad2e861d1cab380a90db901c602d80470b96019c33582a531fe0c2c1888009013201c405383c103520e8a038c0470012026402d85cb00ce19ac152883331fe0c2c18883b900d6069c640839d00e2018cb3b818d174d01c63be816907d901ae023830f00b60f3c1ee806280cf63fc02383110012016c436814b013219c41528f2f0a8610ca02fc38f0745015e00491488093011c008c0150efa016c21787b710da1eb443a866b31fe172c152842d053e34fc41988fb00f600447ac40478012002c21498630092011c12781af04aa2ee2023c05b00120c141e1800b08520f54023804900ae1964128986300be1fe40d7806720be271c03580ed16d501ae5e98c5115e63182033c2551729017e194830b060a017c5e9835d05f6203438a405f862e0c141f8878d018d015e2a29863021600cc1b083290c26093a026c4d9073d012600584d90852016c3cf40478012002cc3183d507c610a4210830500b62e3c02384d9018201c43da91e2808f0f8c5c783e50012002cc3183d508520f0c1858305008e09440248231009a015c2388b9280af4a9464f92211915013631c8c82809331d46058c492cda329a023c3d507c60024005986308521e3402b82b704e60aac1ab828f0eee0fd46aa8251054d00ce019822e8087010c23a84630cda0122021c11b0efa011c03f866d0b7e5254409869d2c8a010a024c77d0a862c24b228e5f265e188a023c77d023601fca4a88130a3a2744b2c807700870cac311403f8b8a0d942e1403d90da573a01dcc09037d00e6004805b0d7a525200bc30f0622002409687b3013100467f68e512a963a3a006ce431c7a32e4765917b02b2056c7f640098806103c20e83f300b600540048011001a10041fd8017038a58a420b80eb06120c2c14a80ff037255d4046816502ea18b406998ff007200ec20d93b312e100ee069861b0c9a15645744039856a0ca41b083630662417c32f87c2802f0fec200800d00220934207841d002a) (q (ReplayFast.packedGroup 6 0x1dcc4f6914700420d3c4db948b0c5a12c403f8298810327c404095c1050501fe043807f020602c40468675139e5344c384081864e269411780dd0e9e4ec41b084070f16020207ec363045e008412780270cbe63fc1a2811901ba43f202fc363049e008402f83fb018627bc1b1822f068a26244ae96652dfa0dfc09c949c8187093c117880501860ca407e918910ae0c9c3bb89eb06c103f612783630042017e02f80268187040407e811b01860d1208dc24f045e201469683610736462408d8123064d030e080824f045e2014696836107360d8c33080c30242048e6998416824308740614101862e0ad4080811b849e08bc4028d2d06c2462410e83268203093c1b180210cc2009c32f98ff049e130411783450ba60c5c15a87cb100a34b41b0878b043a0c9c07380dd21fa10444e987e3133a42b408089b081cf01d407340fd81fa093c11788051a5a0d841b1891507621c9c12f8911050634cc061834481fb0d8c127822f100a1634065c361068a2624117824f10521fcc2ae90fd263a0a6a061c55d045e1fcc1278829064e1b1c6ae91670cbe0374c7f807501f9021e03f853081070a64c7f83891dc101b61178419084a020c141825f001e10c415a83170042093c416837f100a184c3fa8361010e27344e590a711fe26fc84b83b1068e156c0ba812700da04fc0de406d8042093c03a80b5064e46241c490ab00d9021e15a87f5049e201441086fd27c6030c03a8236810708bc15a8317049e20b4309836104d20ad43fa800f049e0dfc2178d33010e0c9c0ab87730426498c0658075010627bcc7f918526720d3a065c24f100a514c1a240638002023403a80ca803b018c00e40118f1a004208cd827003902263c6808881fb03f400e41178f1a0652000c0010039039e073801c822b0b3400e411388aa0072088c78d05e9042e3c681188007000c00e41018f1a0402025c78d0095042613f801c820f500400e4103a3fe007207fc2af003903eebfb801c81f3192c00e40f795e2007207acf6f003903b682d801c81cb154c00e40df9c5a007206ec78d07a5036e0ee801c81b351d400e40d3a62e0072068d743003903368b7801c81975edc00e40c7ae6e0072061c78d073102eeb8a801c81735d3400e40b7888a007205ad693003902ceb87801c81635c4400e40ab8f1a526a054d6370039029eafa801c814b525400e40a3a3e6007204cc9bd003902568d0801c81231c3400e408f8efe0072046c77d003902163bc801c81071d7400e407f8eb6007203dc757003901e629e801c80eb21d400e40738f7a0072038c7bb003901aec1e87651781018e000806280bb0a7402e40678c662172031c875043501863fb89e10abe202c41486c71382276c84b914f13c626944ce874b076a272411981e3042e239c49183f680bf197cba798fe80b718cc5c340578bbe07da026c7f30471012e3b18200806700cc0cb402b903600aa024c7df0bc5011e317894080871974970822d13b627b48ac83df10ad01063f886330aca202437785d7272a2a842d2868f0d1a122c0ac87d08013076c1c783e30011007600e8bc2807f1d8420f403d904e253c4a9889313c2110201dc65326c1007601e82f9003a18f43fb803b27423f3c1e38b5f28be2e3201dc03b17f600fc4028bf6807f276c84b89e112ba00ec5fd801d007a0be4bea8d2d17ba2ddc01f918917de423c9958467219e2f4201fc03b003a00f433b82f90fee196409e98850ad62e34bc483c7062e05d4778801116bd00f65d0803b17f6007433b803d05f218f4ae0827716be2e343a992e70796276c84b918917de27ac5bb8c5f17ed00f61df84868077100c40a803b10d22f7201dc603080628ec51f801d05f21fdcaae8bd1090a2fdc106922b24b2277c404831e8073157c2b18561119900d60ed8009887e002404c401db1fe0be400e86370c822f740b78bb2803b63fc17c801d30de0f545fd837b17ba2fdc327815517a100765d082f90fee209c5fb945d17f600745c683c7062e4b8408389e1006a2f44b998bdd0abe4c740bc403593120be4413829321fa5b3c5f7401d97ee0be404480ad17a2049c7aa8953089e2784ba58bb2802f0fec1be401188020f9c17e808703260c82006c3db2db9000601c801d006a0674006864d002e21d43d987a30f6e10a421780110eb60c2c182830f0012016c7ef83bb08a2571c000841704de19d49968a2c807300d400496292942057c20683d100c201e201ac00d003a193400b88750f6e10a42178011060a002402d80350372534427880c309c659f433a830d097e3cb201ac0170852003400e864d10ea63fc3d187b7085e0044182830f00120684af78039006a0cac1638187029a118401b40398236048c228837304b250da01aceaf0eb6063c03a95e1067e0c34228401d802e21d4c7f87b7085210bc008800d0eb60c14188800900b619ac25e80d9003a52145738001037a206c015818f065613aa00ec305062200343ad80170f6e12f406c801100b610a443a866b0f4610bc004801d096e4f6c39d830d30f63cb200ec00d0eb6005c3db84bd0022016c21488750cd61e8c217830b060a002461b82b11f4a07b413d81ef00de07f200bc00d00b60074c7f8017006a14f479740358012016c00e800d060a0c3c188853d02a610b48b7839521be1764bc994d12e1d005e00e800b001a) (ReplayFast.packedGroup 6 0x26245c384c106a24cac51a843517062e2c1bf824a809f201400c87f131fe21543a5810b0ede081c5318b15170e19642358b84808f264c00c402980322e040148baa807300644138bf517ae0a4c5e44027b1fe0064bdf880700f60bfa010d6eb0031007605a8b708033007401c80170031007601c824f045e2014013801d225e0fcc42b86590032206c01083f1008e045c08f804f027e455c02887dd0ada076c08683d90a8e150423282f702ce057405582210b7a553a028c78b023e206cc1785c708ea11e40a1809b00a200dc13a98b480a3026cb2b90c701aa0152027c019049e00e40238117045e2014013801d10ae19640ed8110808f00e406d80188073093c1178805004e007489783f310ae196400c881b071220cc2b59885056a42ac99584c10fea05d4193803906520fc43c5804701520004141841704be020448b8915133a2624a3886fd00f601c407d806d2e8e0d440524047849e08bc4028027003a44bc01c83f10032215c1c484c1215662142b586590042004420b9747021500e61278027045e201400e8857071202f4897401d808e00e419483fb003a013c023800100720ca4c7f80510dfa03dc543405193de2624127822f100a46ec1a2404f80720ca4117824f07f6011c4f988870a464bbc00e834f071263fc9138344808f00e4194832513de26244f8899d0032206c1178047080e27ac19396c304260dd41bf82772d621fd415a404780720ca44f889a500320d84ae0828327621bf499680dc807327b485389f1134a093c1cd8039009e011c1b083f11ef20ad4028945f0505014600c93b1047e0372023c047069e00e4127805131fe017c26f834480bf0144c7f804f13de26244f889a5045e0fcc02f832715720d12028c04f008e00e402889ec80bf009c00c8d33025e1d3c14140518032093c1cd8117069e451c1a280191fee0a643289160809f011c1a78039073627b48a3824f009e0fc41a2824f1fee137c14c806331fd013e0288001008e0d3c01c839b13da429c8a389f1133a006440d824f011e10040278081056a08741c79105263e0c9c0a182130446272437e807b00e6044c0728082809f011c1a789ef049e08bc4028d33064e1b1c0274051808e0d3c4f7824f045e2014395825f0506013ea2f82b5062e460c1a2404780720e6c4f690a70032093cc4282b5062e0ba41b08047009a0a0c12f8080809b09a407a404793da429c12780390032621415a831705d20d841cd89f1134a5cccc7f804701024b7c6998299064e0374a4340478802009c00c824f0e3e097c097828301ba4b7ca1e8298807300640ba804d053201441a2855f0c0600e40268299008e27b48a3804f0c1a018c1ed404f8072180c0268299049e196408a8388809b011c11783450fe605d44f7895313e2009c00c824f100a20a4855834f074a157c89f865902620c9c363931d02fa07ec18a8755056a07941414039808e08bc1a287f313da093c402837706e2013c04e872d04ca00e2023c22f068a1fcc0ba89f3110e27bc4c4895313da00642c8824f100a0ddc1b88729013e01e414c805f1002621418e834f2c9e05dc25986090c0e0c6443d88bd028201f4c7f90bf009a60d48dd80471b52489a03ec6690ca22b947898e19089901e600c84b121560d3a027c34502ea009c00c824f045e201403c86c7064e01f4027834f086e44fa03ec17500320a6461b86c7064e1f5411783450fe600641278805069e022c1c698fe80f327c41278829004e05d44f789ab2ce21d3414182990582017e1a28019049e08bc40282b5062e460c028cc37069d013e8558018804f006412787770ee60d848ab832680330d1412780270ee60c9c3bb836127c61bf400c817522ca0ca43908363045e20a487e91671396425c080402780320d8c127822f100a0dc40288299068a174c013805f31fe0f1432f86db042242c44f7852512ba26242fd966521fa090c027405fade60062013c34500a20a64127822f100a00841a78027227d01461b1824f045e20140108761068a017c0b798ff0cbe1b6c4f7895d1312433c87e84670dfa34dc06e8079019a0144068405f86c608bc1a285d30aba1fcc2648019049e20144148021069e009c488873d13de119c4a9895d1312168cb3290fd021e474437e848b117a34dc458892b064e5a3c234845b0b160cd403e401986c608bc01080c313e227bc4f688f7228e017c03f834f004e52c4a4585670e5e1c9439484b1096a00643f983448033093c414822f100a0ca41a78565131225741bb837113820c6c18c887d10fe0064453897d118224fc04386e31032024c37e93e32a520d841f88213057e0b1407080ce8127208440f91d10b51021e14c824f045e0c9c04390fd08fe1912043c6fd01ba000406f407f9066017c19480c313de26244ae895313e223dc1b1824f045e20141bb837100fe206404382b5063a50fc2ad83450fe6599487e837f0dfa090c9f1836107e21ddc13083af078606ec1a9840908460de412b862d0922084c1db82bf058a1964070919f29fd021e1b180c300be0ca44f690a713de093c18b82e9019501fe4f78989045e01fc06e90fd068901fe4f690a713de0ca4117807b00fe0a0c12f8081056a200405696f10689020618b83a9076101fe127883328be0ad418b82e901260d8202fd2ef06c6030c02f808113de262407e824f064e)))) (q (q (ReplayFast.packedGroup 6 0x34cc5b586131769006e0288011002a63fc00c863d008e4b7c5b6861317890056c7f80190c7a2e5a008d8ff003218f40288b9707b663fc0018047078a0c5c00c863d0ff22d54b3681d516da05d43c2803e800700541ed98ff0032011c008880b0006014420b80150c7a006c01b83170c5a1fe4026805b02ea07545aa405b816e0f1201bc3170b1a2db200dd8ff0032005431e8051172d00560288003082e004440587730d8e006402387f931fe209c41f89e313b623c44ce89a5212e46248a786db0cb20fcc00d8833098200dc022856b215605d402d8b5116d21d4c12e89ab00e2019c036846708f202bc37685272e8e2c9410982b300de0054ab38b95051210bc2658fcc80e3206c4ed9097231219644f0898913c626743b9808d2d3601a2036cb690e8e019c23386ed056601ec3b097911729019e29096e50a2d016e00c87f9062e16340ea8b4c808b2e640228b6e806f63fc0088019008e1fe40288003082e20fc4ed90972312006c26088330cb21dcc36d880b0d8e1e2c01b87470e92016c5cc8b57062e33340ea855b2f15016ec7f8019008e01440088003082e1dcc3fc883f13b6425c36d9189003600dc260865913c62674405856b00a500de26080190ff220fc4ed909723121964865825b04e209d402c817501022e6415180190ff220fc4ed909723121964260827104ea01643c5914f07e657b416580d50ad6130440d94690b9a621c1ac82f72e8e10d200dd8ff0022006402387f900a2000c20b883f13b6425c8c4914f07e619644f1899d13c2202c3b986c7008621544138b9b16b24ecc18b858d0ea6097c4e08b711356156c3c584af00a609c413a80370036145a01bc81b08ce11e437684e1006e084cb44401b8ee6202c029881b0b8657b42e6816525a6006a029c78b1036014c2e185210b9a145c0b298870036088c28440538f16119c23a86ed04261422001c01110161dcc363804300a2006402387f931fe2154413800308362e6c18b858d29322dc41f982fd04d2014c41f89e313c2276c4ce89c1212e156c8c4865927661e2c98a881b05c2035c1098223044a1bb423385c30b9a05940a2801b074d014e96f838a8007004440580510032011cc7f80030c5a18f431f8b97078e0c5c2c6804d1066130408380a916d5013600c83c710161b1c3fc874b14c6333432c953c8007004440580510032011c3fc98ff0006462454b89ed0002221491892e107860f1c2778b948007004440586c700a2011cc7f80190cb2197c2608003021242ac315874b1732156c6664003898220cc00c80470ff221540ba83e700060f1c18b883f13b6432c1d8825b021603b2001c3e7030a1964c7f84c10cbe20cc00880510032011c42a8b99199e0d445ca968b07e6016c054804d08f2014c001405b80322e5cbdf8068809b0fcc05480ed0bca206c05040118086014400c80470ff263fc42a8bdb173e20cc18b804d0cbe2f3c26090ab215e05d431681d50dd22d745ba80110151013600c98ff009a18f45e0404d80a2011c00c8b9f07c242a40218bdb0ff2215402d8b5d04d2018c406804d179e0044855406380322a5c07a405b8032011c3fc8051173e0f1cc7f883f13ca221c4f08989062e28cc51b804317b607540ba90ab17e22f3c55085d723160e0c1c0868d25b21a3a021d8ff0032011c3fc92ed0c6a01440218417045a27b48c4863300ce016c02a8bf100322014bea8bc080ab4f8c00c80550121016e00c90a900c61ba402d8b6e80c7016c5cc4043b1fe011c02880190ff24bb431a8633008620ec4ed90972312018c5d18bd317e21ba40c0406380c61bf4c7f80190c6618d4023805100ca00043fc80431076276c84b806707e627844c4905906fe38fc0e981d701f1018ec7f804700a20064319863500ca023400080630ff2010c41d89db212e019c1f9918925da029c0368c5f3056025407f850b07ce37ba036c01917462f4c5f886e91a665d62032c0550031018e00c86330ff2010c41d89db212e462497683c717322e7c02dc019018e015670780688087006431987190e3a1d443a5804300020f0c1e38b950192037c04c86d501650146ae092ef008e63fc00c83d500a22d641fd92510ea60f2c8528b7113b61ddc84b86db1796054432c8c5f17bd014602395c107aa63fc31a925100321fe4976863300aa01445b74055803218cc0aa8b6d00a31ddc00c8d4702ea42748ad88050ea62d82027cb7526562dba023c047009e4bbc5c3404f808e01445b38777009e0f0cc7f80190c6618d4ae0934d169e05d4c39404780a22d9c3bb804f31fe006442a80c1008e106cbe88b82808f0064027805110aa0304c7f83b316ce011c0788019078601540008b8f1a7227b4442923109de2e0202ac01914ce64cc5c2932b1715014602780511716048c02783c324a1014602798ff003201444f69147110a015420b826925be2e0491887c92efa1d8c8c28b8680ab013c1e198ff00320cb43a48c27170501463b9804f078663fc42a91890db618d45c28b872156494420b8269002203d2027cb8f31fe0064027800100aa2d9c3bb80510ea21d4c5c08b4f22be0f9c5bf84ef00b6019202ac04f0002201400c87f100aa20f402889e10ee626245c5805f88021e3a02ac0190ea21d4c5c092df169d01460278001100a00643f898ff107a49fc58a947d13c20fcc5c286590c6a) (q (ReplayFast.packedGroup 6 0x2d9410e8b7d0dc663fc00c863327aa4dac23689db11e610348ac81f3179226842c78bb9000200a2003c003001a293c52998ff00322e4c3fc801117ea001c5f185e90c662f242af89df003a26cc012874b003e27844ed895322b2455c99680f321322df437e87250f2644e45ff852d05de4b5ca404025801a000c5e4801900222fd400385e917c663fc4ef898d000202ecc228bfe803b00340018bc931fe2f5c2e880070cea2f8c0088bf50bd22ffc2e588091c220072003c003001a00445fa932b001a000c003800ba5de2e9a003c00d00062f5c0088bf500322e4c3fc83c7004a61744f0898900562d945ff810b017e2024005800700be0bb45be402b80320094006800317260f1c00683e7021500a604880de804b01ec006800317ae2ffc4048b93062e00641e3801117ea1e0c26088190ff263fc4138bc9080a4e842ae89e1007a26240fd859f1836003c32c847280230064006800317261b8c0148ba701d60c5c01592e113c200e40068003172600a4075801900564b844ed90cb174e0c5c0128011215605d408e83b104b603d2015c00d00061012008c003001a2ffc0128c5b002100a697780258d8e00340018be317fe201c5e4801db1fe0064319800d00062e4c41398350abe4aa44f090a508722d94ae080ea8023006400680032f7e2f22006c6910022006405c840300d21fc4c7f800d13c227944ae8989110e4f3caae86590f6227fc5c380411709006e5c28b6f043a2f3a008c02504fa0cbc00c80b9080601a43f898ff0e9601749e7955d0ce219647d3800d13c2276c4f283e712a625744c48887003a006c699802b143600445b78b99143e2f2c007826105ba18cc178802901d203243058aa91776464472880f3028d00ae01298ff003202e420180690fe201749e78671001a27844ae898913ca221caae8659065e007400d8d3307ce3e9c3a588090bae2a848c583830dfa34dc23385130a0a4e542d38b711736106c16e8e8f01c655da012c32f003202e420180690fe263fc3a5805d082e20f44f189e113ca23c447b89a512ba2624443930d279e55743388659003a006c015802523161bf469b873108ce084c9ca8b7116b209743b882ed1b065e44c504025b1fe006405c840300d21fc43a5883d13c6269498689e112ba26244f288872aba4f3c3388659003a006c01588f711e2286c5ab8b6f143e2f2c9d8825d0ee20bb46c1863305e21bf4aa880250e6100ae201955d279e1e1c40a8831211e356c115851308f610bc2058a5506ea012413a9038803b00643f88ab90dfe462c5dd401b80322f3c519804117b5004600c8b99078e2e12001c01100066214c7f8019003a00ac570801b10aa0f8ca2f8b570792042a015c01b0006006401583c928be2d52015c01100566214001402bb1fe00745dd876f00321d2c32f95b100d1007600d8011000663fc00c9885003a00ac5e28b5517761fc43a9966d07922c545b68773005f08745e0402bb1fe000c008801b310a0074554905f003200ac1e183c926522d5c093865f005d00ae00e98ff00060044c4280192742276c84b802b0e321d4c36d8b56805763fc00c93a113c226244a9863d00060044c42832f1552417c400802b038242fc8dd824300f60bfc5f28563282d00aec7f801927422794443863d0fee000c00898851552417c1c7800126021a3c1f997f0803b517c001401b8022000c19798ff0032006c5cb98850fee18f45cc880d0cbe17442ae817b02da16245d1895d131217ec85f83d72375006e13b8002802b00649d0934f1789004600198ff04ee00445cd8635002a0f0c5d18057172d005600c8277045a27b48c48b9f043a2da43bb93391745004600a801131fe006400e89db04f22dc45b697fd16f10056001801907860f24008838f063a00549258b58802b000cc7f8019002a2de45e2877707ea5f4200ac38f063a015c9258b548023000c1c798ff0032004400a83c307924ca40698b5916c2015c5aa40158802000c1c798ff10aa006c00e89db212e46249d9881b00564c7c0b38014803b63fc00c93a1177a18cc31a822d13da117a00dc003043a63fc5ed8bf1100a05fc5e0401593b6425c4f1899d04261dcc40586ed2312119c32c85f100ee0b6406b810500a50046001801910aa02fc034808903be1fc44028c350786298a001c01910aa011c028804300061b8c008801517361ba410180650039005600880030dc6014400c80470ff263fc00d883f13c2276c84b90cb002a00fc042804d103200dc18b86e91cc62de4027865f0b3e5552026c04731fe014400180110036005405a803f80321fe441f89db2196278c4d288330e961dbc7d1932b17322d5c18b86e9287607545b783f302ea206404b87850456089c8c682eb0e660b8c3a280590cb2015200ac0032656000c00c8011008e0054374905f007e34cc5b7403fb1fe00640088047002a1ba418b87f9003620fc4ed865f00c608f4134855d16d9005600c80470ff263fc0018051007e00545ca403f80a2006402387f9002263fc00d883f13b6425c00190e3006f2da43bb86db26562e6200dc0110006014400c80470ff263fc1e183a9078e00545ca801b14ce333c5cc401b800213ba00ac833003248c44ed909709824cac5cc97db0db602a43bb8b6880230144023801900220f1c00a4011803263fc31f800300a2011c00880150036) (ReplayFast.packedGroup 5 0x295411280448027006477a89e1131226541f980030bee43f4b3286fd06fe176c90d802d00621f8c1148167215100360018019078e0f2c009800c802300240018007170e0044009d2ef082e176c90d87dd009500460038009170e2e0c00c800300661fc4c2e899513c2262497780c1035a5ccc87e8b84801b2e6cae08b588013000c01980070ede201400c87f1000600246b082bd13b6425c898916907e61964006801100262e141c68b8a802700243b780190fe20af44028d6113b6425c89883f322d2196400680112632157c4f0898912a6278c4d288f10e96000c413801303b600543cb8523018a173c95488230b121cac19e833b050e003c1f38b57071a2d7200ac00303b61c0c38280191ac227844c48a2b0fe20bac3c8801b104600542e783c3021a10d42a0854705ed006e0018019104e0dfc40e843d25521e0470686b31c09005600181db003235844f0898913b61fc433b88230b9e052408685410a8e0bdc7a88dd31fde539418b83d51415004e00c88051ac2276c84b91690cb2278c4d2876f0e96000c16a87930b9e148c318401180324c642af88051ac2276c84b913113c626944f0874b0d8e1bfc7ce89dd228633341598060801b00646b089e11312278c4ce87f100062eec40d838d06922f02004c6030ede201400c87f1000618b431b83bd03b62e0c9cd8b550796429453189e313c21964c1e899d1312126440d969b00d5001e0018033000e0f8c13b8805065e0064994812700120044044800d1ac2278c4f089db133a254c84b8f5522622e641f983f507a25c2c00d4011871e000c00080752ecd00261c780030012003403a8034801b09dc5cb801901122eeca2f8b552cda0f245b685f7005d002600180190c6e1904073945f0c5a201400c87f1000600244f6888530ba04cc0018019077a112c5a940098c5a3f049948003226245a41f9865907a204cc68e83bc800f200400c800300661fc45e480070c065ccc07390e917ae1d2c13b855d07c64ca4093945f0026617461289e10c820d543b08bb8800f2f24001803317c6001c03a83e300320cbc31b8d6113c6269452789e122862fd418e898912a6000c204838d17ad001e0048003801a000c5e4800d0006001ca2f8b6500321d4c0088bf5100263fc31e8c2713c2254c4c4801517c6157c0138bfe802b0064c7f8003001a001ca2f8b650ea6309c4f089530c7a1fdcc42803b17ad00460068003000e08745be8819071e09dc18e880131fe0064a2f8b6500261d4c0088be3106662143f68bd71792101400a855b0ba21fdc4f189e1184a23c44a98127303647a422981f30b1e0362008c00704ee0034001945f0026))) (q (ReplayFast.packedGroup 4 0x43a45eb89e313c2190492d89a512a626247aa81610dfa1c143818a2b2cca0cf43c0842b2a521c0468e8d9c80170024003800517262f2400c874b000600cc008838d17ae20242ae800a8023002400186670c06001c0028b93006600645fa9073100e003477a89e313c226744c490b31a82119c2e790e9103651a2005cccd001500260028be3000600cc00c8005179218dc6b089e11312254c4f189a5133a157c0038b93149e294c3a587f10cee209c00490e917ae162440492a32cca04ac19a92a91d021c1438181db0e42058432c87010492004419d800e8023000c0ed855f003218dc2098429002a3d22004c0190e961fc4001881b071a19a46b28bf50d8e201cb5896c32d3633341bf82130fd6477c5d3400580321d2c003800300661fc433b88050ede0024008800d1dea298c4f189e1133a26944ae898900262ef451580171736295c18b8b710036198c5e58985071a2f6c37f96b113ba42cc3c98d41070203bc2448004803726242c890fd2d9e008200bcbbd003226541f98805064a005c5e585f70ba6157487e966517b61bf41bf88192ea5005e00b800280274bbc26080191dea27844c489e3134a26743f8880514c619644ca83f30ede1d2c0098b972aaa1e2c0118bc10d5a4632009c019100a26541f980130982000c2ed921b3086) (q (ReplayFast.packedGroup 1 0x1403a800100f6028a002c00500161b1c5fa88190f9a1c840048603000e2e4c5e48a4f14a600643a58003006619dc333800d02de0e3477a800f1772) (ReplayFast.packedGroup 0 0x1945d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39436 : (runProg 6 (evenMask 217) (s39436,get4 s39436 0) p39436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s39436 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 (R u114 Z2981 114) 121),Z7723,(R u1 Z4 1)⟩,⟨Z892,(R (R Z4058 u15 15) u79 79),Z892,Z892⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5056 u15 15) u79 79),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6597 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z166 68),Z3325,Z7846,(R u68 Z166 68)⟩,⟨Z1088,Z4248,Z1088,Z1088⟩,⟨Z1815,Z5354,Z1815,Z1815⟩,⟨Z2461,Z6967,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z378 68),Z3566,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1213 96),Z4608,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2005 103),(R Z5705 u124 124),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2673,(R Z7237 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3750,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1409,(R (R Z4940 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2152,Z6173,Z2152,Z2152⟩,⟨(R u117 Z2843 117),(R Z7487 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3074 u64 64),Z7757,(R u65 Z23 65)⟩,⟨(R u91 Z945 91),(R (R Z4088 u15 15) u79 79),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u96 Z1643 96),Z5137,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2336,Z6716,Z2336,Z2336⟩⟩,⟨⟨(R u65 Z202 65),Z3380,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1123,Z4310,Z1123,Z1123⟩,⟨(R u68 Z1857 68),Z5390,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2488,Z7027,Z2488,Z2488⟩⟩,⟨⟨(R u65 Z430 65),Z3606,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z4648,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2029 103),(R Z5782 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2726 53),(R Z7342 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3797,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1453,(R (R Z4975 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2211,Z6297,Z2211,Z2211⟩,⟨Z2893,(R Z7565 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3182 u64 64),Z7788,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4108 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1659,Z5186,Z1659,Z1659⟩,⟨Z2365,(R Z6792 u64 64),Z2365,Z2365⟩⟩,⟨⟨(R u78 Z262 78),Z3427,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1152,Z4494,Z1152,Z1152⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5548 u106 106) u124 124),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2504,(R Z7081 u64 64),Z2504,Z2504⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3672,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1305,Z4720,Z1305,Z1305⟩,⟨(R u103 Z2061 103),Z5816,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2749 117),(R Z7410 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z703 78),Z3837,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1499,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1499,Z1499⟩,⟨Z2235,Z6409,Z2235,Z2235⟩,⟨Z2910,(R Z7626 u64 64),Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3245,Z7824,(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),Z4156,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u114 Z1744 114),(R Z5289 u124 124),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2413,(R Z6877 u64 64),Z2413,Z2413⟩⟩,⟨⟨(R u4 Z340 4),Z3495,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1177,(R Z4570 u106 106),Z1177,Z1177⟩,⟨Z1957,(R Z5585 u124 124),Z1957,Z1957⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7134,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u68 Z577 68),Z3722,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1373 91),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2091 57),(R Z5872 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7455,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u1 Z814 1),Z3876,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1537 96),(R (R Z5034 u15 15) u79 79),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2255,Z6545,Z2255,Z2255⟩,⟨(R u121 Z2935 121),(R Z7677 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3002 57),(R Z7732 u64 64),(R u1 Z9 1)⟩,⟨Z901,(R (R Z4066 u15 15) u79 79),Z901,Z901⟩,⟨(R u91 Z1592 91),Z5076,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2310,Z6664,Z2310,Z2310⟩⟩,⟨⟨(R u68 Z170 68),Z3341,(R Z7851 u64 64),(R u68 Z170 68)⟩,⟨Z1100,Z4268,Z1100,Z1100⟩,⟨(R u4 Z1827 4),Z5361,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2469,(R Z6981 u64 64),Z2469,Z2469⟩⟩,⟨⟨(R u1 Z389 1),Z3583,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1222 96),Z4614,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2011 103),(R Z5759 u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2690 u50 50),(R Z7264 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u78 Z634 78),Z3757,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1418 u27 27),(R (R Z4945 u15 15) u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2159,Z6212,Z2159,Z2159⟩,⟨(R u117 Z2847 117),Z7502,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 (R u53 Z3116 53) 57),(R Z7762 u64 64),(R u65 Z27 65)⟩,⟨(R u91 Z958 91),(R (R Z4092 u15 15) u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u96 Z1647 96),(R (R Z5154 u106 106) u124 124),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2346,(R Z6730 u64 64),Z2346,Z2346⟩⟩,⟨⟨(R u65 Z212 65),Z3386,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1127,(R Z4382 u106 106),Z1127,Z1127⟩,⟨(R u68 Z1863 68),Z5399,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2492,(R Z7033 u64 64),Z2492,Z2492⟩⟩,⟨⟨Z450,Z3632,Z450,Z450⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4670,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2044,(R (R Z5787 u106 106) u124 124),Z2044,Z2044⟩,⟨(R u53 Z2731 53),(R Z7361 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z691 78),Z3803,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1464,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1464,Z1464⟩,⟨Z2215,Z6312,Z2215,Z2215⟩,⟨Z2898,Z7576,Z2898,Z2898⟩⟩⟩,⟨⟨⟨Z88,Z3203,(R Z7796 u64 64),Z88⟩,⟨(R u68 Z1004 68),(R (R Z4114 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1692 65),Z5200,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2378 78),Z6823,(R u78 Z2378 78),(R u78 Z2378 78)⟩⟩,⟨⟨(R u78 Z274 78),Z3443,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1157,Z4499,Z1157,Z1157⟩,⟨Z1924,Z5555,Z1924,Z1924⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7106 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z546,Z3691,Z546,Z546⟩,⟨Z1313,Z4730,Z1313,Z1313⟩,⟨(R u103 Z2066 103),Z5822,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2753,Z7430,Z2753,Z2753⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3854,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1509,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1509,Z1509⟩,⟨Z2239,(R Z6489 u64 64),Z2239,Z2239⟩,⟨(R u57 Z2917 57),Z7641,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3263,(R Z7832 u64 64),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),Z4182,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1779,Z5305,Z1779,Z1779⟩,⟨(R u103 Z2432 103),(R Z6883 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R u4 Z347 4),Z3503,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1181,(R (R Z4579 u106 106) u124 124),Z1181,Z1181⟩,⟨Z1963,(R Z5668 u106 106),Z1963,Z1963⟩,⟨Z2634,Z7163,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z586 68),Z3729,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1381 91),(R (R Z4923 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2102 57),Z6008,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2789 117),(R Z7460 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z843 65),Z3880,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1541 96),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2261,Z6553,Z2261,Z2261⟩,⟨(R u121 Z2941 121),(R Z7686 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z3036 121),Z7744,(R u1 Z14 1)⟩,⟨Z911,(R (R Z4074 u15 15) u79 79),Z911,Z911⟩,⟨(R u96 Z1635 96),Z5103,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2319,Z6677,Z2319,Z2319⟩⟩,⟨⟨(R u68 Z174 68),Z3355,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1110,Z4282,Z1110,Z1110⟩,⟨(R u4 Z1834 4),(R (R Z5379 u106 106) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2478 u64 64),(R Z7000 u64 64),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z3589,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1228 96),Z4624,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2018 103),(R Z5764 u106 106),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2698,(R Z7286 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u78 Z679 78),Z3761,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1423 91),(R (R Z4950 u15 15) u79 79),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2189,Z6253,Z2189,Z2189⟩,⟨Z2878,Z7526,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u117 Z3142 117) 121),(R Z7768 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R (R Z4096 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u96 Z1651 96),(R Z5162 u124 124),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2350,Z6740,Z2350,Z2350⟩⟩,⟨⟨(R u65 Z219 65),Z3413,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1132,Z4416,Z1132,Z1132⟩,⟨(R u53 Z1879 53),Z5413,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2496,Z7042,Z2496,Z2496⟩⟩,⟨⟨(R Z466 u14 14),Z3639,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1289,(R Z4700 u124 124),Z1289,Z1289⟩,⟨(R Z2052 u39 39),Z5795,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2736 53),(R Z7387 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3826,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1472,(R (R Z4997 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2220,Z6329,Z2220,Z2220⟩,⟨Z2902,(R Z7596 u64 64),Z2902,Z2902⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3208,(R Z7807 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4118 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1706 u113 113),(R Z5255 u124 124),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u78 Z2389 78),Z6843,(R u78 Z2389 78),(R u78 Z2389 78)⟩⟩,⟨⟨(R Z304 u39 39),Z3470,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1163,Z4508,Z1163,Z1163⟩,⟨Z1939,Z5562,Z1939,Z1939⟩,⟨(R u114 Z2600 114),(R Z7117 u64 64),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u4 Z555 4),Z3708,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,(R (R Z4907 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2071,(R Z5836 u124 124),Z2071,Z2071⟩,⟨(R u53 Z2761 53),Z7440,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z3861,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1527 96),(R (R Z5025 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2243,Z6512,Z2243,Z2243⟩,⟨(R u57 Z2922 57),(R Z7651 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u96 Z3305 96),(R Z7836 u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),Z4206,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1790 u39 39),Z5328,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u103 Z2441 103),(R Z6916 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u68 Z361 68),Z3531,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1192,(R Z4585 u106 106),Z1192,Z1192⟩,⟨Z1968,Z5680,Z1968,Z1968⟩,⟨Z2649,(R Z7172 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z592 68),Z3735,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1387 91),(R (R Z4929 u15 15) u79 79),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2126 121),Z6044,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2810 53),Z7475,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z859 u113 113),Z3884,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u78 Z1546 78),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2268,Z6561,Z2268,Z2268⟩,⟨(R u57 Z2947 57),(R Z7696 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u91 Z3040 91) 121),(R Z7753 u64 64),(R u1 Z18 1)⟩,⟨Z940,(R (R (R Z4084 u15 15) u79 79) u106 106),Z940,Z940⟩,⟨(R u96 Z1639 96),Z5130,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2323,Z6692,Z2323,Z2323⟩⟩,⟨⟨(R u1 Z186 1),Z3373,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,(R Z4302 u124 124),Z1118,Z1118⟩,⟨(R u68 Z1848 68),Z5383,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2484,Z7018,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z422 65),Z3595,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),(R Z4640 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2025 103),(R Z5772 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2721 53),(R Z7292 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3786,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1432 96),(R (R Z4970 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2197,Z6284,Z2197,Z2197⟩,⟨(R Z2884 u64 64),(R Z7551 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3175,Z7783,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4104 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u96 Z1655 96),Z5171,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2356,(R Z6778 u64 64),Z2356,Z2356⟩⟩,⟨⟨(R Z250 u14 14),Z3420,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1141,Z4478,Z1141,Z1141⟩,⟨(R u117 Z1903 117),(R Z5522 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2500,Z7068,Z2500,Z2500⟩⟩,⟨⟨Z493,Z3645,Z493,Z493⟩,⟨Z1299,Z4708,Z1299,Z1299⟩,⟨(R u103 Z2057 103),Z5809,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2741 117),(R Z7396 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3830,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1495,(R (R Z5001 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2224,Z6344,Z2224,Z2224⟩,⟨Z2906,(R Z7617 u64 64),Z2906,Z2906⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3233 u64 64),(R Z7814 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1018,Z4126,Z1018,Z1018⟩,⟨Z1734,(R Z5276 u106 106),Z1734,Z1734⟩,⟨Z2401,(R Z6862 u64 64),Z2401,Z2401⟩⟩,⟨⟨(R Z328 u79 79),Z3486,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1167,(R Z4556 u106 106),Z1167,Z1167⟩,⟨Z1949,Z5568,Z1949,Z1949⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7127 u64 64),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u4 Z563 4),Z3716,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,(R (R Z4913 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2082,Z5848,Z2082,Z2082⟩,⟨(R u117 Z2781 117),Z7448,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z799 78),Z3868,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u78 Z1532 78),(R (R Z5029 u15 15) u79 79),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2250,(R Z6532 u64 64),Z2250,Z2250⟩,⟨(R u121 Z2930 121),(R Z7666 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3317,(R Z7842 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z4224,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z1802 103),Z5336,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2455,Z6944,Z2455,Z2455⟩⟩,⟨⟨(R u68 Z371 68),Z3546,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1207 u32 32),Z4596,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1973,Z5685,Z1973,Z1973⟩,⟨(R Z2663 u113 113),Z7200,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z619,Z3741,Z619,Z619⟩,⟨(R u91 Z1391 91),(R (R (R Z4934 u15 15) u79 79) u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2140,Z6129,Z2140,Z2140⟩,⟨(R u117 Z2833 117),Z7480,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z885,(R (R Z4050 u15 15) u79 79),Z885,Z885⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R Z5052 u15 15) u79 79),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R Z2290 u106 106),Z6581,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2953 57),Z7708,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2999,(R Z7726 u64 64),(R u1 Z5 1)⟩,⟨Z895,(R (R Z4059 u15 15) u79 79),Z895,Z895⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5070 u124 124),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2295,Z6656,Z2295,Z2295⟩⟩,⟨⟨(R u68 Z167 68),Z3327,(R Z7847 u64 64),(R u68 Z167 68)⟩,⟨Z1090,Z4252,Z1090,Z1090⟩,⟨Z1818,Z5355,Z1818,Z1818⟩,⟨Z2463,(R Z6970 u64 64),Z2463,Z2463⟩⟩,⟨⟨(R u68 Z379 68),Z3568,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1216 96),(R Z4609 u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2007 103),Z5707,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2683,(R Z7247 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u78 Z631 78),Z3753,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1410,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1410,Z1410⟩,⟨Z2154,Z6176,Z2154,Z2154⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7488 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3075 u64 64),(R Z7758 u64 64),(R u65 Z24 65)⟩,⟨(R u91 Z948 91),(R (R Z4089 u15 15) u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u96 Z1644 96),(R Z5148 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2342,Z6719,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z206 65),Z3382,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1124,Z4311,Z1124,Z1124⟩,⟨(R u68 Z1859 68),(R Z5394 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2489,Z7029,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z431 65),Z3609,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z4662 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,(R (R Z5783 u106 106) u124 124),Z2030,Z2030⟩,⟨(R u53 Z2727 53),(R Z7352 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3799,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1458,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1458,Z1458⟩,⟨Z2212,Z6304,Z2212,Z2212⟩,⟨Z2894,(R Z7566 u64 64),Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3183,(R Z7790 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u1 Z1663 1),Z5188,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2370 u14 14),Z6798,(R Z2370 u14 14),(R Z2370 u14 14)⟩⟩,⟨⟨(R u78 Z263 78),Z3428,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1153,Z4496,Z1153,Z1153⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5549 u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2505,Z7083,Z2505,Z2505⟩⟩,⟨⟨(R u91 Z529 91),Z3675,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1307,(R Z4724 u124 124),Z1307,Z1307⟩,⟨(R u103 Z2062 103),Z5818,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2750 117),Z7421,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z704 78),Z3839,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1500,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1500,Z1500⟩,⟨Z2236,(R Z6445 u64 64),Z2236,Z2236⟩,⟨Z2911,(R Z7629 u64 64),Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3258,Z7825,(R u4 Z150 4)⟩,⟨(R u53 Z1039 53),Z4158,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u114 Z1750 114),Z5291,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6879,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩⟩,⟨⟨(R u4 Z341 4),Z3498,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1178,(R Z4572 u106 106),Z1178,Z1178⟩,⟨Z1959,Z5586,Z1959,Z1959⟩,⟨Z2613,(R Z7136 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z580 68),Z3725,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),(R (R Z4919 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 Z2093 57),Z5914,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7456,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u1 Z825 1),Z3877,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5035 u15 15) u79 79),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2256,Z6548,Z2256,Z2256⟩,⟨(R u121 Z2937 121),Z7678,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z3010 57),Z7736,(R u1 Z11 1)⟩,⟨(R u114 Z903 114),(R (R Z4067 u15 15) u79 79),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u91 Z1597 91),Z5080,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2313,(R Z6672 u64 64),Z2313,Z2313⟩⟩,⟨⟨(R u68 Z171 68),Z3351,(R Z7852 u64 64),(R u68 Z171 68)⟩,⟨Z1103,(R Z4274 u106 106),Z1103,Z1103⟩,⟨(R u4 Z1828 4),Z5362,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2472,(R Z6991 u64 64),Z2472,Z2472⟩⟩,⟨⟨(R u1 Z392 1),Z3585,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1223 96),Z4616,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2012 103),(R Z5760 u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2692 u50 50),(R Z7277 u64 64),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u78 Z635 78),Z3758,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z4947 u15 15) u79 79),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2160,Z6224,Z2160,Z2160⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7511 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 (R u53 Z3122 53) 57),Z7763,(R u65 Z28 65)⟩,⟨(R u91 Z961 91),(R (R Z4093 u15 15) u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u96 Z1648 96),(R Z5155 u106 106),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2347,Z6732,Z2347,Z2347⟩⟩,⟨⟨(R u65 Z213 65),Z3388,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1128,Z4386,Z1128,Z1128⟩,⟨(R u68 Z1864 68),Z5401,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2493,(R Z7035 u64 64),Z2493,Z2493⟩⟩,⟨⟨Z456,Z3633,Z456,Z456⟩,⟨(R u121 Z1279 121),Z4694,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2046,(R Z5788 u106 106),Z2046,Z2046⟩,⟨(R u53 Z2732 53),(R Z7369 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3806,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1469,(R (R Z4993 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2216,Z6320,Z2216,Z2216⟩,⟨Z2899,(R Z7577 u64 64),Z2899,Z2899⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3205,(R Z7802 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4115 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1694 65),Z5206,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2382,(R Z6828 u64 64),Z2382,Z2382⟩⟩,⟨⟨Z277,Z3445,Z277,Z277⟩,⟨Z1158,Z4500,Z1158,Z1158⟩,⟨Z1931,(R Z5556 u124 124),Z1931,Z1931⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7107,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z3692,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,Z4732,Z1317,Z1317⟩,⟨Z2067,(R Z5829 u124 124),Z2067,Z2067⟩,⟨(R u53 Z2755 53),(R Z7433 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3858,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1518,(R (R Z5021 u15 15) u79 79),Z1518,Z1518⟩,⟨Z2240,(R Z6491 u64 64),Z2240,Z2240⟩,⟨(R u57 Z2918 57),(R Z7642 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u96 Z3294 96),Z7833,(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),Z4186,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1787 u39 39),(R Z5310 u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2435 103),(R Z6900 u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u4 Z351 4),Z3505,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1182,(R (R Z4580 u106 106) u124 124),Z1182,Z1182⟩,⟨Z1964,(R (R Z5669 u106 106) u124 124),Z1964,Z1964⟩,⟨Z2635,(R Z7166 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z587 68),Z3730,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1384 91),(R (R Z4925 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2121 121),Z6020,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2806,(R Z7467 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z845 65),Z3881,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5040 u15 15) u79 79),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2264,Z6556,Z2264,Z2264⟩,⟨(R u121 Z2944 121),(R Z7687 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3037 121),Z7745,(R u1 Z15 1)⟩,⟨Z917,(R (R Z4076 u15 15) u79 79),Z917,Z917⟩,⟨(R u96 Z1636 96),Z5108,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2320,Z6680,Z2320,Z2320⟩⟩,⟨⟨Z175,Z3357,Z175,Z175⟩,⟨Z1113,Z4284,Z1113,Z1113⟩,⟨(R u4 Z1836 4),(R Z5380 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2481,Z7005,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z415 65),Z3591,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1231,Z4632,Z1231,Z1231⟩,⟨(R u103 Z2021 103),(R (R Z5765 u106 106) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u114 Z2704 114),Z7287,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u78 Z680 78),Z3762,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z4951 u15 15) u79 79),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2191,Z6272,Z2191,Z2191⟩,⟨(R Z2880 u64 64),(R Z7530 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u117 Z3148 117) 121),(R Z7775 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R (R Z4101 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u96 Z1652 96),Z5164,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2351,Z6743,Z2351,Z2351⟩⟩,⟨⟨Z225,Z3415,Z225,Z225⟩,⟨Z1134,Z4418,Z1134,Z1134⟩,⟨(R u53 Z1888 53),(R Z5415 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2497,(R Z7052 u64 64),Z2497,Z2497⟩⟩,⟨⟨(R u78 Z472 78),Z3641,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1290,Z4702,Z1290,Z1290⟩,⟨(R Z2053 u39 39),Z5797,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2737 117),Z7388,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3827,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1473,(R (R Z4998 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2221,Z6332,Z2221,Z2221⟩,⟨Z2903,Z7601,Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3209,Z7808,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4119 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1712,Z5257,Z1712,Z1712⟩,⟨(R u78 Z2390 78),Z6846,(R u78 Z2390 78),(R u78 Z2390 78)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3471,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1164,Z4510,Z1164,Z1164⟩,⟨Z1942,(R Z5563 u124 124),Z1942,Z1942⟩,⟨(R u114 Z2601 114),Z7120,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u4 Z557 4),Z3710,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,(R (R Z4909 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2072,Z5837,Z2072,Z2072⟩,⟨(R u53 Z2762 53),(R Z7443 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z3862,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1528 96),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2245,Z6517,Z2245,Z2245⟩,⟨(R u57 Z2926 57),Z7656,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u96 Z3306 96),Z7837,(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),(R Z4214 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1791 u39 39),(R Z5330 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u103 Z2444 103),(R Z6931 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u68 Z365 68),Z3534,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1198,(R Z4586 u106 106),Z1198,Z1198⟩,⟨Z1969,Z5682,Z1969,Z1969⟩,⟨(R Z2660 u113 113),(R Z7187 u64 64),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z595,Z3737,Z595,Z595⟩,⟨(R u91 Z1388 91),(R (R Z4930 u15 15) u79 79),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2128 121),Z6061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2817 53),Z7476,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z864,Z3885,Z864,Z864⟩,⟨Z1553,(R (R Z5049 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2273,(R Z6565 u64 64),Z2273,Z2273⟩,⟨(R u57 Z2949 57),Z7700,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u91 Z3041 91) 121),Z7754,(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R (R Z4085 u15 15) u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1640 96),Z5131,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2325,(R Z6697 u64 64),Z2325,Z2325⟩⟩,⟨⟨(R u1 Z188 1),Z3375,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1119,(R Z4303 u124 124),Z1119,Z1119⟩,⟨(R u68 Z1851 68),Z5385,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2485,(R Z7021 u64 64),Z2485,Z2485⟩⟩,⟨⟨(R u65 Z424 65),Z3596,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),Z4642,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u103 Z2026 103),(R Z5773 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2722 53),(R Z7306 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3787,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1447,(R (R Z4971 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2198,(R Z6292 u64 64),Z2198,Z2198⟩,⟨(R Z2885 u64 64),(R Z7556 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3179 u64 64),Z7784,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4105 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u96 Z1656 96),Z5174,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2359,Z6781,Z2359,Z2359⟩⟩,⟨⟨Z251,Z3422,Z251,Z251⟩,⟨Z1146,Z4480,Z1146,Z1146⟩,⟨(R u117 Z1905 117),Z5525,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2501,Z7071,Z2501,Z2501⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3647,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1300,Z4714,Z1300,Z1300⟩,⟨(R u103 Z2058 103),(R Z5811 u124 124),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2743 117),(R Z7397 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3831,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1496,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1496,Z1496⟩,⟨Z2228,(R Z6345 u64 64),Z2228,Z2228⟩,⟨Z2907,(R Z7622 u64 64),Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3234 u64 64),(R Z7817 u64 64),(R u4 Z144 4)⟩,⟨Z1023,Z4134,Z1023,Z1023⟩,⟨(R Z1735 u50 50),Z5278,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2402,(R Z6868 u64 64),Z2402,Z2402⟩⟩,⟨⟨Z334,Z3488,Z334,Z334⟩,⟨Z1169,(R Z4560 u106 106),Z1169,Z1169⟩,⟨Z1951,Z5570,Z1951,Z1951⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7129,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u4 Z564 4),Z3718,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,(R (R Z4914 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2083,(R Z5851 u124 124),Z2083,Z2083⟩,⟨(R u117 Z2782 117),Z7449,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z3873,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1533,(R (R Z5031 u15 15) u79 79),Z1533,Z1533⟩,⟨Z2252,Z6533,Z2252,Z2252⟩,⟨(R u121 Z2931 121),Z7671,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3319,Z7843,(R u68 Z163 68)⟩,⟨Z1070,(R Z4242 u124 124),Z1070,Z1070⟩,⟨(R u103 Z1803 103),Z5338,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2456,(R Z6945 u64 64),Z2456,Z2456⟩⟩,⟨⟨(R u68 Z372 68),Z3548,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1208 u32 32),Z4602,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1974,Z5686,Z1974,Z1974⟩,⟨(R Z2665 u113 113),(R Z7201 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3743,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u91 Z1392 91),(R (R Z4935 u15 15) u79 79),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2147,Z6136,Z2147,Z2147⟩,⟨(R u117 Z2834 117),(R Z7482 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4054 u15 15) u79 79),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5053 u15 15) u79 79),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6584,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z2956 57),(R Z7711 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3000 57),(R Z7729 u64 64),(R u1 Z7 1)⟩,⟨(R u114 Z897 114),(R (R Z4060 u15 15) u79 79),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u96 Z1588 96),Z5071,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2299,Z6657,Z2299,Z2299⟩⟩,⟨⟨(R u68 Z168 68),Z3331,(R Z7848 u64 64),(R u68 Z168 68)⟩,⟨Z1093,Z4258,Z1093,Z1093⟩,⟨(R u4 Z1822 4),Z5356,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2465,Z6976,Z2465,Z2465⟩⟩,⟨⟨Z384,Z3581,Z384,Z384⟩,⟨(R u96 Z1217 96),(R Z4610 u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2008 103),(R Z5757 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2684,Z7248,Z2684,Z2684⟩⟩,⟨⟨(R u78 Z632 78),Z3754,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z4943 u15 15) u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2157,Z6193,Z2157,Z2157⟩,⟨(R u117 Z2845 117),(R Z7500 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3078 u64 64),Z7759,(R u65 Z25 65)⟩,⟨(R u91 Z954 91),(R (R Z4090 u15 15) u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u96 Z1645 96),(R Z5149 u106 106),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2344,Z6721,Z2344,Z2344⟩⟩,⟨⟨(R u65 Z207 65),Z3384,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,Z4374,Z1125,Z1125⟩,⟨(R u68 Z1860 68),Z5395,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2490,(R Z7030 u64 64),Z2490,Z2490⟩⟩,⟨⟨Z436,Z3613,Z436,Z436⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4666,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2041,(R Z5784 u106 106),Z2041,Z2041⟩,⟨(R u53 Z2728 53),Z7353,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3800,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1459,(R (R Z4977 u15 15) u79 79),Z1459,Z1459⟩,⟨Z2213,Z6308,Z2213,Z2213⟩,⟨Z2895,Z7567,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3196,(R Z7793 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u1 Z1672 1),(R Z5190 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2374 u14 14),(R Z6805 u64 64),(R Z2374 u14 14),(R Z2374 u14 14)⟩⟩,⟨⟨(R u78 Z268 78),Z3430,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1155,Z4497,Z1155,Z1155⟩,⟨(R u117 Z1914 117),(R Z5550 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2506,Z7090,Z2506,Z2506⟩⟩,⟨⟨(R u91 Z535 91),Z3689,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1310,(R Z4726 u124 124),Z1310,Z1310⟩,⟨(R u103 Z2064 103),Z5819,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2751 117),(R Z7422 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z758,Z3840,Z758,Z758⟩,⟨Z1505,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),Z1505,Z1505⟩,⟨Z2237,(R Z6448 u64 64),Z2237,Z2237⟩,⟨(R u57 Z2914 57),(R Z7632 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3259,(R Z7826 u64 64),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),Z4174,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1760 u106 106),Z5296,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2428,(R Z6880 u64 64),Z2428,Z2428⟩⟩,⟨⟨(R u4 Z345 4),Z3500,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1179,(R Z4574 u106 106),Z1179,Z1179⟩,⟨Z1961,(R Z5664 u106 106),Z1961,Z1961⟩,⟨Z2621,(R Z7144 u64 64),Z2621,Z2621⟩⟩,⟨⟨(R u68 Z581 68),Z3726,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1377 91),(R (R Z4920 u15 15) u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 Z2095 57),Z5972,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2787 117),Z7457,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z833,Z3878,Z833,Z833⟩,⟨(R u96 Z1539 96),(R (R Z5037 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2258,Z6549,Z2258,Z2258⟩,⟨(R u121 Z2938 121),(R Z7681 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z3011 57),(R Z7740 u64 64),(R u1 Z12 1)⟩,⟨(R u114 Z905 114),(R (R Z4068 u15 15) u79 79),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u96 Z1633 96),Z5081,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2316,Z6673,Z2316,Z2316⟩⟩,⟨⟨(R u68 Z172 68),Z3352,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R Z4275 u106 106),Z1105,Z1105⟩,⟨(R u4 Z1831 4),(R Z5373 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2475 u64 64),Z6992,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z3586,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1224,Z4618,Z1224,Z1224⟩,⟨(R u103 Z2013 103),(R Z5761 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u114 Z2693 114),(R Z7282 u64 64),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z645,Z3759,Z645,Z645⟩,⟨(R Z1420 u32 32),(R (R Z4948 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2161,(R Z6232 u64 64),Z2161,Z2161⟩,⟨Z2859,Z7512,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 (R u53 Z3123 53) 57),(R Z7765 u64 64),(R u65 Z29 65)⟩,⟨Z966,(R (R Z4094 u15 15) u79 79),Z966,Z966⟩,⟨(R u96 Z1649 96),(R Z5156 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2348,Z6734,Z2348,Z2348⟩⟩,⟨⟨(R u65 Z214 65),Z3390,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1129,Z4406,Z1129,Z1129⟩,⟨Z1865,Z5402,Z1865,Z1865⟩,⟨Z2494,(R Z7036 u64 64),Z2494,Z2494⟩⟩,⟨⟨(R Z461 u14 14),Z3635,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),Z4696,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2047,Z5789,Z2047,Z2047⟩,⟨(R u53 Z2734 53),(R Z7382 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u78 Z693 78),Z3808,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1470,(R (R Z4994 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2217,Z6321,Z2217,Z2217⟩,⟨Z2900,Z7586,Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3206,Z7803,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4116 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1700 65),Z5207,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2383 78),(R Z6838 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z281,Z3446,Z281,Z281⟩,⟨Z1161,(R Z4504 u124 124),Z1161,Z1161⟩,⟨Z1935,Z5557,Z1935,Z1935⟩,⟨(R u114 Z2598 114),Z7108,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u4 Z551 4),Z3696,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,(R (R Z4904 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2068,Z5831,Z2068,Z2068⟩,⟨(R u53 Z2756 53),Z7434,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z3859,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5022 u15 15) u79 79),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2241,(R Z6492 u64 64),Z2241,Z2241⟩,⟨(R u57 Z2920 57),Z7644,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u96 Z3299 96),Z7834,(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),Z4190,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1788 u39 39),(R Z5311 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2438 103),Z6907,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u4 Z352 4),Z3506,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,(R Z4582 u106 106),Z1186,Z1186⟩,⟨Z1965,(R Z5670 u106 106),Z1965,Z1965⟩,⟨Z2639,(R Z7169 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z589 68),Z3732,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1385 91),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2123 121),(R Z6028 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2807 53),(R Z7473 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z849 65),Z3882,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1543 78),(R (R Z5041 u15 15) u79 79),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2266,Z6557,Z2266,Z2266⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7692,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u91 Z3038 91) 121),Z7746,(R u1 Z16 1)⟩,⟨Z924,(R (R (R Z4081 u15 15) u79 79) u106 106),Z924,Z924⟩,⟨(R u96 Z1637 96),(R Z5112 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2321,(R Z6685 u64 64),Z2321,Z2321⟩⟩,⟨⟨(R u1 Z176 1),Z3359,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,Z4286,Z1114,Z1114⟩,⟨(R u4 Z1837 4),(R Z5381 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2482,(R Z7008 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z418 65),Z3593,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z4634,Z1235,Z1235⟩,⟨(R u103 Z2023 103),(R Z5766 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u114 Z2705 114),(R Z7289 u64 64),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u78 Z681 78),Z3763,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z4967 u15 15) u79 79),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2194,Z6276,Z2194,Z2194⟩,⟨(R Z2881 u64 64),Z7534,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u117 Z3149 117) 121),(R Z7781 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R Z4102 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u96 Z1653 96),Z5165,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2353,(R Z6747 u64 64),Z2353,Z2353⟩⟩,⟨⟨Z228,Z3417,Z228,Z228⟩,⟨Z1135,(R Z4474 u106 106),Z1135,Z1135⟩,⟨(R u53 Z1891 53),(R Z5416 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2498,Z7056,Z2498,Z2498⟩⟩,⟨⟨(R u78 Z478 78),Z3642,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1291,Z4704,Z1291,Z1291⟩,⟨(R Z2055 u39 39),Z5798,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2739 117),(R Z7391 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3828,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1479,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1479,Z1479⟩,⟨Z2222,Z6336,Z2222,Z2222⟩,⟨Z2904,(R Z7604 u64 64),Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3211,Z7810,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4120 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1717,(R Z5273 u106 106),Z1717,Z1717⟩,⟨(R u78 Z2394 78),(R Z6847 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u103 Z317 103),Z3472,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1165,Z4512,Z1165,Z1165⟩,⟨Z1945,Z5564,Z1945,Z1945⟩,⟨(R u114 Z2602 114),Z7123,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u4 Z560 4),Z3712,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1337,Z1337⟩,⟨Z2073,Z5843,Z2073,Z2073⟩,⟨(R u53 Z2763 53),Z7445,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z797 78),Z3863,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5027 u15 15) u79 79),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2247,Z6519,Z2247,Z2247⟩,⟨(R u57 Z2927 57),(R Z7659 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u96 Z3310 96),(R Z7839 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R Z4216 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z1796 103),Z5332,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2450 u79 79),Z6934,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u68 Z366 68),Z3536,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1203 u32 32),(R Z4588 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1971,Z5683,Z1971,Z1971⟩,⟨(R Z2661 u113 113),Z7191,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z599,Z3738,Z599,Z599⟩,⟨(R u91 Z1389 91),(R (R Z4932 u15 15) u79 79),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2131 u106 106),(R Z6100 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2819 53),(R Z7478 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z869,Z3886,Z869,Z869⟩,⟨Z1568,(R (R Z5050 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2275,(R Z6568 u64 64),Z2275,Z2275⟩,⟨(R u57 Z2950 57),(R Z7704 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3072,Z7755,(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R (R Z4086 u15 15) u79 79),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u96 Z1641 96),Z5134,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2330,(R Z6700 u64 64),Z2330,Z2330⟩⟩,⟨⟨(R u1 Z192 1),Z3376,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1121,Z4308,Z1121,Z1121⟩,⟨(R u68 Z1853 68),Z5388,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2486,Z7023,Z2486,Z2486⟩⟩,⟨⟨(R u65 Z427 65),Z3601,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4644,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u103 Z2027 103),(R (R Z5780 u106 106) u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2724 53),(R Z7319 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3789,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1450,(R (R Z4972 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2207,Z6293,Z2207,Z2207⟩,⟨Z2891,Z7557,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3180 u64 64),(R Z7786 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4106 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u96 Z1657 96),Z5176,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2360,Z6783,Z2360,Z2360⟩⟩,⟨⟨(R Z253 u14 14),Z3424,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1148,Z4484,Z1148,Z1148⟩,⟨(R u117 Z1907 117),Z5528,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2502,Z7072,Z2502,Z2502⟩⟩,⟨⟨(R Z515 u15 15),Z3649,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1302,Z4716,Z1302,Z1302⟩,⟨(R u103 Z2059 103),(R Z5814 u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2744 117),Z7400,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z701 78),Z3833,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1497,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1497,Z1497⟩,⟨Z2230,(R Z6348 u64 64),Z2230,Z2230⟩,⟨Z2908,Z7623,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3235 u64 64),(R Z7822 u64 64),(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),Z4142,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1736 u50 50),(R Z5282 u124 124),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2404,(R Z6873 u64 64),Z2404,Z2404⟩⟩,⟨⟨(R u4 Z335 4),Z3489,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1175,(R Z4562 u106 106),Z1175,Z1175⟩,⟨Z1954,Z5583,Z1954,Z1954⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7132,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u4 Z566 4),Z3719,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1370 91),(R (R Z4916 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2086 57),(R Z5866 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2783 117),Z7450,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u96 Z803 96),Z3874,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u78 Z1534 78),(R (R Z5032 u15 15) u79 79),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2253,Z6537,Z2253,Z2253⟩,⟨(R u121 Z2933 121),(R Z7672 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3321,Z7844,(R u68 Z164 68)⟩,⟨Z1076,(R Z4244 u124 124),Z1076,Z1076⟩,⟨Z1805,Z5339,Z1805,Z1805⟩,⟨Z2458,(R Z6958 u64 64),Z2458,Z2458⟩⟩,⟨⟨(R u68 Z373 68),Z3550,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1210 96),Z4604,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1975,Z5691,Z1975,Z1975⟩,⟨Z2666,(R Z7214 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3745,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u91 Z1393 91),(R (R Z4936 u15 15) u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2149,Z6148,Z2149,Z2149⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7483,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z888 u50 50),(R (R Z4056 u15 15) u79 79),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1581 96),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6588,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7717 u64 64),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z3001 57),(R Z7731 u64 64),(R u1 Z8 1)⟩,⟨(R u114 Z899 114),(R (R Z4065 u15 15) u79 79),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u91 Z1590 91),Z5072,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2304,Z6660,Z2304,Z2304⟩⟩,⟨⟨(R u68 Z169 68),Z3337,(R Z7850 u64 64),(R u68 Z169 68)⟩,⟨Z1098,Z4266,Z1098,Z1098⟩,⟨(R u4 Z1825 4),Z5358,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2467,Z6978,Z2467,Z2467⟩⟩,⟨⟨Z387,Z3582,Z387,Z387⟩,⟨(R u96 Z1219 96),(R Z4612 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2010 103),(R (R Z5758 u106 106) u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2689 u50 50),(R Z7256 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u78 Z633 78),Z3756,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z4944 u15 15) u79 79),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2158,Z6200,Z2158,Z2158⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7501,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 (R u53 Z3110 53) 57),Z7760,(R u65 Z26 65)⟩,⟨Z956,(R (R Z4091 u15 15) u79 79),Z956,Z956⟩,⟨(R u96 Z1646 96),(R Z5150 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2345,Z6725,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z208 65),Z3385,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,Z4376,Z1126,Z1126⟩,⟨(R u68 Z1862 68),Z5396,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2491,Z7032,Z2491,Z2491⟩⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4668,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2042,(R (R Z5786 u106 106) u124 124),Z2042,Z2042⟩,⟨(R u53 Z2729 53),Z7358,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3801,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1461,(R (R Z4978 u15 15) u79 79),Z1461,Z1461⟩,⟨Z2214,Z6309,Z2214,Z2214⟩,⟨Z2897,Z7574,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3200,(R Z7795 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4113 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1689 65),Z5192,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2376,(R Z6817 u64 64),Z2376,Z2376⟩⟩,⟨⟨(R u78 Z269 78),Z3441,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1156,Z4498,Z1156,Z1156⟩,⟨(R u117 Z1917 117),Z5552,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7094 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),Z3690,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1311,(R Z4728 u124 124),Z1311,Z1311⟩,⟨(R u103 Z2065 103),Z5821,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7428,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3841,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1507,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1507,Z1507⟩,⟨Z2238,Z6453,Z2238,Z2238⟩,⟨(R u57 Z2916 57),Z7633,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3261,(R Z7829 u64 64),(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R Z4178 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1765,(R Z5304 u124 124),Z1765,Z1765⟩,⟨(R u103 Z2429 103),(R Z6882 u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R u4 Z346 4),Z3501,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1180,(R (R Z4578 u106 106) u124 124),Z1180,Z1180⟩,⟨Z1962,(R Z5665 u106 106),Z1962,Z1962⟩,⟨Z2623,(R Z7162 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z583 68),Z3727,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1379 91),(R (R Z4921 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2100 57),Z5989,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2788 117),Z7458,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z840 65),Z3879,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5038 u15 15) u79 79),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2259,Z6552,Z2259,Z2259⟩,⟨(R u121 Z2940 121),(R Z7684 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z3013 57),Z7743,(R u1 Z13 1)⟩,⟨(R u114 Z908 114),(R (R Z4073 u15 15) u79 79),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u96 Z1634 96),Z5087,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2318,Z6676,Z2318,Z2318⟩⟩,⟨⟨(R u68 Z173 68),Z3353,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,(R Z4276 u106 106),Z1108,Z1108⟩,⟨(R u4 Z1833 4),(R Z5377 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2477 u64 64),Z6996,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3587,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1226 96),Z4620,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2014 103),(R Z5763 u106 106),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u114 Z2695 114),Z7283,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R Z651 u79 79),Z3760,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2162,Z6236,Z2162,Z2162⟩,⟨Z2875,(R Z7521 u64 64),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 (R u117 Z3136 117) 121),(R Z7767 u64 64),(R u65 Z30 65)⟩,⟨Z970,(R (R Z4095 u15 15) u79 79),Z970,Z970⟩,⟨(R u96 Z1650 96),Z5158,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2349,Z6738,Z2349,Z2349⟩⟩,⟨⟨(R u65 Z218 65),Z3412,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1130,(R Z4410 u124 124),Z1130,Z1130⟩,⟨Z1871,(R Z5409 u124 124),Z1871,Z1871⟩,⟨Z2495,Z7038,Z2495,Z2495⟩⟩,⟨⟨(R Z462 u14 14),Z3637,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1288,(R Z4698 u124 124),Z1288,Z1288⟩,⟨Z2050,Z5794,Z2050,Z2050⟩,⟨(R u53 Z2735 53),Z7384,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3823,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1471,(R (R Z4995 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2219,Z6328,Z2219,Z2219⟩,⟨Z2901,(R Z7587 u64 64),Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3207,Z7806,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4117 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1703 65),(R Z5232 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u78 Z2384 78),Z6839,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3469,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1162,Z4506,Z1162,Z1162⟩,⟨Z1937,Z5559,Z1937,Z1937⟩,⟨(R u114 Z2599 114),Z7113,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u4 Z554 4),Z3707,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1330,(R (R Z4905 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2070,Z5833,Z2070,Z2070⟩,⟨(R u53 Z2757 53),Z7439,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z3860,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5024 u15 15) u79 79),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2242,Z6493,Z2242,Z2242⟩,⟨(R u57 Z2921 57),Z7647,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u96 Z3300 96),Z7835,(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),Z4198,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨Z2439,Z6915,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z353 4),Z3527,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1189,(R Z4584 u106 106),Z1189,Z1189⟩,⟨Z1966,(R Z5671 u106 106),Z1966,Z1966⟩,⟨Z2646,(R Z7171 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z590 68),Z3733,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1386 91),(R (R Z4928 u15 15) u79 79),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u121 Z2125 121),Z6041,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2808 53),Z7474,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z854 65),Z3883,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u78 Z1545 78),(R (R Z5047 u15 15) u79 79),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2267,Z6560,Z2267,Z2267⟩,⟨Z2946,Z7693,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3039 121),(R Z7747 u64 64),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 Z1638 96),Z5114,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2322,(R Z6688 u64 64),Z2322,Z2322⟩⟩,⟨⟨(R u1 Z180 1),Z3372,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1115,Z4298,Z1115,Z1115⟩,⟨(R u4 Z1838 4),Z5382,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2483,(R Z7015 u64 64),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z421 65),Z3594,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z4636,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2024 103),(R Z5767 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2717 u124 124),(R Z7291 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z682 78),Z3784,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1431 96),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2196,Z6280,Z2196,Z2196⟩,⟨(R Z2883 u64 64),(R Z7538 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3158,Z7782,(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R (R Z4103 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u96 Z1654 96),Z5170,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2354,(R Z6763 u64 64),Z2354,Z2354⟩⟩,⟨⟨(R Z249 u14 14),Z3418,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1137,(R Z4476 u106 106),Z1137,Z1137⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5417,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2499,(R Z7067 u64 64),Z2499,Z2499⟩⟩,⟨⟨(R Z490 u106 106),Z3644,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1294,Z4706,Z1294,Z1294⟩,⟨Z2056,Z5800,Z2056,Z2056⟩,⟨(R u117 Z2740 117),(R Z7394 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3829,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1487,(R (R Z5000 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2223,Z6340,Z2223,Z2223⟩,⟨Z2905,(R Z7611 u64 64),Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3232 u64 64),(R Z7811 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z4122,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1723,(R (R Z5274 u106 106) u124 124),Z1723,Z1723⟩,⟨(R Z2395 u106 106),(R Z6855 u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩⟩,⟨⟨(R u103 Z323 103),Z3475,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1166,(R Z4554 u106 106),Z1166,Z1166⟩,⟨Z1948,Z5565,Z1948,Z1948⟩,⟨(R u114 Z2606 114),Z7124,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u4 Z561 4),Z3713,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,(R (R Z4912 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2076,Z5845,Z2076,Z2076⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7447,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z3866,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1530 96),(R (R Z5028 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2248,Z6524,Z2248,Z2248⟩,⟨(R u57 Z2929 57),Z7662,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3311 u124 124),(R Z7841 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),Z4220,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1799,Z5333,Z1799,Z1799⟩,⟨Z2454,Z6940,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z367 68),Z3540,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1205,Z4592,Z1205,Z1205⟩,⟨Z1972,(R Z5684 u124 124),Z1972,Z1972⟩,⟨(R Z2662 u113 113),Z7197,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z618,Z3739,Z618,Z618⟩,⟨(R u91 Z1390 91),(R (R Z4933 u15 15) u79 79),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2137,Z6112,Z2137,Z2137⟩,⟨(R u53 Z2821 53),Z7479,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z875,Z3938,Z875,Z875⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z5051 u15 15) u79 79) u124 124),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6580,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2952 57),Z7707,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3073 u64 64),Z7756,(R u65 Z22 65)⟩,⟨(R Z943 u27 27),(R (R Z4087 u15 15) u79 79),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u96 Z1642 96),Z5136,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2334,(R Z6708 u64 64),Z2334,Z2334⟩⟩,⟨⟨(R u1 Z193 1),Z3378,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1122,Z4309,Z1122,Z1122⟩,⟨(R u68 Z1854 68),Z5389,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2487,(R Z7026 u64 64),Z2487,Z2487⟩⟩,⟨⟨(R u65 Z428 65),Z3602,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z4646,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2028 103),(R Z5781 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2725 53),(R Z7331 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3793,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1452,(R (R Z4974 u15 15) u79 79),Z1452,Z1452⟩,⟨Z2210,Z6296,Z2210,Z2210⟩,⟨Z2892,(R Z7560 u64 64),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3181 u64 64),Z7787,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4107 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u96 Z1658 96),Z5177,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2362,Z6787,Z2362,Z2362⟩⟩,⟨⟨(R Z254 u14 14),Z3425,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1151,Z4488,Z1151,Z1151⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5547 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2503,Z7077,Z2503,Z2503⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3651,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1304,Z4718,Z1304,Z1304⟩,⟨(R u103 Z2060 103),(R Z5815 u124 124),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2745 117),Z7401,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z702 78),Z3835,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1498,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1498,Z1498⟩,⟨Z2233,Z6361,Z2233,Z2233⟩,⟨Z2909,Z7624,Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3237,Z7823,(R u4 Z146 4)⟩,⟨(R u53 Z1032 53),(R Z4150 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1738 u50 50),Z5285,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2407,Z6874,Z2407,Z2407⟩⟩,⟨⟨(R u4 Z339 4),Z3493,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1176,(R Z4564 u106 106),Z1176,Z1176⟩,⟨Z1955,(R Z5584 u124 124),Z1955,Z1955⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7133,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u68 Z574 68),Z3721,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1372 91),(R (R Z4917 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2089 57),Z5868,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7452 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z811,Z3875,Z811,Z811⟩,⟨(R u78 Z1536 78),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2254,Z6541,Z2254,Z2254⟩,⟨(R u121 Z2934 121),Z7674,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3323,(R Z7845 u64 64),(R u68 Z165 68)⟩,⟨Z1087,Z4246,Z1087,Z1087⟩,⟨(R u103 Z1808 103),(R Z5353 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2459,Z6964,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z377 68),Z3564,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1212,Z4606,Z1212,Z1212⟩,⟨Z1976,(R Z5699 u124 124),Z1976,Z1976⟩,⟨Z2671,(R Z7226 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3749,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1394,(R (R Z4938 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2151,Z6160,Z2151,Z2151⟩,⟨(R u117 Z2836 117),(R Z7485 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z890 u50 50),(R (R Z4057 u15 15) u79 79),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u96 Z1583 96),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2293 u124 124),Z6592,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2979 121),(R Z7722 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39436 ok39436)
