import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s36193 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195139) (lf 693635712783958036) (lf 155653)) (node (lf 55528894341157) (lf 918833288956182580) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 9371927869829187059758) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357932668993614) (lf 1022425976996937748) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 1384601) (lf 3391789) (lf 8560081968405024210970) (lf 1384601)) (node (lf 3959775243) (lf 1026938371845161046) (lf 3959775243) (lf 3959775243)) (node (lf 14698520779) (lf 981884782378696758) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941351) (lf 1022420480646676518) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 3227993) (lf 91265773846566) (lf 14027202705)) (node (lf 3691421747) (lf 1026916379263352860) (lf 3691421747) (lf 3691421747)) (node (lf 5436465169) (lf 1008918474770874444) (lf 5436465169) (lf 5436465169)) (node (lf 16980484301) (lf 1022435876628267088) (lf 16980484301) (lf 16980484301))) (node (node (lf 10404224881745549475850) (lf 3506559) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12416639157) (lf 8264925065921484406828) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270018969750) (lf 1035951067651424352) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980549813) (lf 7674692288364302270476) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1204363) (lf 3178765) (lf 7674638249566820237332) (lf 1204363)) (node (lf 1368103) (lf 837769595174993974) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9371765743541136310324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332555735073) (lf 1022435872735952918) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7453250302387237781643) (lf 3473719) (lf 7674638256163890004000) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 123154362990688) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114897932) (lf 9372080996614564446262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121032777) (lf 1022438073504071728) (lf 8121032777) (lf 8121032777))) (node (node (lf 1220629) (lf 3391845) (lf 8560181059691454447664) (lf 1220629)) (node (lf 31339638464533) (lf 1144014369366392860) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 9371909873022863589454) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 6124985642184786214924) (lf 16040911023) (lf 16040911023))) (node (node (lf 51129237069845) (lf 119855693643804) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399648939) (lf 9298077842039919706156) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008925627905540248) (lf 138001326563388) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783959) (lf 8560226075896518934540) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 122887) (lf 3326229) (lf 891794096388620308) (lf 122887)) (node (lf 127005875364007) (lf 981886982274367546) (lf 127005875364007) (lf 127005875364007)) (node (lf 7896134315035445444742) (lf 9298122882434240004148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 827491) (lf 124804905287706) (lf 827491) (lf 827491))) (node (node (lf 43433863553039) (lf 3309887) (lf 891800693458386976) (lf 43433863553039)) (node (lf 8707709974640019669132) (lf 126452763656294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 981886981401952314) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 1044959920468590648) (lf 811083) (lf 811083))) (node (node (lf 12282175639) (lf 3342697) (lf 7674737350748855124028) (lf 12282175639)) (node (lf 9002857885867424759956) (lf 1008919572671741980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482329) (lf 981902374564741206) (lf 16443482329) (lf 16443482329)) (node (lf 958563) (lf 693631312589963276) (lf 958563) (lf 958563))) (node (node (lf 10805797015) (lf 139646903238684) (lf 10805797015) (lf 10805797015)) (node (lf 68723570810925) (lf 9371954890327439704108) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057755) (lf 1022431474018287628) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089211) (lf 7674566188674247294990) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598033) (lf 3277089) (lf 936831192174034966) (lf 598033)) (node (lf 7046897705) (lf 1135019265209892940) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 9372080995515052818484) (lf 13490512069) (lf 13490512069)) (node (lf 128108474179749) (lf 1022408385884373028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5435957263) (lf 3440973) (lf 936838888755429412) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 1144052852743716988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967751) (lf 8043708269816829296716) (lf 131405666967751) (lf 131405666967751)) (node (lf 1663147) (lf 124807857881150) (lf 1663147) (lf 1663147))) (node (node (lf 5972959257) (lf 3252619) (lf 8560181070686570725444) (lf 5972959257)) (node (lf 135802102669463) (lf 1135026961187029020) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 8486511200076538052698) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 6493992581253686394892) (lf 2023635) (lf 2023635))) (node (node (lf 1297089471455658000) (lf 810743599364210734) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 69823216705583) (lf 837765196256067630) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 1022425976594284558) (lf 15101305037) (lf 15101305037)) (node (lf 140204511772910) (lf 972855590743687182) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 6789122476433113088020) (lf 155659)) (node (lf 88255274414894044026257412) (lf 1008905281503756340) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 9371954891426951331886) (lf 1613893) (lf 1613893)) (node (lf 6510338141) (lf 124804502634516) (lf 6510338141) (lf 6510338141))) (node (node (lf 1138699) (lf 3522861) (lf 1044919782925123610) (lf 1138699)) (node (lf 11611234443) (lf 117656804851798) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 8486511180285328752694) (lf 13893197963) (lf 13893197963)) (node (lf 8781695141208057757862) (lf 1022431475763118118) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812111379) (lf 3359067) (lf 8560226090190170095654) (lf 1812111379)) (node (lf 12550840499) (lf 837768490630152220) (lf 12550840499) (lf 12550840499)) (node (lf 114912858316945) (lf 1026932873280389196) (lf 114912858316945) (lf 114912858316945)) (node (lf 909415) (lf 1022438076188426328) (lf 909415) (lf 909415))) (node (node (lf 12550627475) (lf 95666437472284) (lf 12550627475) (lf 12550627475)) (node (lf 12416622745) (lf 810742498980167724) (lf 12416622745) (lf 12416622745)) (node (lf 12691900407449987498056) (lf 1144037459111116896) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023543) (lf 936825693676224524) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3326221) (lf 8560117993903508357140) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 100063611633669) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 7600977391653600460852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510288929) (lf 1022405086678351898) (lf 6510288929) (lf 6510288929))) (node (node (lf 80999653353768227677749252) (lf 3211577) (lf 8560118000500578123808) (lf 80999653353768227677749252)) (node (lf 90673421238059478307602444) (lf 1144037459715145824) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 9371864826031473524794) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608659625) (lf 1044931878828441648) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10182836929063844724740) (lf 3539301) (lf 8560280138883256778800) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 1135009369000722460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728659) (lf 9371927887421373104206) (lf 1728659) (lf 1728659)) (node (lf 1144045712428351662) (lf 666609714825691148) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 18143888187405) (lf 125353251864604) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126003273486450842) (lf 8043744281021662281772) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104576584825608357357961242) (lf 693631315072991244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577650871) (lf 6124985643284297842702) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1171591) (lf 3277079) (lf 8560280123490093989908) (lf 1171591)) (node (lf 8486322024707362447494) (lf 102262634921989) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486466157489704943750) (lf 9298140896832749518900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876195) (lf 1022413883174158368) (lf 1876195) (lf 1876195))) (node (node (lf 9961593105863934074886) (lf 3195205) (lf 8560226086891635212320) (lf 9961593105863934074886)) (node (lf 26941189316623) (lf 1144040757645852677) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139599) (lf 1008908579166224442) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958125) (lf 1022425979681292348) (lf 1958125) (lf 1958125))) (node (node (lf 118209782145171) (lf 3457387) (lf 936852082894962748) (lf 118209782145171)) (node (lf 1499191) (lf 1135020364117164060) (lf 1499191) (lf 1499191)) (node (lf 16443449493) (lf 8486511197877514797142) (lf 16443449493) (lf 16443449493)) (node (lf 974931) (lf 693631314737446924) (lf 974931) (lf 974931))) (node (node (lf 87971266216078) (lf 837764097616855084) (lf 87971266216078) (lf 87971266216078)) (node (lf 12685107373) (lf 9371972904725949218860) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605853) (lf 1044959917515800588) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389369917) (lf 8117315068041846112270) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 79791760605869320014184452) (lf 3195173) (lf 6493974574551758274586) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 1008919575289135182) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 9297996782744185028662) (lf 14027399365) (lf 14027399365)) (node (lf 9003056068993060733092) (lf 1022420480512458788) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3288604689) (lf 3408207) (lf 7305703377987562766374) (lf 3288604689)) (node (lf 1450033) (lf 837764092583575580) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 9371873843126332932172) (lf 131405532684431) (lf 131405532684431)) (node (lf 1024109) (lf 6644547646) (lf 1024109) (lf 1024109))) (node (node (lf 12416393367) (lf 3219847) (lf 8560226107782356140102) (lf 12416393367)) (node (lf 1107986675685277862) (lf 123153356161052) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 103367511432038939215052822) (lf 8486529214475047567450) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1859763) (lf 8560036924712169029644) (lf 1859763) (lf 1859763))) (node (node (lf 1319057) (lf 963865986829303854) (lf 1319057) (lf 1319057)) (node (lf 12685090993) (lf 8265060175009817395246) (lf 12685090993) (lf 12685090993)) (node (lf 1135030266232520908) (lf 124804099981326) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 140204511772910) (lf 8560181040999756775438) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7969714097152671875092) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 1035926879402246196) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 9298194936729743179822) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332690018337) (lf 1022407285433204758) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9597722763) (lf 3506479) (lf 8560226083593100328986) (lf 9597722763)) (node (lf 12550758563) (lf 1026940570734198874) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 8486529194683838267446) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500755045) (lf 1044959919260631078) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013707411) (lf 3490139) (lf 891809487940730928) (lf 12013707411)) (node (lf 12282388643) (lf 1135006070465789980) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 1144026463994839116) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735143) (lf 1044959922884509788) (lf 8523735143) (lf 8523735143))) (node (node (lf 14698373275) (lf 98965106622492) (lf 14698373275) (lf 14698373275)) (node (lf 34638710399003) (lf 819749698234925100) (lf 34638710399003) (lf 34638710399003)) (node (lf 103972048137830297584074776) (lf 9371981942711529554020) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147447) (lf 1044912086343729164) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 172037) (lf 3260687) (lf 846758100114833428) (lf 172037)) (node (lf 100616656707747) (lf 1144014369970962486) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768159698950) (lf 8265069185507607035956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890896033) (lf 1022418280818081818) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81000834017453136398098436) (lf 3326265) (lf 8117414157129253093408) (lf 81000834017453136398098436)) (node (lf 130304007577765) (lf 125352379449349) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 9298086856935755857978) (lf 114912724033677) (lf 114912724033677)) (node (lf 1049465172316979368) (lf 1022424879901212728) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147957909) (lf 3457383) (lf 972878680487870520) (lf 12147957909)) (node (lf 103915996995733) (lf 1008918473160097820) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569923) (lf 1026933972792016974) (lf 14698569923) (lf 14698569923)) (node (lf 7315726385) (lf 666609716973174796) (lf 7315726385) (lf 7315726385))) (node (node (lf 51129505521677) (lf 126450682527751) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548349) (lf 9371909854331165917228) (lf 1548349) (lf 1548349)) (node (lf 121510733373595) (lf 1022408384273760268) (lf 121510733373595) (lf 121510733373595)) (node (lf 8120901689) (lf 8559955861018387841038) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 139271) (lf 3195163) (lf 8560081966206000955414) (lf 139271)) (node (lf 3288670247) (lf 927853682350473292) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 9371954894725486215220) (lf 5973286983) (lf 5973286983)) (node (lf 1876069) (lf 124805307678752) (lf 1876069) (lf 1876069))) (node (node (lf 11745222795) (lf 3342661) (lf 8560280130087163756576) (lf 11745222795)) (node (lf 91277957880799342247591950) (lf 138547391594616) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 43435743043599) (lf 1026922977675739194) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941675) (lf 1022435875286089788) (lf 1941675) (lf 1941675))) (node (node (lf 1677910037) (lf 3375473) (lf 1044938474623057980) (lf 1677910037)) (node (lf 34638307581975) (lf 1026938369496236060) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679371776148) (lf 1026938370838528086) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 679987) (lf 6789122472035066576908) (lf 679987) (lf 679987))) (node (node (lf 10738647182) (lf 981879285692973100) (lf 10738647182) (lf 10738647182)) (node (lf 139100906021037) (lf 1144008871808794668) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718491165) (lf 1022405085873045518) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139548161054703804) (lf 7674638246268285353998) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1646727) (lf 3326245) (lf 7674566195271317061658) (lf 1646727)) (node (lf 12416589993) (lf 1035941172919189582) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 9371864823832450269238) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798918) (lf 1022431475628900388) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715087) (lf 3178833) (lf 8560081975002093977638) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 1144008871808172060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071971074416656526) (lf 9371909871923351961676) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7315693645) (lf 1022438074846249028) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877013) (lf 3473789) (lf 972891875030270032) (lf 14563877013)) (node (lf 1107986125593821334) (lf 125352379449372) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441649815) (lf 9298194960918998990938) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 7674638245168773726220) (lf 8389599349) (lf 8389599349))) (node (node (lf 11208532131) (lf 95665565057029) (lf 11208532131) (lf 11208532131)) (node (lf 103366442483872) (lf 8486430111093989425198) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690001999) (lf 1022405086275698708) (lf 53332690001999) (lf 53332690001999)) (node (lf 1040505) (lf 6125012668180596998164) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 747678906165018644) (lf 1597573)) (node (lf 8412490009117514285188) (lf 98965107179572) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369543875) (lf 9372080992216517935150) (lf 15369543875) (lf 15369543875)) (node (lf 53332555800657) (lf 846759199962005526) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10403045515) (lf 3424565) (lf 8560027928508030550048) (lf 10403045515)) (node (lf 33538393350181) (lf 1135026961791287386) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 9298194941127789690934) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274537) (lf 1022425978875985968) (lf 7047274537) (lf 7047274537))) (node (node (lf 14161207443) (lf 3318163) (lf 1044931877553029168) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 927841584031383580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322190992) (lf 8412679181188222074958) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523735087) (lf 6493893502061884063756) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537319477275) (lf 113254932381701) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 837764096744439852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 1135033558257041510) (lf 14564384921) (lf 14564384921)) (node (lf 7986798679) (lf 7674737324360576057356) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1220741) (lf 3195157) (lf 990873288056487956) (lf 1220741)) (node (lf 127005875314855) (lf 927843786880041018) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211393151171) (lf 9371873829932193398836) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709823844512) (lf 1022425977399590938) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 7527046280383705464964) (lf 3473723) (lf 990879885126254624) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 1144039658134208517) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 963872582892437562) (lf 121509793800333) (lf 121509793800333)) (node (lf 893003) (lf 1022435875017654328) (lf 893003) (lf 893003))) (node (node (lf 10256777027746147745798) (lf 3211625) (lf 8560280143281303289912) (lf 10256777027746147745798)) (node (lf 101716973625493) (lf 1135019264605519900) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352149) (lf 1144027563506466894) (lf 14564352149) (lf 14564352149)) (node (lf 7047094321) (lf 6125012663782550487052) (lf 7047094321) (lf 7047094321))) (node (node (lf 51131384569877) (lf 8053293063) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 8412724198492798189612) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224362949183415074970) (lf 846753702403866636) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040507) (lf 6051252710184853962766) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335877) (lf 3490077) (lf 936831191234363414) (lf 335877)) (node (lf 3825541157) (lf 1035940071326973957) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 9298194940028278063156) (lf 7047028805) (lf 7047028805)) (node (lf 107598382910851810972958756) (lf 1022435873407041568) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1187857) (lf 3260743) (lf 8560081973902582349860) (lf 1187857)) (node (lf 97318524477583) (lf 139646903238776) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 9371981919621785370682) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958059) (lf 124807186989116) (lf 1958059) (lf 1958059))) (node (node (lf 2214797333) (lf 3359091) (lf 972891874627551294) (lf 2214797333)) (node (lf 101717107957927) (lf 1144031961552699420) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854576788) (lf 1135024762164019286) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007251) (lf 7969714092754625363980) (lf 2007251) (lf 2007251))) (node (node (lf 53328528777233) (lf 94566926450732) (lf 53328528777233) (lf 53328528777233)) (node (lf 139100905971885) (lf 8264961095818015064110) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103322218715) (lf 1022418280012775438) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089087) (lf 7674674275065304383502) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646725) (lf 3260711) (lf 8560009910810986151962) (lf 1646725)) (node (lf 1400875) (lf 1135020364721520718) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 8043744286519220420662) (lf 6107537483) (lf 6107537483)) (node (lf 131407277777063) (lf 1044959919126413348) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456909) (lf 3473751) (lf 8560136018197622521894) (lf 11879456909)) (node (lf 11879686313) (lf 927837185984806940) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412365) (lf 9298140910026889052236) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 1022435875957178438) (lf 7315497005) (lf 7315497005))) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 1044953867785846872) (lf 7969822190145161576596)) (node (lf 11511025036863824265240) (lf 139646433427484) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108004270019068102) (lf 8486529217773582450784) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389566517) (lf 7674674273965792755724) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013854883) (lf 1144009971790233646) (lf 12013854883) (lf 12013854883)) (node (lf 12349472928) (lf 9298122879135705120814) (lf 12349472928) (lf 12349472928)) (node (lf 69825364451415) (lf 1022418280415428628) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389599329) (lf 693635710636474388) (lf 8389599329) (lf 8389599329)))))) (node (node (node (node (node (lf 548869) (lf 3260675) (lf 8559982885914686996500) (lf 548869)) (node (lf 88253503491431971867082756) (lf 927840488345157684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 8486511175887282241582) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 1022431474555158548) (lf 1843297) (lf 1843297))) (node (node (lf 1646745) (lf 3440941) (lf 8560117997202043240474) (lf 1646745)) (node (lf 11745468587) (lf 1035945568885194757) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 9298140897932261146678) (lf 13758980235) (lf 13758980235)) (node (lf 131407143297191) (lf 124805710331942) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7674638256168252850316) (lf 3277145) (lf 7674737338654227218470) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 1035923578652311580) (lf 3959857203) (lf 3959857203)) (node (lf 6510223437) (lf 9298167931624653324364) (lf 6510223437) (lf 6510223437)) (node (lf 16980484269) (lf 1022438075651555408) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404368996933625331722) (lf 3539327) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12416639145) (lf 8412499018511429255212) (lf 12416639145) (lf 12416639145)) (node (lf 1108003719927611542) (lf 9298194964217533874272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007269) (lf 8117414146134136815628) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335435) (lf 3195149) (lf 7969786154746709934100) (lf 1335435)) (node (lf 30239724216359) (lf 927841587856785462) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 8264979113515059462196) (lf 1630279) (lf 1630279)) (node (lf 6510321697) (lf 1022438071759241238) (lf 6510321697) (lf 6510321697))) (node (node (lf 1155085) (lf 3506487) (lf 7969786161343779700768) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 1135030260326170720) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 7600977394952135344186) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121032745) (lf 124806381682736) (lf 8121032745) (lf 8121032745))) (node (node (lf 29139004497941) (lf 3424613) (lf 8117504237917893689392) (lf 29139004497941)) (node (lf 33538661720085) (lf 1008908577555300380) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761491) (lf 8265123242996786741326) (lf 1761491) (lf 1761491)) (node (lf 17114718415) (lf 6493920523659648335884) (lf 17114718415) (lf 17114718415))) (node (node (lf 33537051025421) (lf 123154228576284) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399648923) (lf 9371864818334892130348) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 1022395190134030348) (lf 1794139) (lf 1794139)) (node (lf 17114783927) (lf 990868890144440332) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 188423) (lf 3162391) (lf 936830092662407188) (lf 188423)) (node (lf 6715398561535624495238) (lf 1026922976333217797) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486430125394151096454) (lf 9371909858729212428340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843875) (lf 1044959918455324698) (lf 843875) (lf 843875))) (node (node (lf 9961448974183116652550) (lf 3350935) (lf 7969930276531855818784) (lf 9961448974183116652550)) (node (lf 8707709976289488437388) (lf 126451891093511) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 9298140900131284402234) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 103360737296444) (lf 811051) (lf 811051))) (node (node (lf 14429659287) (lf 3359083) (lf 8560181066288524214332) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 1026933971449659420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832836757) (lf 9298140915524447191126) (lf 14832836757) (lf 14832836757)) (node (lf 958547) (lf 7674539165976971395084) (lf 958547) (lf 958547))) (node (node (lf 10805797007) (lf 139647037456412) (lf 10805797007) (lf 10805797007)) (node (lf 68723570810909) (lf 8486529189186280128556) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555816989) (lf 1022435872064864268) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056411) (lf 8560009904213916385294) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335897) (lf 3293473) (lf 8560226081394077073430) (lf 335897)) (node (lf 11342766245) (lf 1144026464464650316) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 7896044233139708969014) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229124) (lf 1022413883442593828) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 2214731789) (lf 3457357) (lf 8560226089090658467876) (lf 2214731789)) (node (lf 1071953480082866318) (lf 1144052852877934716) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 114912858267791) (lf 8265069198701746569292) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023323630321834) (lf 124808529051710) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5973155865) (lf 3449251) (lf 936856480941473860) (lf 5973155865)) (node (lf 100617327796375) (lf 1144034160575987740) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 1008926171352268890) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 6936714439023520940044) (lf 2023603) (lf 2023603))) (node (node (lf 1297089471455625232) (lf 837765197128482862) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216672815) (lf 9297996778346138517550) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980386013) (lf 1022431474152505358) (lf 16980386013) (lf 16980386013)) (node (lf 140204511772910) (lf 990869989521604622) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 6936696429023057936404) (lf 286731)) (node (lf 88255274414894044227608580) (lf 1026919677798285317) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55530505183301) (lf 8486529190285791756334) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690051105) (lf 1044959918052671508) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1006739467) (lf 3408175) (lf 8117450182627737239578) (lf 1006739467)) (node (lf 11745452195) (lf 1135024762768031830) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 1008906380142968886) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 1022435873809694758) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 3391835) (lf 7674674293757002055728) (lf 1812127763)) (node (lf 12148170915) (lf 927840484519739420) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573321) (lf 9371972922318135263308) (lf 123709085573321) (lf 123709085573321)) (node (lf 1040495) (lf 124809066037336) (lf 1040495) (lf 1040495))) (node (node (lf 14698111123) (lf 95666571690012) (lf 14698111123) (lf 14698111123)) (node (lf 833265998702641304) (lf 9371756731943835041836) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691792317210438467608) (lf 9372081019704308629600) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523817079) (lf 972854491232059404) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597603) (lf 3162383) (lf 846758097967349780) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 100064484589622) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 8265060178308352278580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510223393) (lf 1022407285701640218) (lf 6510223393) (lf 6510223393))) (node (node (lf 81000833945388945089052676) (lf 3227961) (lf 846764695037116448) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 1035953265466703877) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 7896134307331279798330) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108541542600) (lf 846777891659677752) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10182836931263069331460) (lf 3359079) (lf 1044931877553291312) (lf 10182836931263069331460)) (node (lf 101716973740197) (lf 1144016568389681180) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698602707) (lf 1008919574282502222) (lf 14698602707) (lf 14698602707)) (node (lf 909393) (lf 7674512144379207122956) (lf 909393) (lf 909393))) (node (node (lf 33537319477269) (lf 125351036682247) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126003273486385306) (lf 8265105209906579554348) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 104576584825608357357895706) (lf 1022401787203895308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1144050110474928310) (lf 6493920524759159963662) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1237127) (lf 3293463) (lf 7674593214670058078230) (lf 1237127)) (node (lf 8486322024707295297670) (lf 102263507845178) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 9371927873127721943092) (lf 1646665) (lf 1646665)) (node (lf 1892579) (lf 1022418281220735008) (lf 1892579) (lf 1892579))) (node (node (lf 9961593105863866925062) (lf 3227973) (lf 8117540257918819696672) (lf 9961593105863866925062)) (node (lf 34637904994319) (lf 1144040758115811430) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 9298167921729048674362) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941731) (lf 936852083230507068) (lf 1941731) (lf 1941731))) (node (node (lf 14429905047) (lf 3506539) (lf 8560226102284798001212) (lf 14429905047)) (node (lf 34638441930791) (lf 1144027563506122780) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832672917) (lf 1008923972329013334) (lf 14832672917) (lf 14832672917)) (node (lf 974899) (lf 8559982881516640485388) (lf 974899) (lf 974899))) (node (node (lf 87971266216078) (lf 918828890909671468) (lf 87971266216078) (lf 87971266216078)) (node (lf 16980091067) (lf 1035922480349102124) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 1022398488803180558) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852565098911132447113276) (lf 8560036925811680657422) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1187975) (lf 3227941) (lf 6789122479731647971354) (lf 1187975)) (node (lf 11879653541) (lf 1026933971449659397) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 9371783759039157452854) (lf 14564270277) (lf 14564270277)) (node (lf 9003074083391570215076) (lf 124805576114212) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436088337) (lf 3440975) (lf 7674638259462424887334) (lf 5436088337)) (node (lf 3288719405) (lf 927836086473162780) (lf 3288719405) (lf 3288719405)) (node (lf 1071971074416656582) (lf 8265105227498765598796) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 893005) (lf 15234482238) (lf 893005) (lf 893005))) (node (node (lf 14563877015) (lf 3375485) (lf 972886377472131142) (lf 14563877015)) (node (lf 1107986675685277846) (lf 1135030259721961500) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 103367511432038389123694614) (lf 1026940569861783642) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1728691) (lf 6789194529629104635916) (lf 1728691) (lf 1728691))) (node (node (lf 1843361) (lf 981880385204600878) (lf 1843361) (lf 1843361)) (node (lf 12685090977) (lf 9371864819434403758126) (lf 12685090977) (lf 12685090977)) (node (lf 53332690034775) (lf 1044959917650018318) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523849849) (lf 8560226076996030562318) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 8117288049742616723476) (lf 1138821)) (node (lf 125905692598437) (lf 98964099989509) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940561512599404548) (lf 9371981913024715604014) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6510338129) (lf 1022408384944848918) (lf 6510338129) (lf 6510338129))) (node (node (lf 10403029131) (lf 3522863) (lf 990876586725834778) (lf 10403029131)) (node (lf 12550758539) (lf 1035947767908483077) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 1026920778652483638) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498665) (lf 1022418282294476848) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161191059) (lf 3539291) (lf 972874282441359408) (lf 14161191059)) (node (lf 12282388627) (lf 1144013269854748700) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322191048) (lf 9372081008709192351820) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7449927759) (lf 127558583386206) (lf 7449927759) (lf 7449927759))) (node (node (lf 981886983751221386) (lf 102258473926661) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576115755) (lf 9371765739143089799212) (lf 34638576115755) (lf 34638576115755)) (node (lf 12691900407449987383320) (lf 1135032458745413732) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800679) (lf 7674728317161321299980) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 303109) (lf 3293455) (lf 8560136008302017871892) (lf 303109)) (node (lf 127004935774371) (lf 918836587491065914) (lf 127004935774371) (lf 127004935774371)) (node (lf 127007083520195) (lf 8486430114392524308532) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709622460577) (lf 846761398985261082) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552835723) (lf 3359035) (lf 846764697184600096) (lf 112711552835723)) (node (lf 103915728511117) (lf 125353252028516) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960662733) (lf 9371873833230728282170) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108541313192) (lf 1022425979412856888) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 810731505810817156) (lf 3506535) (lf 101161378496568) (lf 810731505810817156)) (node (lf 99517816152213) (lf 1026932871938015260) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 9298194954321929224270) (lf 14698569875) (lf 14698569875)) (node (lf 7315529777) (lf 8559955859918876213260) (lf 7315529777) (lf 7315529777))) (node (node (lf 51131384602653) (lf 126452897726492) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 8265123224305089069100) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020867820241098) (lf 792710506875322380) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 66527500640313) (lf 7305586271203111387150) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 204807) (lf 3277083) (lf 7674674279463350894614) (lf 204807)) (node (lf 3825541159) (lf 963882479369502796) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 8486529193584326639668) (lf 7047028807) (lf 7047028807)) (node (lf 57731139018789) (lf 1022424878290599968) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13892706443) (lf 3162439) (lf 8560036937906308562980) (lf 13892706443)) (node (lf 91277957943850287122169870) (lf 138546787581959) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104501263) (lf 9371972912422530613306) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958115) (lf 990895278759051324) (lf 1958115) (lf 1958115))) (node (node (lf 2214797335) (lf 3408241) (lf 936856480001851454) (lf 2214797335)) (node (lf 93696104730989123407855654) (lf 1035945568885194780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854691476) (lf 9371972927815693402198) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 111830139851395718072385586) (lf 6936696424625011425292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10335993998) (lf 1026915281966759980) (lf 10335993998) (lf 10335993998)) (node (lf 12685058221) (lf 9372080991117006307372) (lf 12685058221) (lf 12685058221)) (node (lf 12839366271999406604316) (lf 1022407284896333838) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1139548161054572732) (lf 7969786151448175050766) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1187973) (lf 3162407) (lf 7969714100451206758426) (lf 1187973)) (node (lf 15637815465) (lf 1035941173053407310) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 8265069186607118663734) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798886) (lf 1022435873675477028) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456911) (lf 3244369) (lf 7674674288259443916838) (lf 11879456911)) (node (lf 11879702701) (lf 810743593928343580) (lf 11879702701) (lf 11879702701)) (node (lf 1071971074416623758) (lf 8265123241897275113548) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7315693613) (lf 124807723860036) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416458905) (lf 3506557) (lf 8560280156475442823248) (lf 12416458905)) (node (lf 1515577) (lf 1144039658134208540) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1135026961187274842) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131109) (lf 7969786150348663422988) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476967587) (lf 95666438078510) (lf 11476967587) (lf 11476967587)) (node (lf 12617973936) (lf 927837188803641390) (lf 12617973936) (lf 12617973936)) (node (lf 69825498701911) (lf 1022407285298987028) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523817057) (lf 6493947549655459119124) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 8560036929110215540756) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1135006071070359604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758963909) (lf 6863008549512073887796) (lf 13758963909) (lf 13758963909)) (node (lf 6510321753) (lf 1022420479572934678) (lf 6510321753) (lf 6510321753))) (node (node (lf 11476787339) (lf 3473717) (lf 6494001599448057430048) (lf 11476787339)) (node (lf 26941055082509) (lf 1144034161046044762) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 9371981917422762115126) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8121032805) (lf 936845486160740400) (lf 8121032805) (lf 8121032805))) (node (node (lf 12013756563) (lf 3342687) (lf 7674728336952530599984) (lf 12013756563)) (node (lf 1482805) (lf 963870381587218460) (lf 1482805) (lf 1482805)) (node (lf 1008921229322158224) (lf 8486466157483194499150) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449731119) (lf 639588117061419020) (lf 7449731119) (lf 7449731119))) (node (node (lf 51129505521691) (lf 113258757996572) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550600218) (lf 9371783753541599313964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509769) (lf 1144040757646000230) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 891789698342109196) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1351813) (lf 3227925) (lf 81370169196564) (lf 1351813)) (node (lf 100617059360931) (lf 963872580610506757) (lf 100617059360931) (lf 100617059360931)) (node (lf 127007486173379) (lf 8043744285419708792884) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709823778976) (lf 1022431474957811738) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 918828891447050372) (lf 3506491) (lf 87967238963232) (lf 918828891447050372)) (node (lf 8707709976289488486564) (lf 1144039658604183652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 9298122885732774887482) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 1022438074040942648) (lf 892971) (lf 892971))) (node (node (lf 84023517546404981246148614) (lf 3228009) (lf 990895278289043516) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 1144026463994478620) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832787653) (lf 9372081009808703979598) (lf 14832787653) (lf 14832787653)) (node (lf 663601) (lf 6493947545257412608012) (lf 663601) (lf 663601))) (node (node (lf 51131384569869) (lf 9060679708) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 8486511174787770613804) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020317460381850) (lf 1022420478901846028) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007707) (lf 6125039686479826386958) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598021) (lf 3178785) (lf 972859988790198294) (lf 598021)) (node (lf 7046766629) (lf 1035940073407561804) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 9371981916323250487348) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076771388835266596) (lf 1022438072430329888) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1140973581) (lf 3293511) (lf 6936804524210208047140) (lf 1140973581)) (node (lf 131403519221927) (lf 139646433427463) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644899552838074382) (lf 1135009369001230394) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859787) (lf 1044938474623098940) (lf 1859787) (lf 1859787))) (node (node (lf 3825410069) (lf 3424627) (lf 1044949469739221054) (lf 3825410069)) (node (lf 101717107957911) (lf 1008926169741606940) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1144031961552978006) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 8117288045344570212364) (lf 2007219) (lf 2007219))) (node (node (lf 1297054836503805968) (lf 1135001673023848492) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1135011022429913260) (lf 8486322024702932336686) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832853197) (lf 846754801915494414) (lf 14832853197) (lf 14832853197)) (node (lf 8523800639) (lf 8560117990604973473806) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1253521) (lf 3309863) (lf 8560036932408750424090) (lf 1253521)) (node (lf 3154485291) (lf 981902375571374166) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 963870383869182006) (lf 6107553867) (lf 6107553867)) (node (lf 135805324288199) (lf 1022413883576811558) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14026940557) (lf 3490135) (lf 936839987327385638) (lf 14026940557)) (node (lf 11879686289) (lf 963865983540641820) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 9371927886321861476428) (lf 5436465229) (lf 5436465229)) (node (lf 16980484325) (lf 1022438074980466758) (lf 16980484325) (lf 16980484325))) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750364184) (lf 1144052852273938460) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 972895731106496662) (lf 1026943868396666976) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564533) (lf 828739303558807564) (lf 7852564533) (lf 7852564533))) (node (node (lf 8338730055520019054755) (lf 1144009971924451374) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103366442483872) (lf 9371909855430677545006) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825364451407) (lf 846758100450377748) (lf 69825364451407) (lf 69825364451407)) (node (lf 1024097) (lf 7674539170375017906196) (lf 1024097) (lf 1024097)))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 6125039689778361270292) (lf 90119)) (node (lf 88255274378863047984037892) (lf 963869282075574277) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1008901982096457774) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051161) (lf 1022435872601735188) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1646761) (lf 3457325) (lf 972862187813453850) (lf 1646761)) (node (lf 11611234467) (lf 1035945571099918422) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 9371927874227233570870) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266394310) (lf 1022424878693253158) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1204243) (lf 3293529) (lf 8560181054193896308774) (lf 1204243)) (node (lf 3959873587) (lf 95665565057052) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 9371954907919625748556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 124808529166416) (lf 15906480301) (lf 15906480301))) (node (node (lf 10404369013426366930962) (lf 113258757996549) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416639129) (lf 783720901215895596) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 9371981940512506298464) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 846753702068322316) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597579) (lf 3244301) (lf 8117360107336654782484) (lf 1597579)) (node (lf 56628540203047) (lf 963870384875814966) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 837768494790950964) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510288977) (lf 124804636852246) (lf 6510288977) (lf 6510288977))) (node (node (lf 42333143965709) (lf 3522871) (lf 8117360113933724549152) (lf 42333143965709)) (node (lf 90673421238059478307651596) (lf 1135030260460388448) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301387) (lf 8265060181606887161914) (lf 121510062301387) (lf 121510062301387)) (node (lf 108807751456828358694338600) (lf 1044931877553332272) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 83417800140907063963435012) (lf 3457381) (lf 936845485825196080) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337380) (lf 1026922976333217820) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794259) (lf 981897976518230094) (lf 1794259) (lf 1794259)) (node (lf 17114718383) (lf 6789068428839538032652) (lf 17114718383) (lf 17114718383))) (node (node (lf 51129237069837) (lf 123151744991239) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399583387) (lf 927836089292013612) (lf 103916399583387) (lf 103916399583387)) (node (lf 52233044189211) (lf 1022398488668962828) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781975) (lf 8560280119092047478796) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 319495) (lf 3211543) (lf 8560226080294565445652) (lf 319495)) (node (lf 8486285992611741450374) (lf 1026922978548154426) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 8265123228703135580212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811075) (lf 1022407286104293408) (lf 811075) (lf 811075))) (node (node (lf 9961593089371192508422) (lf 3547567) (lf 8117504229121800667168) (lf 9961593089371192508422)) (node (lf 1433647) (lf 1135033558256893957) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 9371927876426256826426) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 882808887701962812) (lf 614443) (lf 614443))) (node (node (lf 12282159251) (lf 3391851) (lf 7969930291925018607676) (lf 12282159251)) (node (lf 9002857884217955877012) (lf 1035941170838618140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449541) (lf 9371927891819419615318) (lf 16443449541) (lf 16443449541)) (node (lf 958515) (lf 7969687071156861091852) (lf 958515) (lf 958515))) (node (node (lf 10805764239) (lf 783720902088310828) (lf 10805764239) (lf 10805764239)) (node (lf 68723570745373) (lf 1026915281094344748) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718605901) (lf 1022438071088152588) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056379) (lf 7674584203072756809742) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598041) (lf 3326241) (lf 8560280124589605617686) (lf 598041)) (node (lf 11879653543) (lf 963883579015348302) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 8264979114614571089974) (lf 14564270279) (lf 14564270279)) (node (lf 9003074085041039229092) (lf 1022418281489170468) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3288473613) (lf 3490125) (lf 1044925280483524644) (lf 3288473613)) (node (lf 1071953480082833550) (lf 783720896249823260) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405666967695) (lf 927853681478058060) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 124809065988158) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 3473785) (lf 8560226106682844512324) (lf 10268893333)) (node (lf 135801968320663) (lf 1026943867054456860) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 9298167939321234718810) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 738667311011233804) (lf 2056419) (lf 2056419))) (node (node (lf 10625756950164750401552) (lf 918829990421299246) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1432179320012849198) (lf 9371783754641110941742) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 139103322218701) (lf 1022435872199081998) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114808566) (lf 78071634313230) (lf 17114808566) (lf 17114808566))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 720657308400746516) (lf 548875)) (node (lf 125905424130211) (lf 1026919680013271092) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953832472922519257092) (lf 9371972905825460846638) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690018385) (lf 1022401787874983958) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1812045835) (lf 3440943) (lf 891797394923503642) (lf 1812045835)) (node (lf 12550791339) (lf 1135024762902249558) (lf 12550791339) (lf 12550791339)) (node (lf 14698504331) (lf 9298167919530025418806) (lf 14698504331) (lf 14698504331)) (node (lf 1908841) (lf 1022438072832983078) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3440987) (lf 8560118009296671146032) (lf 10134659219)) (node (lf 12148170899) (lf 1008905279020367900) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573265) (lf 1035940072535146572) (lf 123709085573265) (lf 123709085573265)) (node (lf 909391) (lf 1044959922616074328) (lf 909391) (lf 909391))) (node (node (lf 12550627467) (lf 98959536390149) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 6863008545114027376684) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987498008) (lf 1035953266674679908) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147495) (lf 990868890009976844) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 7674692292762348781588) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1135007170581987382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 918833288083767348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 1022408385213284378) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 7674692299359418548256) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 1035953267547095140) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 8265069188806141919290) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108541542568) (lf 1022420481854636088) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10268876947) (lf 3408231) (lf 891813885987242040) (lf 10268876947)) (node (lf 101716973740181) (lf 927853678659469340) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134467) (lf 9298167932724164952142) (lf 14430134467) (lf 14430134467)) (node (lf 909361) (lf 7969660049559096819724) (lf 909361) (lf 909361))) (node (node (lf 51129505521685) (lf 125353386082332) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224218816401005428890) (lf 963864886311043116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584816600607743361050) (lf 1022405085738827788) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121032793) (lf 666610814337318926) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1368199) (lf 3326231) (lf 6789194535126662774806) (lf 1368199)) (node (lf 1384489) (lf 1135009369605242938) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 1008905280631341108) (lf 4899528773) (lf 4899528773)) (node (lf 1859779) (lf 846764697520144416) (lf 1859779) (lf 1859779))) (node (node (lf 96216999387275) (lf 3260741) (lf 972865486751203360) (lf 96216999387275)) (node (lf 34637770711055) (lf 1144040758250029158) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 9371954898024021098554) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 1022431477239513148) (lf 2056429) (lf 2056429))) (node (node (lf 7896026202252887867526) (lf 3539307) (lf 990895278423507004) (lf 7896026202252887867526)) (node (lf 34638441930775) (lf 981902372551442460) (lf 34638441930775) (lf 34638441930775)) (node (lf 16443285653) (lf 9298167937122211463254) (lf 16443285653) (lf 16443285653)) (node (lf 811091) (lf 6125039685380314759180) (lf 811091) (lf 811091))) (node (node (lf 10738679958) (lf 927836090298646572) (lf 10738679958) (lf 10738679958)) (node (lf 103916399665325) (lf 9371981911925203976236) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555702301) (lf 1022399588314824718) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104127525053) (lf 792711603903922190) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1253511) (lf 3260709) (lf 6936696432321592819738) (lf 1253511)) (node (lf 12416524453) (lf 1026933973664432206) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 8486421108292781178934) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 1022424878559035428) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 3457359) (lf 7969786164642314584102) (lf 5436219409)) (node (lf 3288719401) (lf 1035922479140667420) (lf 3288719401) (lf 3288719401)) (node (lf 936862535504150670) (lf 8486466156383682871372) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 892973) (lf 127550328954942) (lf 892973) (lf 892973))) (node (node (lf 10805780629) (lf 3416479) (lf 990900775981645894) (lf 10805780629)) (node (lf 9076626847213796245654) (lf 1144037459110920220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 9371972930014716657754) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 792710504392294412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15100813457) (lf 1026916381478387758) (lf 15100813457) (lf 15100813457)) (node (lf 12685025441) (lf 8043708253324154880046) (lf 12685025441) (lf 12685025441)) (node (lf 53332690034767) (lf 1022399588717477908) (lf 53332690034767) (lf 53332690034767)) (node (lf 1040509) (lf 972855591146553358) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 720657310548230164) (lf 1204357)) (node (lf 125906229502117) (lf 98964972961844) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758931139) (lf 1135002771931463726) (lf 13758931139) (lf 13758931139)) (node (lf 53332689952801) (lf 1022413882503069718) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11476770955) (lf 3211569) (lf 8560280126788628873242) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 119854821228549) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140365) (lf 9371972910223507357750) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121032807) (lf 846773493613166640) (lf 8121032807) (lf 8121032807))) (node (node (lf 10403111059) (lf 3342685) (lf 990888681219276848) (lf 10403111059)) (node (lf 12550824099) (lf 837769590141796380) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 8043744299713359953998) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449927727) (lf 5903597691702104670220) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143888236565) (lf 102263507337244) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576115739) (lf 8264979109117012951084) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272279) (lf 1144039658134372452) (lf 15101272279) (lf 15101272279)) (node (lf 8523800663) (lf 8117450174931155845132) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 565253) (lf 3326223) (lf 936830091722735636) (lf 565253)) (node (lf 100617059377319) (lf 927843783054671877) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 927840487338524724) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709823844560) (lf 1022420479841370138) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 774698310208405636) (lf 3391803) (lf 8560136014899087638560) (lf 774698310208405636)) (node (lf 103915460010125) (lf 125352379449351) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 8043744288718243676218) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108407095464) (lf 936849884207251512) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1237015) (lf 3539303) (lf 936849883871707192) (lf 1237015)) (node (lf 103916265447589) (lf 1035940071326973980) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832836819) (lf 9371981930616901648462) (lf 14832836819) (lf 14832836819)) (node (lf 860241) (lf 7674521151578461880332) (lf 860241) (lf 860241))) (node (node (lf 33537050976269) (lf 8053293061) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 981879284820557868) (lf 33539064504349) (lf 33539064504349)) (node (lf 1126020867820241050) (lf 1022413881831981068) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 113643491687329514818043960) (lf 675618015739559950) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 139269) (lf 3375389) (lf 8560117995003019984918) (lf 139269)) (node (lf 7046766631) (lf 981896877879017548) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 1026919679140855860) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280644) (lf 1022425977802244128) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13892968591) (lf 3211591) (lf 6789194542823244169252) (lf 13892968591)) (node (lf 91277957943849737030778894) (lf 138547525812344) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 1035930176930496570) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056431) (lf 1022438074309378108) (lf 2056431) (lf 2056431))) (node (node (lf 3825410071) (lf 3441009) (lf 108857959956542) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 117655797940252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070428668052) (lf 1035945570093285462) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023669) (lf 720652910354235404) (lf 2023669) (lf 2023669))) (node (node (lf 1318945) (lf 1035922479140667397) (lf 1318945) (lf 1318945)) (node (lf 16980091061) (lf 810743598491795502) (lf 16980091061) (lf 16980091061)) (node (lf 15101305051) (lf 1022408384407977998) (lf 15101305051) (lf 15101305051)) (node (lf 1139548160517701820) (lf 8117360104038119899150) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1253509) (lf 3211559) (lf 8117288053041151606810) (lf 1253509)) (node (lf 15637881001) (lf 113257751363589) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 927841586850152502) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 1022438072698765348) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14026940559) (lf 3342673) (lf 8560118003799113007142) (lf 14026940559)) (node (lf 11879702697) (lf 837765192095219740) (lf 11879702697) (lf 11879702697)) (node (lf 1071970524325265550) (lf 8412697194487219961932) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389501005) (lf 1044959921273897028) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563942553) (lf 3539325) (lf 1044949469739335760) (lf 14563942553)) (node (lf 66524279136309) (lf 126451891093532) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 1144034160576233562) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131061) (lf 8117360102938608271372) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013838499) (lf 1135002771930857477) (lf 12013838499) (lf 12013838499)) (node (lf 12617973920) (lf 9298086850338686091310) (lf 12617973920) (lf 12617973920)) (node (lf 69825498701903) (lf 1022408384810631188) (lf 69825498701903) (lf 69825498701903)) (node (lf 1040481) (lf 6789095454835348815892) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 6789194534027151147028) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1144013269854748677) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 8264961099116549947444) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555800609) (lf 1022425977131155478) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 11476885643) (lf 3522869) (lf 8560036935707285307424) (lf 11476885643)) (node (lf 33538393350157) (lf 1035951066443415557) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 1135007169977974838) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047258185) (lf 1022431476434206768) (lf 7047258185) (lf 7047258185))) (node (node (lf 14161240211) (lf 3514795) (lf 8560172052492199690288) (lf 14161240211)) (node (lf 33538930286629) (lf 1035927976698888220) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008921229187940496) (lf 963883578008715342) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114718439) (lf 5682263784414951669772) (lf 17114718439) (lf 17114718439))) (node (node (lf 15944730714125) (lf 117656670355484) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178115550791936065562) (lf 8265060173910305767468) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272265) (lf 9372081023002843512934) (lf 15101272265) (lf 15101272265)) (node (lf 7986667575) (lf 8117504218126684389388) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1613957) (lf 3277077) (lf 1044916484390240276) (lf 1613957)) (node (lf 127005338427555) (lf 963872583764852794) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 8265105214304626065460) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709555343520) (lf 1022435873004388378) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 918828891648401540) (lf 3522875) (lf 1044923081460006944) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 1144039658738401380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 9371909862027747311674) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909387) (lf 124806918553656) (lf 909387) (lf 909387))) (node (node (lf 10256777044238889312262) (lf 3260777) (lf 103360401752124) (lf 10256777044238889312262)) (node (lf 6936804533563976614036) (lf 963883575726948380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14161584277) (lf 8265123247394833252438) (lf 14161584277) (lf 14161584277)) (node (lf 13577299093589848621104) (lf 6789095450437302304780) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 85837127663781805736280076) (lf 138547391594524) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 1008900882584829996) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 124803965501452) (lf 1810525) (lf 1810525)) (node (lf 1007675) (lf 6493974567954688507918) (lf 1007675) (lf 1007675)))) (node (node (node (lf 204817) (lf 3211553) (lf 82469680824342) (lf 204817)) (node (lf 3825606697) (lf 112158239719429) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 1135006070466347060) (lf 7047094345) (lf 7047094345)) (node (lf 130307766132933) (lf 124805307940896) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 2214731791) (lf 3342663) (lf 8560118002699601379364) (lf 2214731791)) (node (lf 792729753094504590) (lf 139647037456504) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 114912858300615) (lf 1144016568390189114) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 1044959920737026108) (lf 1859755) (lf 1859755))) (node (node (lf 5972893717) (lf 3473779) (lf 120952588042302) (lf 5972893717)) (node (lf 101717107859607) (lf 1035947767908483100) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 9372081014206750490710) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 720652912501719052) (lf 2056439) (lf 2056439))) (node (node (lf 10625756950164750401552) (lf 1135001672419213319) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 34638576148527) (lf 819750797746552878) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353243) (lf 1022420479036063758) (lf 16980353243) (lf 16980353243)) (node (lf 8523604031) (lf 7674692289463813898254) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1384593) (lf 3326247) (lf 6789194537325686030362) (lf 1384593)) (node (lf 3959791659) (lf 1008923973335646294) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 9298122883533751631926) (lf 13893214411) (lf 13893214411)) (node (lf 135805324288167) (lf 1022418281623388198) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879587985) (lf 3178841) (lf 972868784883220518) (lf 11879587985)) (node (lf 797232803100295312) (lf 981880382318559260) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5436465225) (lf 8412724216084984234060) (lf 5436465225) (lf 5436465225)) (node (lf 15906676941) (lf 124807858077766) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738724379) (lf 3441023) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308765289750265880) (lf 6715398563727063498796) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1108004270019068054) (lf 9298185957018279116896) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549861) (lf 8560117989505461846028) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 837768490630152197) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 981880384332185646) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418639) (lf 1022420479438716948) (lf 69825364418639) (lf 69825364418639)) (node (lf 991329) (lf 7969687075554907602964) (lf 991329) (lf 991329)))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 6493974571253223391252) (lf 155655)) (node (lf 88255274414891845003001860) (lf 981883683739484212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 9298167915131978907694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051153) (lf 1022438071625023508) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 7379454317793767374980) (lf 3506477) (lf 84668704079898) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 117655797940229) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 8412724203990356328502) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394278) (lf 1022425978204897318) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1543675923) (lf 3342681) (lf 936839988267057190) (lf 1543675923)) (node (lf 12282405043) (lf 1135002771930857500) (lf 12282405043) (lf 12282405043)) (node (lf 123709085573325) (lf 8486529206778466173004) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 1044959922079203408) (lf 1957999) (lf 1957999))) (node (node (lf 10404369013426366930954) (lf 126452897726469) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12416622761) (lf 9371729710346070769708) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769431) (lf 1135030259722158176) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007221) (lf 8560136003903971360780) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1335443) (lf 3260685) (lf 8560081965106489327636) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1026920779524898870) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 9371783757939645825076) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332287299617) (lf 1044959918186889238) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 42334217805837) (lf 3178809) (lf 8560081971703559094304) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 1144037459580928096) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793849541) (lf 918836586618650682) (lf 121509793849541) (lf 121509793849541)) (node (lf 128108608659657) (lf 1044959919931719728) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10182728842672787832836) (lf 3506533) (lf 8560226095687728234544) (lf 10182728842672787832836)) (node (lf 93091568025198314593337364) (lf 102262634922012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728707) (lf 9298140911126400680014) (lf 1728707) (lf 1728707)) (node (lf 16040714415) (lf 6936642381429482881036) (lf 16040714415) (lf 16040714415))) (node (node (lf 51131384569883) (lf 125351036682245) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126003273486450858) (lf 9371873825534146887724) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 104576584825608357357961290) (lf 1022399588180606988) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781943) (lf 1044912086343991308) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 581639) (lf 3227927) (lf 990873288190951444) (lf 581639)) (node (lf 8486322021408760414342) (lf 1035930177802911802) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489772093574) (lf 981883682867068980) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811043) (lf 1022408385615937568) (lf 811043) (lf 811043))) (node (node (lf 81605370723237347941498886) (lf 3178821) (lf 936836689732173856) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 1135033558861054054) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 8486511182484352008250) (lf 1695823) (lf 1695823)) (node (lf 109412288176133264657432618) (lf 891816086956720188) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14429642899) (lf 3441003) (lf 8117504244514963456060) (lf 14429642899)) (node (lf 9002857885867424645268) (lf 113257751363612) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564237461) (lf 8412724221582542372950) (lf 14564237461) (lf 14564237461)) (node (lf 974947) (lf 8117261023746805940236) (lf 974947) (lf 974947))) (node (node (lf 10403111055) (lf 810742499852582956) (lf 10403111055) (lf 10403111055)) (node (lf 12685107381) (lf 9298185928430976794668) (lf 12685107381) (lf 12685107381)) (node (lf 51133398229021) (lf 124803965763596) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 8560027918612425900046) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598057) (lf 3178789) (lf 6125039693076896153626) (lf 598057)) (node (lf 12416524455) (lf 981897977524863054) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 837769594302578742) (lf 15638012103) (lf 15638012103)) (node (lf 8707908163813707907236) (lf 846766896543399972) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5435957261) (lf 3539277) (lf 6789194543922755797030) (lf 5435957261)) (node (lf 1071952929991475342) (lf 819749693805658140) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 113813078204559) (lf 9298086866831360507980) (lf 113813078204559) (lf 113813078204559)) (node (lf 893029) (lf 124809334456382) (lf 893029) (lf 893029))) (node (node (lf 10805780631) (lf 3187075) (lf 936857580453101638) (lf 10805780631)) (node (lf 828762948696850582) (lf 1035951066443415580) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 103367511405016791359471638) (lf 9371954915616207143002) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 747674508118507532) (lf 1859795) (lf 1859795))) (node (node (lf 1319065) (lf 927837189810274350) (lf 1319065) (lf 1319065)) (node (lf 1432213954964668462) (lf 7600977388355065577518) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 16980353229) (lf 1022438071222370318) (lf 16980353229) (lf 16980353229)) (node (lf 17114808558) (lf 1044913185855356942) (lf 17114808558) (lf 17114808558))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 7674566191972782178324) (lf 286739)) (node (lf 99517413499043) (lf 1035926877187244037) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 1035923579860729902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338137) (lf 1022405086409916438) (lf 6510338137) (lf 6510338137))) (node (node (lf 1812062219) (lf 3457327) (lf 936833391197290522) (lf 1812062219)) (node (lf 11745452171) (lf 1144031962157006934) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 9371954895824997842998) (lf 1679437) (lf 1679437)) (node (lf 7047274597) (lf 124805710594086) (lf 7047274597) (lf 7047274597))) (node (node (lf 10403094675) (lf 3473755) (lf 8560136023695180660784) (lf 10403094675)) (node (lf 12550856883) (lf 98964099989532) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 1135019264605880396) (lf 123709085556937) (lf 123709085556937)) (node (lf 909359) (lf 124809334472796) (lf 909359) (lf 909359))) (node (node (lf 14698111115) (lf 98964972404764) (lf 14698111115) (lf 14698111115)) (node (lf 34638710399027) (lf 8412535047308448284716) (lf 34638710399027) (lf 34638710399027)) (node (lf 12691900403601495359512) (lf 9298194966416557129828) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147479) (lf 76972122685452) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 106501) (lf 3244303) (lf 8117414150532183326740) (lf 106501)) (node (lf 96218610196643) (lf 1144014369836744758) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821735768226848774) (lf 9371864822732938641460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890961569) (lf 1022413882771505178) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 81000834017453136196747268) (lf 3309881) (lf 7969840204539308245024) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 1035953267681312868) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 927843785873408058) (lf 130306155323589) (lf 130306155323589)) (node (lf 1049465172316979368) (lf 124806918291512) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147925139) (lf 3424615) (lf 936849882932035640) (lf 12147925139)) (node (lf 103915996995749) (lf 981896874993221660) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134419) (lf 9371954909019137376334) (lf 14430134419) (lf 14430134419)) (node (lf 7315726417) (lf 8117234002149041668108) (lf 7315726417) (lf 7315726417))) (node (node (lf 33537319477261) (lf 126450682527749) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126002723126591642) (lf 9298122878036193493036) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825607806998102042) (lf 1022407284762116108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121032761) (lf 7674512145478718750734) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1630343) (lf 3162395) (lf 7674638250666331865110) (lf 1630343)) (node (lf 2751782949) (lf 1144016568860000314) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 9298167918430513791028) (lf 5436416071) (lf 5436416071)) (node (lf 1859747) (lf 1022420480244023328) (lf 1859747) (lf 1859747))) (node (node (lf 13892722831) (lf 3293509) (lf 990879885260718112) (lf 13892722831)) (node (lf 91277957943850287122169894) (lf 138546787581957) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784527) (lf 8486529196882861523002) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941707) (lf 972880880249536572) (lf 1941707) (lf 1941707))) (node (node (lf 1253401) (lf 3285391) (lf 8560280145480326545468) (lf 1253401)) (node (lf 31339772698647) (lf 1008923970718318620) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854691524) (lf 9371954913417183887446) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 811059) (lf 6493974566855176880140) (lf 811059) (lf 811059))) (node (node (lf 10738679950) (lf 963864887317676076) (lf 10738679950) (lf 10738679950)) (node (lf 139100906021045) (lf 1135001672419835948) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057693) (lf 1022401787338113038) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 7305703364793423233038) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1384583) (lf 3309861) (lf 720660606935629850) (lf 1384583)) (node (lf 15637749925) (lf 1035941170838618117) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 918834387595395126) (lf 14564335817) (lf 14564335817)) (node (lf 57731273252903) (lf 1022425978070679588) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731956877) (lf 3490127) (lf 8117360117232259432486) (lf 9731956877)) (node (lf 3288703017) (lf 94566053412892) (lf 3288703017) (lf 3288703017)) (node (lf 8781587041621250719886) (lf 963882478497087564) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501029) (lf 127558583386174) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393365) (lf 3441021) (lf 8560280150977884684358) (lf 12416393365)) (node (lf 1107986675685179542) (lf 1035953265466703900) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415303) (lf 1035947769116541018) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 7231916387398939181068) (lf 2007157) (lf 2007157))) (node (node (lf 2617548835) (lf 1035923580867362862) (lf 2617548835) (lf 2617548835)) (node (lf 12416589985) (lf 8265069182209072152622) (lf 12416589985) (lf 12416589985)) (node (lf 69825498701915) (lf 1022401787740766228) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523849825) (lf 5903651739295679725588) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 8560009907512451268628) (lf 1335429)) (node (lf 6641602578041397330052) (lf 98964099989511) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311491) (lf 1144009971320422446) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510338081) (lf 1022418280549646358) (lf 6510338081) (lf 6510338081))) (node (node (lf 13624254603) (lf 3375413) (lf 738678303980027936) (lf 13624254603)) (node (lf 1417261) (lf 119855693889626) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 1035927977907241014) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047274569) (lf 1022420481317765168) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013723795) (lf 3244383) (lf 96763331985456) (lf 12013723795)) (node (lf 12550824083) (lf 918834384642424860) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 8265105228598277226574) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523735119) (lf 6124958620587021942796) (lf 8523735119) (lf 8523735119))) (node (node (lf 18143888236557) (lf 112159112134684) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665770) (lf 8412553061706957799468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384969) (lf 9372081021903331885156) (lf 14564384969) (lf 14564384969)) (node (lf 8523800631) (lf 8560172032700990390284) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1155205) (lf 3178773) (lf 972858889278570516) (lf 1155205)) (node (lf 127005338443943) (lf 927843786745823290) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486189767) (lf 9298086853637220974644) (lf 127007486189767) (lf 127007486189767)) (node (lf 1013430876934635680) (lf 124804905025562) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 918813498284261508) (lf 3440955) (lf 936836688792502304) (lf 918813498284261508)) (node (lf 130304812884109) (lf 1135032459349426276) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 8265105217603160948794) (lf 130306960629957) (lf 130306960629957)) (node (lf 893027) (lf 1022431476971077688) (lf 893027) (lf 893027))) (node (node (lf 10256632912558071889926) (lf 3178857) (lf 8560226100085774745656) (lf 10256632912558071889926)) (node (lf 103916265447573) (lf 112158239719452) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564352197) (lf 1135020364117508174) (lf 14564352197) (lf 14564352197)) (node (lf 860209) (lf 5903651734897633214476) (lf 860209) (lf 860209))) (node (node (lf 51129237020685) (lf 8926461980) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860085) (lf 9371927868729675431980) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020867820175514) (lf 1022418279878557708) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1024123) (lf 8559982882616152113166) (lf 1024123) (lf 1024123)))) (node (node (node (lf 204805) (lf 3473693) (lf 7674692293861860409366) (lf 204805)) (node (lf 3288670245) (lf 1026932874152804428) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 1035926878395613236) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280612) (lf 1022431475360464928) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7600842263877932630150) (lf 3227975) (lf 7674638258362913259556) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 139646433427461) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364581849158054887438) (lf 9298194943326812946490) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958091) (lf 103360737558588) (lf 1958091) (lf 1958091))) (node (node (lf 5972893719) (lf 3482023) (lf 1044943972181000254) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 1135024762163740700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269451923604) (lf 9298194958719975735382) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007267) (lf 7674566187574735667212) (lf 2007267) (lf 2007267))) (node (node (lf 53328528777241) (lf 94566053412869) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980091053) (lf 9371756733043346669614) (lf 16980091053) (lf 16980091053)) (node (lf 123709890977997) (lf 1022413881966198798) (lf 123709890977997) (lf 123709890977997)) (node (lf 9335178535360133824700) (lf 8560081961807954444302) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384581) (lf 3227943) (lf 720660609083113498) (lf 1384581)) (node (lf 8560118009301034123428) (lf 113258624122958) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 9298086854736732602422) (lf 5302231115) (lf 5302231115)) (node (lf 131407277777095) (lf 124805576376356) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805715085) (lf 3424599) (lf 846767993571999782) (lf 10805715085)) (node (lf 11879702673) (lf 918829986595848220) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 981896877006602316) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 1022431477910601798) (lf 8389500973) (lf 8389500973))) (node (node (lf 14564139161) (lf 3359103) (lf 990910671586295896) (lf 14564139161)) (node (lf 66524279119897) (lf 138546787581980) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804116066455) (lf 9372081016405773746266) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 8560081960708442816524) (lf 8389566565) (lf 8389566565))) (node (node (lf 11476983971) (lf 1135002772535476270) (lf 11476983971) (lf 11476983971)) (node (lf 12617908384) (lf 963865985822670894) (lf 12617908384) (lf 12617908384)) (node (lf 52232909938767) (lf 1022413882368851988) (lf 52232909938767) (lf 52232909938767)) (node (lf 1024121) (lf 6936669407425293664276) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 792714902438805524) (lf 1597575)) (node (lf 8412526040113757855876) (lf 1144013270325116980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369609413) (lf 819754096281436212) (lf 15369609413) (lf 15369609413)) (node (lf 6510321745) (lf 1022431474689376278) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624369291) (lf 3424567) (lf 792721499508572192) (lf 13624369291)) (node (lf 33538124849165) (lf 123154228772960) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939107644646129676) (lf 1144014369366933558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047258153) (lf 1022435874480783408) (lf 7047258153) (lf 7047258153))) (node (node (lf 7748434236364146507923) (lf 3375461) (lf 8117459201921619902512) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 100063611633692) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 9298122896727891165262) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 5903624713299868942348) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537051025429) (lf 117656804573212) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124557991190806554) (lf 918828890037256236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272217) (lf 1144052852273938552) (lf 15101272217) (lf 15101272217)) (node (lf 17114783975) (lf 936825694615896076) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1105927) (lf 3293461) (lf 8117450179329202356244) (lf 1105927)) (node (lf 127005875298467) (lf 963872583899070522) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 963869284357554228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013430876934635680) (lf 1022438072027676698) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1171471) (lf 3162431) (lf 8560172043696106668064) (lf 1171471)) (node (lf 8707709976289488486540) (lf 126451891093509) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 8265123232001670463546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 1044936275599843384) (lf 909355) (lf 909355))) (node (node (lf 10256777044238822162438) (lf 3309929) (lf 8560172059089269456956) (lf 10256777044238822162438)) (node (lf 9002857885867424759972) (lf 981897974504865820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832836805) (lf 8412697199984778100822) (lf 14832836805) (lf 14832836805)) (node (lf 974965) (lf 6936669403027247153164) (lf 974965) (lf 974965))) (node (node (lf 85837127663780156267462668) (lf 138547525812252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33538661785629) (lf 9298167914032467279916) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555817037) (lf 1022425976460066828) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072827) (lf 7231844330904412749838) (lf 2072827) (lf 2072827)))) (node (node (node (lf 335889) (lf 3244321) (lf 891795195900248086) (lf 335889)) (node (lf 7046832169) (lf 112159112495180) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 1144013269855305780) (lf 7047159881) (lf 7047159881)) (node (lf 134705812644005) (lf 1044959918857977888) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3288473615) (lf 3375437) (lf 846766894060372004) (lf 3288473615)) (node (lf 1071953480082866342) (lf 1144052852273938437) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 114912858300559) (lf 9372080998813587701818) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056395) (lf 124807723647038) (lf 2056395) (lf 2056395))) (node (node (lf 3825475609) (lf 3506547) (lf 1044956066809086014) (lf 3825475609)) (node (lf 135802102669479) (lf 119854821228572) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 8412724223781565628506) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 8560009903114404757516) (lf 2023651) (lf 2023651))) (node (node (lf 1297089471455658008) (lf 1144008872278605868) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 69823216705591) (lf 8264979110216524578862) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103053766861) (lf 124804099719182) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457101795695841518534718) (lf 8560136005003482988558) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1646737) (lf 3375405) (lf 7674638252865355120666) (lf 1646737)) (node (lf 3959808043) (lf 1026938369496236037) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 9371909859828724056118) (lf 13758980291) (lf 13758980291)) (node (lf 128108608413863) (lf 846767996055027750) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027071633) (lf 3211609) (lf 990883183661137958) (lf 14027071633)) (node (lf 1466419) (lf 1008901980485435420) (lf 1466419) (lf 1466419)) (node (lf 6510223439) (lf 8486511192379956658252) (lf 6510223439) (lf 6510223439)) (node (lf 15906676909) (lf 1044959921408114758) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738707979) (lf 3473791) (lf 50031738707979) (lf 50031738707979)) (node (lf 11511308765289616048152) (lf 6862972516317008347180) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076770979996205891734) (lf 9371972933313251541088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072821) (lf 846753699920838668) (lf 2072821) (lf 2072821))) (node (node (lf 55528357437477) (lf 837768495663366196) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 9298140893534214635566) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756520526) (lf 124804502372372) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162371) (lf 8117261028144852451348) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p36193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6462f82c514321c7412486818f463ba22b4c93112ae23e21acc2c50cda311c06081f9143228541ac85fb0bf217bc61a8c3f189a1c7c124814b0f5207ac0e8836b09d2033c1c285810b36021a1acc0c124820b143368c470f7607e40f88707044228642b48c350e3e09241ac83b10d061b14918922724561a02918c0c103f248c21acd2430e0e0d648d98c2507c2489a921c6d90d920ba41759236a4831e4c3cb8c57047e307a341c3b10cda311c38386830d031a0461246838cda311c3dd80c10e0e08843418b8904f6490462b823f183e48ac1f19226a4831c1c3368c470d062e2406081f90c8609ec92052278fbe489c16752418f761c1c36c86d507960ebc62e8b0f02f6172437b85ab247f1b1c48791b592ae2522340c681161d46ce36c86d5074d1a0e58783b10d020f2461246818f7609fc1f0817d23661f7a2b4c4c70fb20b143368c470f7603040fc81f10e0e1b6436482210e5208fc60f83e30f2e1f7c4bf880d111e1a0416782e905d62e242b482ba8d0309ec5c4827f184a1b6436a87ed18ba0f441d3466d818207e43368c570d061a04390871f0e3a08fc5ea8c35236a317a91ec305072d46d68da85fd0bea30fc626852b0b2a15e28dacc1f0f2e1ee48da87070fbe25ec40488b50a4a307c36b86d50b7605ec91d8191184948ee13f8305073d3ba636a87e48cdb3ba462e866d0daa28643f68c5f0e4a092491cc7a30fc948de15d8b88a4671fb462f47318da61b2439852298a561ea40a58582a36b1b6436a83e1184a06441d7512d989a30fc2ec852b0b653ba636a86c9142f1dfc2ee87ce818303043928c5f0daa1b243f687f518ba3134399c5e30efe1f3a398c77d0cc919e62d3849d121225e446f45698fda0f5c62e42ed8e761cd489540c19432488c12286830f4e1c7c38e8c3518be030417685fb0bfa311c61f852b0b050bb638e8c5f0f4e1a0c5ea82ed187e286450a87f5189a07ac2c181d1039a14bc296809900590d6636c86d504fe09ec6128b89061e0f241d342ed8e3a317c3ca87b90d0619e4383822105da0bfc1ac830f184a09fc1f087df12f625fc404880d116a223c1cb82cf07620ba41f942ed8e3a317c3ca87b90e3e30d438392310fbe25ec4bf8809101a242c4a2888f246e309413f9229059e0bac5c4873105da1b1c39b8eec85db134439b915681831c7462f87b90e3e30d4341867917aa0d243838221142e284c09a835d06c6052c61f87950bfa48cc06092310fbe25ec4be897f1012202c406890b128a23dc4479237184a09fc16782eb05da2e2477487310d8e13448ab912d0ad2117c0b1921e8e630ba436c86d50d921ba437587310e661b9c62e8c2d22b631541eb91b50efa12d43eb52378e3e30d438e8c5f0bfa1ee436c86d5075e06440bd8c470a4211ec2d752318db21b541f09230a46b24244bc896aa4671c1c36c86d5245248c661283a7079648be3f68c5ca45b255c447522b85d60f245c452298f7209fc1f082d50fbe489e447895712fd489607880f307f1488e1218721048d488602682430e42476290fc37d00d222b440dc94f103548761ff844285b7013433c82db04890d1e01d826303e2086a19ec33d0eb60d1a90dc037056602d290cc159021204940ef9217907248564b4885c830f14ac2da4185830e00240c2521381c6076a089c11302221db2908c309074d483e183836aa41b00e41838313026546063d39180a417118c2708516a4131d8c3b58578a40f00e40b78086a40b19fc23391e8a407192c34186e2a40307c410c51ff8f0e0d028fec6490c9a10828fdc26504c60aea8fcce55089e395a8fbc7c5050e1b8a8fac17708e647ca8f4c04d23d147ce0268267010d47c60878132a3df09741bc51ed821e05bc09951eb85061c1424086e2a3d3091c0158444a3cf013c2338086a1931cdc39d90c8a3cb00dc8ef51e38c961f043cf876ca3c30ad48ed51df821e0ce409951dda3b602dc38282baa3b700dc05a486992d221a28ecc263009a07c412351d7809a099412448d392ce234a287c50f010d47563db88b31176204c407896b122216a42d587430d721f2a8e9c7250fc546be3de847902fa46bc40988b3121247461ce87510b5946be42a88df235e06f28e7c7bf0df61df43e851cd88e2021a35bc6b70f9625ac40988b312b20e5c36187528d6f1adc35d8753072e256c4b188b6a39706448db519d8a4a17543e1919ca393220c47091930d8a127a8e3c5dd2381063e39384f48317062c0c7802ca38b25e445951c383ce05040e851c18f8646fe29285b28a3320244bd45138a2601fc28c51bd8ed616ea8ddc2910526460e8c185baa37310e401651b78f8a0a1c1e483aaa3271be48c951b58e060f5c15f51b3a32e0e6a8c7c6410ef61bcc8c751b18f8a0f2c3e886d1074d46be315849ca35b1efc381877f07ae1f428d5c14b0af946a618483448cc7192433151a7908e258441751a58f521db28d1c7bf0e0212043eb87590b71468638087d4a33f1f0c295919d890e16ca8cdc2152333192420f866aa32f25ec8cac96d1169464e05382a6a3230c0c1cb518f8402196a8c6c82b12ce23c28c5c6c712f646264b68944a30f1f043f35185860a0e724bbc97912ed460e298853300594606325872104821a2a8bfc403089145f63d187e8a2f717c423b842709a91ab613f827d17091aae35580850d59) (ReplayFast.packedGroup 6 0x46fc6234949a4ae31743858703171209f437d8c550c821c0461687bd0dca1b1c4a489571172243c8df8c4724ca0ee45875265a3a22c3a931c101010d47463de817d0b8e47428dfd25718ba1fd462686cf0d9a17648df5261918a22f292ec2f305bd2286450893192ae24c292bc7ed18be1b248c351b58d8e46d445c523d8f7a0f7c91e5255a38a25aa91cc5210bd6169a341c6430d0548ce36d87670b7148ae21386709f9b1f147e651bd88fa12ea8ddc46d010d2f5624085250bb616e2427c967109d251643088af903601a2455c85f12c222aa409c94512da23a2408c9050fcf246445742d18b2a18e2060c81310fd02d63e280b5183e204491c8c5e816b030405a8c5d24560f245c486f70f8a0b445ea91bb0e4a48ca168c70f07c6317c8c387e50db21c74391876318ae30d432182d0818302d462e91bd0f8a1fb462f87e70fca0304392871d0f4644045ea8c57044a307a915c0b518ba1f143f68c5f0fce1f9436c91fb8ec60e9a8ddc7e7246502d605a91a18bc630fe1e58c3ea31325243634c3f8f8a1f543e986d1245528663e2876b062a0c5c8d085ba92fb0c3c11743ab8f8a0a341d5490b851a1b8a484c7c5051a1c943f48763075d223e06a84f09013107c25d452992f2242205ac0b50dc21b5c62687c50fce317c2948c4d016a1b5c3e287e718be1b3c50c8a15032206243f78c5d07961f5437086cf0f8a0e9c3ad83150fa211fc2f440b5989a02d4149818d111d02d662680b51012223e4478c5f0f8a14a629483aa911f1f141d787630fc9202662691bb188e1f140bd8b0f111e317c3f385c30f7646f43e287070e461c7461a8c5708f613fc2d5890b101223a426a842724aa30fa447c7f5189920363bf855286ab1f1418783a6816b31348dd8c470f8a1b4436c8287051a2e2405a817b074a2c3c2e18355183e45f462f87ef18ba1f148fd435597aa1f141aa880b8fce317a1aac7bb237a1c643cb83e30fbe44f48ae897b2312202462e890b0b5611e42f38c2c816b0a345ea91bb188e1eec8de925718be1c6492e925f183e1e5c1f187df12fa25fc405880d113e223c1468bd524ae317c92f8c1f07c61e5c38c828704f246f43e283a905fe44f48438a1506aa07a405a8b0f03463e3a1aac1cd039e04d405f835505a60dcc17483f0a4bf1f1418783a8a4bb495c62f8c4d0a530f2c3f78c5c8a4f149c294802ca4b71f143f451bb8f8a286450a81910b761dac8dd92598f8a0eba8ded1bd1022317a8ded1bd24af1b6492b51bda37a204462f92578f8a1f9a8ded257187e204462f87c50dae1c8c61a85f7188e06448de83aea4af204462f87c524ab1e843f252538f8a064475452518f52052c1b8458183d607422bdc5810ec215ea90cc1952431493e244848500594936325871f087e1e94345524b88fa1cc23f0c7a10fc1492613482630cc9490e325864f0489250e40989430d8d222e36382cf128a25b444552418f961b1c4b58979128548de472891d110d48c63e283aaa45f1f143e8922b8eb60e9a8fdc77f0fa1203e4078910a3ef25b448551a1891600b223fc48308fe00b228cc519121546261e28b0ea25b1a3c3394fcd861e0eba774c64d0c9e00b2754c52b0b75238e4ab88e2916b17948d048938dda13ec23b888d814e1272408c7c50fda1fd462e8c4d079620441d3875b0bc61f4a408c7c50da2178c3ea47318e0a47da340c7c50efe0f2c3e8467583f20c3c12544c981aa0a3417142d58c921bfc8fb422f8f52052c1b540c18182317c117922e818308bc62e80c104c60994042807d0e0e1b6436a86c90442286439187250e3a30d45ea8c570dd2190c3408c1f0496008c01581f901ae110c16882d5184a1c945ea8723186a1b6436a84c885ab1e6c3db827f060a08cc1cb83b1077648da119c643116a22e4404880d111624b44a482d5046619d2264c3a724563f3488884d3222d0b463db83dd184a0e9c1d783b1079205ec0c88b89161e311c13d847b0b921b1c4a18949102620344b5890f0f961d0c2d6423389a21b1a118c811112508be06086d90d9247ec060822f0462317c3c9879718ae08e460f4231845e1e24774422f8182098c134873118aa1bcc32082650e0e08841178c5f0e461c9438e8c3517aa315c13d82eb24623aa4339892b125a24bc4098809101625444a2888d0e7a1b1c26482d0845f08bc060826304d21cc462a86410e0e088450c8231225a30d438f872718ae092c5ea9231046619cc612892f12c60f844469242a25b1b5c36a85fb0bfa17d48968c4684631ee40608707044208c460f823517aa09ec1198c2507c20bac9134233861e4622118c0c104c609a4132823107c60f7c5ea8c25046e0f2c62b923122a244ac14c90e484631ee4060826304d21cc462a86410e0e08843ef897d12fe202c406892f111e490c5ea823718ae48c4339422f83f203041178bd50462307c920823318ae1e6c13182690e6231543208707044248c49218673248f2234922c963125d49061ee9240a487030438386d90d9208841ac91fb97120f5c8fd466d84fe0b3a1acc27b05d60b3a060c707044203040f881f90cda311c3dd835917aa08f439387250476315c61a8c5f183e190c3c985fb0fda31749188673125e202c4be87df07be49068c48c24a4631a34347873118a9462636c86d507960e9a47cd1890d8d1a0e213867486b3)) (q (ReplayFast.packedGroup 6 0xd4207440d806a1032208c035082102b601780ac815f00bc05740a9805e02a2055c02f015502c601780b08277010c09d4139808604e209fc043027d04f6021813c826f010c09b4129806204a2061c0410185031e02080c68197010406540c980820322114c045045108ae022822a844f0114113422d808a08b2095c0310255082e019820a824f00c4093493d8f7a4612215c047085510b6023842c8853011c2144431808e10c2217c047085d19ce3218672910325b4440492192da248249dc979128d24ae4bc892a9007253c40148cd929e233243cc94f10f121b64a7886c904f253c413491d929e24f2418c94f106123664a788d891af258449d48cb92c2232a43bc96110ed211e4b088469077258441d48c592c2235a452c8c511492276462889c9113231444448fb923a23ea472c91d11c9216648e88589247255c8c4489992c6226248dc9631245230e461891a922b230c48a48d19186234249fc8c31281241e461890691eb230c47a48dd9186237248cc919127d230648c88c090f7246443d486f923221ba400c969100123264b488c890a325a442847ff92ce1ffa45fc967117d21ce4b388728ea7257c3a9494b92ba1d4a4a3c9590ea51b1e4a686c6903f252c363481d928e1b1a034c81f00d1205e40e8068902b205c0344807902a01a2008c8070021200e4018010900b2014008480190020042896c7090c8644b21cbc7bd072d0e7e3de839e87331ef41cc439d8f7a0e723e5c7b70f951f7e3dc87de8b571eec2d545af8f7616ba2d3c7bb0b4d16a63dd85a88b5b1eec2d646578c82195a32cc6410cb1196e320865aa5a3013c96852c38c9a4b0a3f0c7c10fc119d6026867485b7099416d522184c64882911c04d2445486e07c921aa4931924924521d809e4872264c727099122d63df88b49d531f0c75441878f86061a908c7c5242148061319200a3db00e48f6520584d248128f8c03923e147960b791e4a5b3024c8f04243809a090a122c04d0489091e0268246849701341254445809e1112224c04f0891110e02784428883013c2204447809e111a8bfc04f22fd1f963e087e48fd31f043f4517d8f8245f2124c04d0491086601d82188b6f1f0c2db45b58f8616d22ddc7c30b7516ce3e185b28b731f0c2dc51a38bbe468a3e9c7bf0fa502ee01b80ba816f00dc05b41fb8c9e07ea203c64d080d04ce01c813281af012406b468b8c961a2a0a6c04b029902e601b80b8817b00dc05e46658c921992334c6490cd11a2632586888d0f192c34346858c961a1210bc03b042d087e01d821e843700ec10d421d80760872210c03d08410e9e3e283a687531f141d443ad8f8a0eb2333c6490ccd19ae324866a8faf1efc3eb47d58f7e1f523e8c7bf0fa11f3e3df87cea5971edc9654bd58f862f52919c7c32465490e0269242a3fb00f48fe4fcf884e3f3a3ffc7ff00214b5e222864d080a1db296ac76d023e4b4a8a2c6dd05260a443b690af8a5a14bc01650ada28a42b431290aea28b18ac3149144a5a71b7436d80a11dd14b4626e840308854b3e379820105454b361879250a5971eec3dc8d76a593013c2bd52c78f261e546ab50b98a46155281ccf8d207206a485c52c58912034c05052c388ca11ac2034f47832a06a47a352c188fa13c295fd2b9004e04541228370a57b4af40d681b11e614af682381a91f454aee7aa900d036e42e295cc04b009a0dc2459c6430e2a1e6c45952b783d60fe2459c2250ce5030606088b2a56b491c1675191913622164ab8884a0d306747145067a0d2401c0ce8f4ea00b09fc8c84f4da0ce3d340ce9004a56714842fc85a891db255c47650bda07a3e440d490bca0db3cfc7a9819d20d93cfe0ca81a91e7d37fe6ff8dbd03523942958c3190ed94abe3de827f07ba0e5a956c325124b24944ab889aa5570a8c954c92312c6220a953d22d11714a961278e90a5174a2c03443af85ae0eba951c069251602c2950c28d05cd24be497896311d520ae4ab8924818b01044b3882b01894a7e02080c49033258440c806890cb23d40ee88c310c94a76491896312dd4a6e0b48086a53315c40e8529791fa210e4b38842a52b24c4487526f82e649ba949c56114c949e60ee9279108d20e64b48838a52349ec0f2528f97160edc5cd528d88ae164a945d273102d4a2642f81e4a50f041c09c4d21a50e17ac2f685ef1a414a1e9438d2f0bee353a943c5f90bf6345a942cd230bfa34f2941cd450be234a290ac5f30bea3452411d2151045227e4b1889ea5031dec4adc96312b61d4a480c961120149fe42d927d92ce20aa93dc90124f3258442f51bfa4f246fc6a152798bf217f46935277926222e293ac3dd194115a63cc85650ad219c2939c969104549c60ba926f81fa021a936c0ff010d49ae0218845027134fe2f78d3ea4d317e42fd8d18a4cf164c40dc0691036240a932c90112c223ca92bc04905cd2af6417886b92c221aa55dcabb157a021a8fdc0f5010d474e0bb808692231e542fc85210b52244448e88bb13020e6c35f87dea37f17ec68f455984ae080a2a8c5510eb21562616c317062a11fa50bc7c123a522f645e88c512251f8e3e0879f0e3a1f8a4a4c7c3142d1cce3df873291ef47ec3f1480b92c623da05ac80b016a3092409c70d09f61b1c40984d491df2474477480b8d9a1b24405925718ba1c04616894908f2) (q (ReplayFast.packedGroup 6 0x519610a86ff0575518e16182bf041e0a240165461883e155a9b3c6ff26cd4dd63e2937486af22cc1128935114a0d5aa2fc5130a3a03d427a42038642080a08bc14d0232045c3b6545d8852516e46e8834a8b31c8416f5457820e04a2262c6c90dae12fa25ec4c50d9e12f2432c0eb10ca1412a2ac31505220eb2a29c3790fce20faa28c66f0451513e37f8664a89b03ac944544b82d2099c1ae838aa893210c09b5447805e039c403465d8cba12bc210544581c600bc0218107102a20e4a1e54438da21b842605441835202c2a1fc4710a3950f60d48126a87704240ca8126a873019c031805f25234a442c5543791ba2132279c1210aa913b627684f2a813502443354358d6650ce04085a0a863040428e542f80f61682a16c4b50a3950ae09b800f044d50a623384468bb712042ed52c18e464b02a13c6c90dae1302a12d273015d508e4688840a84305d42d0541f8d1e3552062c08f018950762298818a8371e8c3f254198f4e1c841208686a82f0e1c1f8436f8f021f5a1b3c36f0ec60d9aa0ac275272d504e0ae81070ac204eaa08c5370a8a1db2a07c4e301ad5036498894aa8170c2c188838aa81321cc1145407a64a165428a411b82361db2a02c107024d500e1998132a803197c10d53ff8cc21ad29fec125001202a29fdc07d0d5d4fe61b0835b0ed94fde9d78126a7eb03d428b53f38212067409353ef86424fba9f8c093016d4fbe0328067040e04ac9f6c86f107d4fae1a781ef04554fa6045929f015649cc41653e7824a4ee409c53e58116031a9f1c09d03254f863b4875f06d94f7e24385baa37342bc9e58579028e46e29eec26b04354f6e2e285c9166146ee01e91baa7b317cc2fc8d5ea7af042c09b53d581be037485053d3811e4a7a9e8c0eb01c23ef29e7c45b1e0d4f3677c8e8b0cde3c329e5d0af0af94f263b5857ca31311848c453c783de080a9e2c2af04314f0e70583231cf134fe6a98d3f1a8d4f06211856aa34b1f1418791a4a77f0a347e653bd81ee02f29ddc125277320e442253b783fa464a9dac7190fbd4ece12d88aea7630c3c9d3917ca75f209c41e53ad851a49629d5c479093d4ea61208370a74f1b6492c53a58e061f429d1c30f0ed94e863c3876ca73f1c0c9cec3d70fa1401638c9004a73707f432b53998e3e1e9421f8684a72f11cc35a539584021dec32b53938602256a9c8c6c5073d4e3e18391fea71b0edc4ae538b87024db29c4c38107e94cee1e4933aa70f1e043e853858e064d363bf87d091ef0f2c9a688f70fa14e0e3d18a16a7031e041ea87d0a6ff0c44122537d85060b8a9bdc5230ed94de61008324a6ef105c25f537586124514908537387461db29a9c3bd02fa4d4a8d9c7e5230e1d8c8d953638ef21bdc9b15371812200b29b7c3c7230e1b64908536d878e0fd29b5c2f307ed4c763bc931ca6d31bdc1e282a2a6cf085433253658f36089445988a191420d4a9b1c3c10f954d86321879b12b54d7e18483a8a35f1c6c8d7535d852648c28cdc78323354d6e1469330a6b324ec4b54945928a076a9abc3ff0aa94d561828398a6a747541cc535181ee12fa9a7c267049123de36486d111ed4d363aa875b23661fa29a5c22521ed4d2623986b2a68f01fc21053458a46154a9a1c43b00594d0603d851ca67f0c241a0533d842a1bfc335533b850e0e9a99cc3090ed94cde1439330a66b0a441498526a50f12049435333884615e2998c3c724214cbe8e386cf12914cb6138838aa657008c18c532983ea085a993c0f505c54c961ff8440a5e7179497940cd851e033417153238bc61f4a990c26904854c7e36486cf09d54c761e187caa63710344688068a6331bec3be87ce883b1bf420e8662a62f17743e95315901e1d4a97bc6fb25ed4c4e3d087e4a62300a4221530f84ea1aba986c2750d654c2e2f18552a6130b8c172828b048d4c1e2b2880b12194c160b78132a6070a341d35235a46a16aa980c11302654bfe28385e50c7548d691a87caa5fb200441652fb9086201a97cc7830cc54bde3be86629013141c23e86fd0bc2202297ac6fd10114bce38087ce85ef0bdc17a8086929b16fc23c894c8bb7176c8e052f18e4a461a977c6fd0f06107c33152ed8e02177c3e7496789f2259a975c7a1142d0e6e13f839aa5d30f2c8e752e78df61cca972c723230d0e6e1de87cb24aa0e6a971c77f0fa54b86476890ea5bf1c043e852dd8e461f8296dc7010fa94ace3bf92b2a57f46544ae52b38a264a8e38085e70f9d4a1e2eb85b2a4df17542d952418f6e09fc1de9240a47709ac10f52398d921fa2915c47b0b4d489e17d82f9010d477e29585b2a3bb1bbc3e551d184e61aca475c8eb101615928d7c27b124513b636b84eca3130ffc22251858e461fa2119c71b0465460e2e391aea2f700bc951481388ee204a802c7b9244d19e63dd86788d6f1edc35b4f4786264afa2b4c6430ad13cfe23c91d092231ef448849798f86460a4b6c03723b925a63cc922a91ef1f0447b49678e2645ea4b1c7a9235525860d68f46875f1f141d7495f83563cfa4aec7bd20092566021928692af09c4937494f8f724aca4a6c7bb24711566019855886b31c3c1ac494787ba48ea4a0c16f23bd0e6e3de839a8cab190432a412580620492338c6430ce108260198208840b00cc10242078066081a101c0330405104e01a8412881f) (ReplayFast.packedGroup 6 0x86aacec71f0d0d50ee0ac943aab3704742928192ab330cdc8f65597812a025c37155958062079442e885f1072206400381269023164c408837eab2719842105591899e4a7aac7c2cd0185528e13194a2ab1b133494f555180625542ac5c03102ba116caa8558987fa19bc21555878bc64b8aac2c0ef23b5560e291858289cb00dc07b808689bf137c27286e2ab0311341fe8429081a13a646488d489cf139c27486e2aaff158409c528d80ba017c3d8837d10224a32abec10906420492abdc29b01595506015843b04890aa6129954085430a8435d82a8a7ff11b49ff527ba4f6162a32fc65f068d55e602284530cde205cabbc87b04554ece01981570086117c9d95575849e07bc103557384ea09b433254d3a772049a001c8d9115e000c21442d781d2534a04dc09b05ae035aab8c1ad2adf077490b8126a39b04048e6556d811e030a4afc95f1e3a0664793539d8e061d5c9ce556b8ac2389a490c657124224b2a20c0e3288155a678686111e25535604c8ee896cb53545b255679c7a189c71d54c3aa76530aab1c6dd2ac54f86025804d27c10c7e18f8e651d5a0c8c6fc556581ba378aab1c2c127ba0afaab0c7391cad557e3b3875708121552aaec55d283d30ce3378c32aab70544aacc107026d555e3af8769038a0dc2aa0c34b06f131563478d0c98a719243258c530d2a3152952d541254a39e2aaac323278d554e0b081591c095546457954f907a049aaa6d5151c15552e01d80370581551e36e87690c92193c3ab82bf05765314aa340a9811a02a29eec6490c9e4f72aa4c0ed01be378aaa3c341043555161a6834f1d05507e324864b283e354262bc68f18ad0c7e18f8dfd063a37ca18fc31f064239a2aa1c4b5016d550612d82551cc139b601a80331cd954fea9f81ab033237baa9fcdfd032a38d2a9ec0e301d63702a89d51316d14ff641c93fc96672cd43488b32aa5f54bc6dd81a91bf954be0d5952eaa77006c03580b6aa73539472155378672532aa9acf070c4e3c32a99c04500823752a98c09101ad54be0d78da49cf739ec75382511d2139ee12f82551cf554b670286271c0554ae4248138aa53395c0ca8e3aaa4f248c45c839caa4b0b246f555238e723a82a90c1ad1c455396324864b29c9547e0a981591c425454702551d8c621f3a94bc139252e162aa72d4e52a371a5434d8b6eaa33036c45755179206164aa8ac1652a29208e41181dcaa2b043409954cb8c92193ca6555138c92192c5b3869116c9544675d87b31e1135e634a869b1af1543e01080b6aa1b38c471583211bdd394e3298e52aa17054c09c5509919a2122a83c04700863872a82c0b72a07008409955018c52397aa7fc75f0ece15f2a7ed4fd0f5a1ebc75c54fd9d821ec478654fb819e13c2a7cd4f90c4e188478454f99e0618747804991931e2642a7bc39d0d8a16b2a7ac6490c9e09bc10d54f382fa53c62f585210b5147f695191fca9df18ac78349919cae189472c498f8c5218ac780498b931e264404349899312262c04354ed895a53ae2348420a98b00e4a6254e98ebe1da41b554e79cf2382c1908ec0a9cb192432594e396e21a3c5ba54e188d2537e07d84b10a395376324864b00e201bc35754db9e22397c0cd81ad298e390c705806d23e15366a6c8dc50352381aa6cc1ad03623692758ce650ca63ac2a6bd4d71cb637140d481971c0e524c71f54d7a9ae36b40cd81ad1b56524c6d254d7836206940db8e29292637c2a6ac68f16cd531e788819b298d50b607d942ca9a72064a5354d19e0e1cec75354cf82ee021c138826d0579533607d8514a99709b410d544582b20954a2252858fb2348494254c99c9639141908df09c4b3bf478585611c49531e7218f11035a06c47058dc9298b043ca61c0931dd153063ab87cea97f11ec2d554bd8202146aa5dc77d0fad52e6391917ca6cf1e149b354b78bf217bc65b4cb5996a17cc65f54b59036162aa59c8d9120552c61a394a3295f1bfc33154ad82d615c40a654ab890e13c2a54c5750aee1db2a53c85f03c552961338246a94707c410b52a38efe4a8aa50c0f923b5527e10d834704de1a1aa4ec31529370a441d3549982da04ca990c68b26421a12a4bc66b04de198a5f3c50309fe2f9aa4ac7050581524e0b891f0a92303fc08083f6a6a303fc9a8548f809601240e94a19832228640c8948f24b128663b58a18a91f1b84148829312f15236136821ea917155425c8552a70f0f3c9c353a18a464e824b4c64312d1522639a84d4a90f1c8c92d4a198b76123450c5485887e520e3d28578a51320649445253a4a6064437092588fab179c3ea5481812648c2a39c19107514e8e1e58354a6471f149d151998f06466210ac785042a2bd61e9833e95e709141b44895a4e62252572c77f26464bcc57b86eb160a51cc1d887330e061bec5728b010d360f2c57a827d07aa2bcc18182010cae24a4444889d05460c9417492b786e64adaa3fc94310fd51f6491894aa8f72394493547584de087a49dc301127551ce3b7947515fe51cc58087770ef62c1c57985e328ef0f543e95473a8ee2c1c37d9472a8f323b426a54778ee22c12a3ad4750ff62c1aa3ad4730df62c043b98b04a8e72c143ba938115e551c63e087a328df0c1c3b6546d84fa0e5aa35c701270151a60f88242a37b141c8de519b8e0a466aa33c763067d)))) (q (q (ReplayFast.packedGroup 6 0x1a6c6cc56b7a4b21b6437087e90ec216eab5ac1ab035e3ccab59c4790b595ac623e888ead5f03e405e52bb8d921b5c25d4c85990a58546005039a0724aec0d681b11e515ab6027843d00595aae36b85baad5348fc2d656a78d1e3672b52c24128b14ea63d393a8ad471a546c856a1813e024c260569f857e56f416e569d857e56f49be569b809601240e856998d5209ac33256979aea34e42fb8d5aad2b029ca3f56938d661992331d4970d66198ab48d689010a11b410b8664ad1f0d5436c917cad1b1bb4152568b81aa073ab44c66b292e085a447c727111d1b1e23c86c7124649844878f3ead0f2214491872d05495a1604980baad0709d423386b4a8cf1d54a335681851a48422dac0cf09d914ce2da85b70a661234016567f8a62122c2d9450f8a22143a95ac225256a59a2b3ec27f0e2a549e3de9526acf709ec96756798de21904100827b077e250c43f9192acef1a444595675a3025064b39c467088159c62959286a46b11e42e29234acdf1b243aa87e8acdb1ef423c89230e0e1fa2b35c7b90e3209fc1f089231172243c1cf87510b5951fe175827b28fe0a92a40c0a7077e3d8a04ac0bb012a5202917c703050e48ba490c6e70d1e2484b3448a18f36089445096698d1e22caa36c303076651b232bc77b117222dc41588990cae1ebc192566786e60fcaacac1592b2920460b18810aadf0564ab7557984aa55e2aa3c6cb2a8d000e0238002aae30564ab851458f8a451296bc04f25ad204e37588128cf311e433c564188b65902b1fc45f2c7d574608595d0a8271144a0955f38c1656faa5bc1532be532d6a5b8cb4a69309d49a4543588e650d21abc79b06ad501e2349406a6a717249a9521980624862b13c3052c4d594e2289652ac7b117cb1e563582b658d2b17c4692c5d49b6025926c95eb0e0457a561984e25862abec15b2af957f607095fcaaf70394abd558d81c25632ac8c0e12b21562622c9588aaff055cabf5555849e5552a8fc1612a3d530e01b94c2a87b0564a1e53e981b64fa2a28c25528a1080e12c8202a7b717049ed536b87924daa2c6c16b0b19592e233964aac8b09bcb22465d88e21972270c46709c1599623891d0a80309bca0055af82ea56baacfc26d2b3d579e13a95eaab2711b4ac955a384d2579aac2c6332b454f1e12793c6aac71b2cab149698e2625a29f2c0db27c94f1613593c4a7ab03849ea53d181da4f424acc15112b1251e3de8946928300e44a0553181225612a34c26328d1026e079809aa67b03bca9847858f0a4cf23eac7010fa94c962309324a5a3118c968522183e2488290ec4612439480601d9200acc71c9c06a82e6ac4f09f41ef8396861b0c34b1356618bf616aab2fc8bd0739597628c87de842b0c1c1c08214acb71e9c34551d384e2474a2c6c573029916262c480650b19596622d80ed100d595e07d80bcacab1e0c334454d923a240a29ec53d0a9a1db2a59d4b30b15594e2ae84cb0851594602181571031593e12a86532c9b07bc102564b8cfe110ab24c4cf0191591e36784f0ac8b198410d56438342049ab20c60d099e1412b1fc26102c62062b1ec1630f66164ab1dc0f92c1d58e68c68504ac6f1b6437084f4ac6b0c84095563381f612d49f856318d921b6415d486390de218a161c2c3025558be01e80fb0962021c00fc01f08414ffe13793feac5b03d406b411d81f604728e6c273239958ae04f809d0dc519de080827305f9138633b84e1088558a607f851cab7703ecadd5627861600b2b12c2730d69588e0808516ac4303d428a526d82ce49b299cc7c52671587e36286bf11da24c426a87350ce12bd61838af4a6b34c741809358ac3b193432587670ebe15e4b0dc4630885529e06e94a6ac3309b41f582b8a85f15442a7878723e10b9603f942e85bb0b9436c82dc85a71c3c16954bb8df652ea7e7c2eb1f9d585e187933aac2b0c3c981520f8702483ab09c3b50731584607b960f8126476a7f6cfed22e213348b554d3820e534aadac45507fa132cada560d82a25012b05c8af0b23240c2c8411d896202e208dc11d0235582624a81b72c0b022cb0256078d56466637e9198ac0b036c05555d38996574a2ffc6070b4a17fab01c1ef044d580600e801502e211bc04355ff88ca021aafec08f2b1957d607d95f4abf71eb42c955f988c6138c22055f791ba01a2afac0212b75550e07d9542abe706540ee42c3907e1f9c1bf42b985721b4416155f1827657bea1b842caa131e9c358541387fa504ca848410abdb05d427253fd83ca4ff442e55eb82ee0e2aaf4c42d09d313a420855e78cfe091a93dd27b03c557960ce95d4abc712e405b55e181ee02da32fc7870cbd577e42e95dd907250eaaedc0f723b557662588514abaf039c24980aaabab023405555bf82b256faae9c44f085157460a992790271556613a808686fb0554130813706fa1f9c42554d382a2534caac55cf8d9e13d2ae6c08b2b97036c94f55c98c560772ae3c17723e557162328440ab8720e4ae0c85d03c956fe0839570ab7b024407780b6ab7712c405b55b983d60fdaadbc3fd2b6b158c21455b384de479aad8c5250b6956be23786330b4156b6023941cab57005400e8086863307d418c55a98026006c04355a7889e132c28253fda4e64ff2ad2c4970155568e23780ff0a2910062008420ab430024055559f8656) (ReplayFast.packedGroup 6 0x3352243c487238d335ebdd8cd6af7b1724bd2526f8a4a49babddc7f719a905060a0838506d55ee606a888f031e142c2225333a6661352332c7830cc95ede0ba808708ca11bc27657b58fe23352987c471261d14be297819292c716542918962af6714fc26257b18046009c0c9542b908e21dca1557af8116030abd6c46b007a012407991d2af570accb1d54b781ba52dc93f956cab631754ad886372f5305b48f851c9814e1be48e453158f7625342909314af4f0efc9564f698d2208947b457a58a4217dc91548598baa56c20dec8b91176238c40788590b9a05f423c979f0b5618540de54bf8b8617b4a5f53ab8b8e4eaabaed75d057d5e8e94b80012969485e90b812aaec7041caa8492388f2248aa04c24f28115c6e379971a98631da461856ef88b25bbab5fc1a92d7d105e37e8416ac830384b20564981c25922a32c3d328c95bd63ca9762ab3f1b74b7a53958de64e52917c3d1245d07d60fa959ea3cf479c043804909d94d663bc9358af4301f435a579f88f216fc24e52ad8de64e5410092acaf3b2fe4608842717e95e6eb8480f303a15e661da83b917154af695e90cf202a06dc7ae5277a55e49dcb9c41e1860a078495757418bb25e643e797410eaa1b5c3f457998d921b3c3f487610b655e5e3cf8a16af2b0f4cadc57938fca461c3aa86c90fa1256e39b8e948d872434489895b24c21b0c1ce4233844a08cabc6c3b317a551de041978c8e031c041b747818f0251dab7dc6fb2df55e460609192af1f03540c7436f87aa0dba9dbc27d07724edabc6c07b0a2d5e2e1ee8bd6af131a6c5b95787870e481a957c305255d4f9e08393e6af0b09fc1cb57678f4a5d9abc1c3ff08414e468ca91f7272152be3c194ae974314949ef48958dd62e82178c89505e147ae3e1864b0e4247aa94bc157252d140628084d4aef71e1c2a7855308365deab09c17d2c254e469c885aeaf0307c4b22577f8dae130a614c50318515df62358556ad975b2c1024519aeca17ec28c577b8262021a98bc77f262d5de606a82f30e4e4df2bbbc1eb2d15260e93089831176203c29085f90fbe1af42d757758f4a4872bb9c5230b2a15ec2be87550f4a48742aa57718d2a25a2bb7c5dd263150260f79409040d5dae291976aaedb1774ad8576b8b2a5212bb4c17d2d67171cb595767887e160a32bc2010de6195abb2c7170bf61f7abb1c7170bfa1f7abb0c38d07b55d6e38c975aaebf0ac41fd575dab7a0b82158c07d00f60e2a155c2ab05621b8abadc71717e956e617995b8a81b190ca0688b2aeb3161431e574f86e65d3ababc16502995d561df827b05d642c2ba9c27f0772029c175839701825a32ba8c27f24a95d06ba087cea4ab0e5c92a87caae9f08841a9574d8d92509c26184690a355c0636c9700ae9709c4903574980f60bf2ba3c439080d5d163fb87f11b1551961799464ae871c0c44f57418eb216cab67c3b92c4d227e17996ce83c3089445b889f06a5077e0ef805d03c15cfe34a894724ee22ca28ac4710a295cf613f9722a8cb0a0ca32573b8902177c8ef5739844a1e329c3c3cf24221b449c3562bac56064ab9bc7f116d95b061dc827d0dda5b02b9ac6e705d64e54954d2a9259d1a163d38684ae67024caf0573186060ca2b97c2e906e60fe2492c201272a2494194572d8cae0e725cec6ed0dd62e72b95c0d50e4e223c37082e2ae530e74b93d1c5123d5c96183838106d15c8e38d847712855b9623d96e4ae4303540e8571f88ee23e2b8ed33d039d5c6e3489394ad1f0f1cb47571984fe0e72b52c28305e65a928a3c4fb228d5a4e3738922842f085cb489692acfb190cb3e51ab84ca0bf2618c7570c92480419f4c2b986230aa189c7a90a5646aa188c31106250f663c0870307b21f42618c4fb18615c5e05d9685012e16e2b88d7110db6477a197c32f0ed95c568ef86d70fc15c463e1852b0f525c42b89c03b00720d12b88c78128dd222e3218715044a222ab87c0d505b94b6e2ef92daae1b13dc447570b84c6091228cc51924555c260e881cd0132035ab83c47b235d242e04580db01591f063e0872512155c163e0872523d55c0e3ab87d0ad6f0644b5b57018f42496ab7fc47d097d4eee0838151277524ee0da8f368f231e4449d526b9002054493556fd8df619aab7dc03d007619aab7cc6430e2611ec49156f78f4e0da2b7ac75f061e3f340c692b903123ba28a2c7a922893e360538f8cade71b6c3b6560b88be582ab60d6c107391a1638f8684ade30c343b656ef8ca6103ab76d28b2c095bae3ac85b8add306747ad56e788ae582ab58c5072d615b9638d892290f321e443056e3809a013c3454227844e21e4424486390c6081ab70c17b27610d661128358adbf05ec13c92588f1b1c2434a878d0ce55b7694f96dba4fe07729ddd3bb026d16de24385b6a56300a401592b0adb314ac3b644178056105cb444313862600b2b6bc17b07395b560498192ad075064b419180a9ef14a48e294f6ada703acae856d18a5216b2b67c2832d3e5a7491082baad9b246c40e56cb90de2012b64c71d0f3e1a1aa26c81928995aee23e96baad8f00ec01b82b8ad8b11ac31b56c38a0e11f426056c18e9e248a9c9c791272542c605386f9054940be23b849e9f0740bc7c181a921615afe0da81b721610f361438309079a0eb2b5ec47b0b5d5aee28384f0ad73)) (q (ReplayFast.packedGroup 6 0xe04b92833f239e48021c9c683228e2ef41d58cc907260e543a58303189a1e1c1828c8b05fe221c45d83d507020cfc0fe82a305d2437a8a3c3ab19920c0c1ec8c4c8e970eac6648303189a1bb43748bbd07b2361a341c3ab19920c1464589091b121e8c1818c4d0e9624cc9c18c050e1e46143f19725262634ac6c082210d06352a484c3ab19920c0c62683051916260438587ed1b0e4e0448486cf238e358a87bd7cf1b11437e1d58cc9127a5ed4645497787761bdc13e88bb12e617240be87cb0e8a0e72484c3ab19920bfc3a583030fbe31342fc8381045e352a44fc6410de211dc40f47c18d161a1c20196728e7f05f45b4467587ba4abc11292a7059d0eae39f87c126be2424626873f0f820eac602925f1916360411294550496227c33a8bbd12ee43da7c6c27507152a863c394690486099c19f4a9f84de0862484c9091af61cfc3e09455113e19d45de83a924621d8c18486d9293e313410090df12ef0efc5b449098e7e1f0492f83ab0cea2a8454f83a9061251541d492310eb61d8c18b86d10db20a4cb44932107fe00b23e0c73f0796361c3e0890924691f064bb8971245a1cfc44f8675177a30143e08d8927621f8c64583591b0125de1e38c4d07965c1c6c3488b862a0a4492c47c187961f0239fc6bd0322358a35ec6bd1b1205ec33a8bbd0f8a23dc6c386f7111634045b485c912ee0e8c1e38c4d0e7e4d8c4b8896b0a52451c3aa87611f19451e47b8d870b9219d45de86f70f76451ca4385ad08f634aa7c6c5c90f761db48f187890f421e8c6c08d4b1916190c290935892ef23dc6c38675177a2da41e2889f15422a7ca4e8f8d12ee0c24b47935b2662322c602933523c63604125934a92ef3e34a4e867512ee1bf420f96889f1b1e1c3c1897691171af46c488f71b0e168c2e2848f113e19d45de8b692d0a17a47c646bd8f76227c33a8bbd15422a7c35e85fb0bf234ac6a58189031a3ba45b487c125463404b4286f9014e11e43bf8523234a322c1e58f7f293a0efc9278c4d087e5a049988d81180a09e4175888aa28b4a8c68046bd8d7a2da24bbcd7b293a227c33a8bbd189a08741e0820121bd1cfe626889f0cea2ef43278649043a35ec1008e6a8d7b05ec44f86bd1b0e0f2c9518d010b8e11e42d5880f13021dfc3e886d10e164e8cbe987de8d7b227c33a8bbd0dee0f142e486bd12d61f2c9b187430e7e31342d4935b101e30144c093b48d7b14a44bb85ab0b521af43a487de9ec71c4c341489f9ec631349ad8c05113e361c8a28c8b07c64dbc6c4514596d20c24bdd8d630b9259740bd933104f20f1c3c38675177a2a8454f968f070245146c4833f1a9607f44a7890f07e6221417493689ec7227c6c387791ec60bfc1878c8b24ba3624b30970795422a7c50c8d630ef219d45de83c10dee5f543e5566195422a7c50c8d630cea2ef46c386f70f6e25c44b7914726c251ce3f18d80a4bb227c3e0448b8916101a7b1caa1153e3d8c50c8d629ec72da433a8bbd113e361c37b87b70b924d8c4b8896b0a523d8c64587ed1b1252e48a38d2b08f65b842d64f63913e361c33a8bbd16d217249b189710dee1edc7b191472469472e23d9660a28f14846a5874d25d64b7460297071a553d8e180889f1b0e19d45de8b690b924d8c4b787790f6e4d846c08f630f2e1f8c6c44f638f6e19d45de85c926c625bc3bc830126c236044b585290dee4d6436087e30b5a36240bd83e3275a301244fcaa1153e0f2c47b949d1b121ee444f8c050e320f8c64593a324be0c3ca39818d0da206240169387189a1f5433a8d631a0211e45de8b69063659e46bd877d1ec5227e1e5949d0cea2ef45508a9f2d024c0c1d58c4d0eb60c5c0c68b69005a0efc3ea8d01012a029c44f86fb1ec71064b44489f989a2ef46bd821d04023d8a33ac6751af6227c6c383d1239d44ee2e886f5263930b6392925c913f2da499b8c4d2c2e322c8e58d63246a17243db87e3262636046a586430f36148437493588ceb0f246168d890cea585c64591cb113e44ec602489fa396358cb0b8c2d1b1219d444f97790e0634ac6c385fb228d44ee6b18d0116d2171c99b8c4d07c648bc6c385e9078644ea91ac7ed1b11451e143923102f619d468086f1266e31343bd923507862da2616c6751a0223dc6c38b690ba24cdc62683c326761d8c8e594870bd234ac28991468ceb19d46c487d50f831fb46c3467596d24cdc62687d51b0e0f0c143835519161c143288aa1153e4cec3b48c2d0e621f0438e8c050cea3604355868f044a43e2bebc09300595f562e48b68afa71e5c64556d98f865b62971c3d725c55f460fe8121065123a638984270c86207447c924511d25226a448968af9f4bc4a0d8c0507ba322abe6c1cd01320742be5c787007600e41a154fb8a1253ea941cd21250551c63c3917d0da651c2b55d6ab0fd1490638d85c908f64902be3c6412f8d5cf63de973caf930f1c1d6443f8e3e10fcbb381c709e95f1e37991aeaf8b1d643aa85789157057c0f288ab06f15f0e13e893caf830ef45b44bdd97ba0f7c5f056e584fe5b92bdfc86d11595eee1e39472af6b0e041f953438e3e08fc27884eb01a64d0ab2ec3c7075155662fc965d129d336634a868f1b25335e232844499ab11c4aac46798b8e19e2663ccd5198e335c39986c92f6a461c66c46798df2029c33c4cd58ffa) (q (ReplayFast.packedGroup 6 0x1f8c6c0830f24a62b4454b8ad90fde258c35e4d8992fa4b3413392431b0f148c3bf91a49b0325f4187814b07520fac0e6480d8a4620326b1c967125e25a26a5c6c92b9d34ae3d0852b18091e7e38e879f2dc5223e232846f09d514ce44786f72f1d062eb3f818b0a65340601d95b288831194a56857100521102664c2670485322e094800f040d31360c8885889bb49bc36d86e10d9e16542ea88590a561372602c04b009e160a26ec4dd0aa615443c18c04985b4bf494f44dd8b2a59c43e1951523e256c42bd807b09b930162ca81872ce214ac200808308c247c4be28552977b0644b5b87630ed65aaa5b4c1a901165b7226ec4632416145c26e86e295eb0d3c1154983809e57fa4bac0f90202510a484c47d082a5d1a451c3092cb9227e90e857a8ceb1c5433a48918f2a260a443c5070fb7178431d474b87aa561a39fc27105f91afeb84979b05620fe2336c1a91efd126e3f7838e875717e4290898327220e7c4bd86bf0fbd0d4e1ee83050cda4abc1a982e90762599a1ccc5212d790e5e7c5860f1f1d0e3e1d58cc9072e43dc167c2cf1b0e4a8c5b483ab19921cfc5de83b9072e0f7c64582cf1b0e0e646b1838f11ca340405386f90efe177429284871a5611dc28984fb093610242a7874b07aa5c447c082e501791d2e1cb83ab19920f7c64583991ac60b3c6c385dd0a4a1dfc5b4873f177a3404053838f11ca1be42438d2b08ee13ec24d84090aae153c0b8920d0a260f84602951523e204cc9d481870b7200846c0917f1a9602ec2138f98872f0b3c6c383991ac60e5c97682cf0efe361a1cbcd01059e361c1cc8d630e7e2ef41cb8c4d0bba1e021cbcb69014e0eac66483b904fa0b3c6c3838f11ca51b445c88852d1a464c39d81fd040235ec3be86fb0cd64c6420485bd072d1cfe1678d8707321b146b146f788c61112362c70312910b3e5b483ab19920ef491a97cf28364bc43f18c8b180a3604957827f117248b449882ce8d6f14942dd45df8f323d8a246c7870f861b6c24696f089331f0cb7985ba83c31e6c0f04481a8da465cb7a4399873236242408d870bbe0f5c5b48bbd0e161bb424c91448bbf12046c383991b121f54680870b0dd62da424cc479073236241d58cc90f7a0e3c407817d2ed2171c24c874d177a09f41dc86c68913122406984f48a3f1904b4943998732147c2ef93131a95177e1c7880f0756332429085f70e7e16ba28fc4811b0e11e48a24481afaa0eac664851f090231341db877906062da40be86b724c225d42ef46b7871e203c1d58cc9073a1aec362827f093216b46028d890a424bac6a545df8dd21f2a28fcbbd16d248d437b83ab19920eec13e838f101e05f42e4851f191652e4695847b0e1a16b43a687512a4d147e1d58cc902fa48d41dd827d127a22e491689312f9e1f8c9788d81059e3012250c74d0e821d1c3a786b689330e3c40783ab199216b48e5874d1a5659acbbc8c048903120468084992469120691a8b690902466c6bd44818b920eac66486410dde1ddc97284811a56352c92092eb180912661d58cc92f82171437a83ab199212643e5896b0902352c97592dd0fc630146958d810c865cf224cc3ab19920e3c40787432ed22da2240c38f101e5e941ccd2e51a550e5e25086b909310e4e32586490d610e3e1d58cc90726361c1cb83b7189a1e1c1dd8bbd0fda36241c7839919160c1c1c08af50f460da410782110fc609121ccc3ab19920e3c602827f0726361c3f68d892f9e24cc4489473059f1c3c45982250e6e0b3a1c7c3ab19920e4c6c387ed1b125f3c1cb83bb177a0ec41c788a305e60a0c50b938307e630b43c4974f19150e5e1c98d870fda36242408bbd0a3e30141418c2d04420e641c7893311760eac66497cf142e1f8c1cb87550f1236048ec86bf0ce644b4346944f1af50e6628f83991809147e1c788bb0756332428f978489030e3c45d83ab199209f41cb8481180a147e1f090f6890322ec1c783ab199209f41cb83991916589c87b43998726361c9c1923487272da41c98d89071e22ec49383ab19920e641f083df180a322c3a58c4d076a12046b1817d073a09e435d827d177a1c0c1eb96a5273e0bcc8e78d810ede0aec6bd868f273512065b483ab19921d2c62683b5072636241cc83e1180a0e3c45d8909073a05ec28f92ed0902177cb75451f8a3e0f5c5de83ab19922da43a58c4d076a0e641c98d8907c2301448488871a02464c100976f1af5147e1c783ab199222ec5b4874b189a0ed41cc83931b120f846028909073a05ec3ed870b0f7a473c96d8d7b1a0219043bd889f0ea634ac28f93de92130eac664827904fa2ef438183d705e6473c96d89088e970e4c6c483ab19920e641ef8c8b16d2221c3a5439996d20e4c6c4888711760eac664839907b21d2c5de96cf19150e665b4838f11760eac6648c4d076a584ca36839707325e146b18bbd04f205ec602870307ae0bcc8d191cf12130aec1a3969e8e970eac664878707aa0c1c1c083d928d60cfc5de93b71a011a0e13e83b923250e4e5b4838f11760eac6648683189a0f645de827d07720e4c1cb468391760eac664839328da2ef41eb979287270eacbe78cc8871f0eac66482ff06060c146268c8b07260e3c4848d890d06361c1cac3d907291a0e1d58cc92f820e4e1d58cc90d060e4c6c387ed21ed0e563d1878707aa) (ReplayFast.packedGroup 6 0x1fdc604873318311f268f1875724be04845668e910d96192c3e88d810f9233ec3fb8d9d1942089460c4cfb9b36327c1128c168f93478c76e8121159a548c1dd87c90bc233eca92cbd10fee2f4a67dc6d30dba1b2c179975c8f93478c76e87670eae154c78895370f9233ec5e955018da61b74a8055238da61b743b493032a030fa416f54edaa023c32a6ad4551ded510ea218e54a94b131c90e53cfa79e117c22e8f00a79f4f3c786548788a6114478654738c921934a7654559e0e19bc74454439c8e19bc72f4acd8c96193ca524a31a7f64eb24fdca31159a08944fd543d86aa397a9fdc189031a3ba29e1c6cb0e654edebc58c26a61f1924325930ea76304843b486490c9636146bf8c09191e31441128e831cc20f741008ccd26762f021ddc3bb19be0f1459543bb87760ee45bd539b91120a9a9c8d3952e4e51b29bac47326d141a683481a9032e37ba9b4c27307254976324864f24b94d7e05391829a6b4a3c69a8c60a51f4a3c1e083bb184d4c2e324864b04ea4c2a9a5d48b08414c2e23686b0a5fb36b4724829b1c894bce10c8335057d4bb61348244a57338ac717829b1b5541a68348df0a43f09949214ef59d4239d414d8dc49d0b096412e8e629cdb12c42104e539df6188477b4af38c9619342b88444916339843298e8486db178421043559ca63912090d25f02410b5eb538d9682430b5c8f1812106361d7c3b4864906d60da41a3951529cd04868f182d727c21d7c3b4835502420f5458988b107da397c1b5836d2a9922c63278121273a19241aa83d5043a39e45c586d30dba3a9c175829b17ae3724a9882e282430d5409086d30dba192463083d317a622c475382eb18320b7c17192012a6239e414d8dc8916304845bd8ae105ae4f843b4875707da0ab472f83431b3e531c2a194fc86ab0b5c090875f0ed2192c32787571cda318419f8ef504220d541798af286ab048436e835519be3b7416b93e12a8e22c277ac2d70ed21d7c61883689cdb1b2cb8142d782421924365864b0eae0e04355925f05ae318462f87d1273a2e2ca658e790eae0fa4a688ea70ffa0a6c6288dc925e6595a16bd25f0c961924355838129960e141c181210ebe1d9c36e87690d961d5c73683eb07d2397c95c94d11d4e3bd49ce82bd16f62b846c0962f298e18b416b85549deb0fa475383eb1cbe532c73c86490d961d5c69a87cf05ae382c77a81950352390cb198dc89deb2bc41008b7285af532c73c82570066150ca8a854b1e1a547c7138ef508ae18a402182d69cdb192c32486ab24be0e04a658e7902421b74365875706aa3b749e18cfb0fa234d66cb820117a533ee76e86dd0d964e741608ae319be5314458ceef0722390a1bdc7f719b90db6327864d032a06a47218dc90126045401b802c83db06ac0d98e0b0a863c42090c1210f8e1b6c3b386490c961aac92f8d811e1a34d43fb81ed1cbe18bc78885b30b9235d20f6d25f0c9619342ce8595088a3bfc36986db15ba2b646cd8d5b298e109c31684eb1a7104863e386490c96161492f836d06f60e0c1c083850d56360469a803d0c921934090807f03da10842f094da82431b6c3b381211c16152c8f693051e2216e4ad585d10b92106c67d41218ece1d5c09088b10bc2154a69ac7c721ed22c669a8e4327e237240da81a9116134d60cf819511633b741f58e5e86f70dec1b6858524be1f1c3b386490c96193c32687570d56360473685531a6a1784458821a9a6b1f1ca7390de86f70db42c287c70ece1da4324864f0c9a1d5c6c0837b06860d042a983d30bc20864458c08508410dee32586490d56497c1b6854b0f8e36049f0803d21ee531c0f58e5e86db1fdc1b683810636497c3e3834923c63bd47608d8108ae058c1bd86031162241c2c94adb8e121c3469a436d8c920db456d4e6daa2a53a256dc7f71b290db692f87c706da2b6c6c0436d8b0a1d7c3b387690c921d5ca65834706da54542aa4adb9cda180c2c283490c92192c97686ab1d8239e4a7e825915b63bd40b18457251a487a976c7c70ece192432587570d5639e43fb90df21ee08041e1854f0aaa2f4476e85d52b32585c6ba8e4302fa3372077c0ef010d4baea918f10a5b709a492152cd8c92192c03f93faa4bf192c92f52a78bd635b292fd25f0d361a3c6cd525f8c92192cb518d94855b192432782ad24bb09ac10c52539cbe55847244ef19cea194c77852418ece1d5c91ac46b0aa5482e004943ca3f70454a6a51e38c92192c35551c7aa4a3a428d2c46f0a35468e13d9734a33711c41c951478ffa1fec66c8d98a28b148c2ca877f261544b63c3971326e943de5bc87f716f5437e63087f718bd1af64b186bc9f9b038c0ac81a903b5361e359934908e218f235ec6bd2b3e361c7ccd3131eff3dfc6c0cd811f171ff4ba24d819b020e3a7bfcd891ec71fd41c74d898fe65d126c0c7fb1b3d2a8e149818d1f992a6623791fa92fb1b24b2346bd95462a6435e814b061e4ea4975807500e601e4966897d04ce4d6cb0b8d810fda2b2c4e08a1f15b2277c55d85c926c64a74b8d4aa38d7a585497583cb15c22a8c5684a998d7a5854975830f24a62a6c6c483cb153136263f58a969b0300ec01e8079261a595235ec017259a25f413382450fc6362435e8d8115c21fe44b18aa69b031fac551c7f312c62a8a35ecd8912fa005c9668267048a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c490e954d0a8e1d9c3af864b243a15e4087803d0c921b2c3268f091df6157468c8d1b14ca3ba4b50842108da3c443488d1c86df043c609875f0da61b6c3b385bd0b660dbca628093009e3014add819309d6553492d8a6514ce17e4090436f8b7a304c2a386490d961934acf846908420dbcb6186392c3a1b6c3b385bd0b661d7c36986cb0eae5474ad8c7e902422e063f691be8a131fb4090436f88d2151c3258509243a0dbc2698e55159703fc28d450988d2192432684210a8e010405f803d0ebe1b4c36d87670dba1b2c32584f50a12013c8c4855b0afa0594a8a8087049a070472c8dad0c0a00bc06d81bb1c9e566419d8e4b02c652d422f8e5f239a2b2c72482bd25fa0b8472382c917010dbe36d87670b7a16cc087961d0b9e18141b794991cb1173e3af86d3250a35ea1b7c6db0ece16f42d986cb0b9e170c1b7559f8db61d9c2de85b31826151c05f86d30d96192c27884c1243a5534ab08ce30c0a181c7804ce399c6171c69155618b7a18d2aa6c4cf09a63bdaaa3c46515e5545e3af87670096013c2bf537180924dc29d9d3b32a2d548e0b8846f0b4153be324864b1af1539e0868ee8a7b74f6ca7794e6966719243258b32aa0318840d88b30a9df170c2e38d02a9cf4f6c5b585bf16712d8625a96568b972d842e58b2e99f317342e78cf8a9831b2ca6053b79a7a2d342e78d42a7632bcc2a7436f86de349a96dc60b0362054c0ee52ab8ece1d5c2a7528f8092548a37bc64b0c9a1bda92fcbab014e33aa8cdc64f0c9a00dcbeb4ef384ca0b649214edf84be56b2756c0db2f5d39863af86d30fd135ee3f48120993703ac0ee4c93808a095440a4c6b8d1e324a62dc7690eae0ab41a093dc914f229c1bc4c318122486a610c2e724ae0b8a609cedf0ebe1b4c7798c0d8fd22f5e3ee812095971b4c36e82e325b527ee06e80e91bad1f263f887f51af50eee3f687f11b250e36134919a83db38540868df68243192c32781210f920e340f689fb048e4ec403b8a312b3d07b61c687c9077630c4610950103da1b4c36e876904420d441a582e71936385c0e39258871b3084a8081ed071a08848f19546871b30c495583bb071a07b4a808c21251e04844fd92570da61f2436e82e315960fc475681c5069a386a565c3bb255630c4bb049fba3c6497c74847c98c9e30c432483bb043a3084a8081210c96092c3e48e61181a0e341ee94ef276d1f263278c310c920eec10e8c212a0207b41a58e6517ae192c09089fb1842540436e87690f92089492c8acb27f53036325864f0242092c618864907760874610950103da1b743b48e7d1cc20d34709804b181a4964a8a93fb1bea0c8450f4c0da76e30341008b9a877730c4610950103da04843b4864b0c9e4cec62d824b276e304c1dd8e7d06ea3372609c6492a02308462d864b0c9e048412581ed07ba304c3558c6a9827316c6094c0d99a60f746064c5baa0230c461081ed02421b4c36e86cb0c96193c326954d2ac20bccbbc937d05be0af40688247276200dc01680850886539c6188c212a0207b43258c5b1872497c7608eff069a109c71381471885567e09095011862553461081ed184e539e92f94e697af53bc5eb55618da61b74024804d05cd553636986dd0c9647649ee82de9863478c0f695010c96193c0908c3104963084aa3d25f18d530c661892ab03da0fe40f58d8098634aac0f681210da61b743b4875724ae0bcc1738c3124ba01241f683432a62497c8f18e5f2a4643dc72181971b914aae36593812556193c9ce8649043a3084a8081ed24be478ca73cec129ce0d34a8a8e26a5571b2c3ab87cf18be1ff42f18c5099f70d4470b4c9b9736192466981ed0c9e087467d8c2698631b4c36e87690eae30c419f925d05bd31ae760834b1d2130860908649192a551c9ce8b930de6326cab082e90d961d5c3e8938107620f2caa68c2118d64e5413e92aaaa8f0484aa34c9b8242192c64d8649192a1a4464f55618242192c64d8649192a327c34881ed07f21aac3fe94d129fa18cc647554d8242192464a939d07aa2e4c1008c20aa8f328409095258fee327aa80c6490c96497ca8052578c96193c1328246946328c402686d30dba495c518c7691461548e01c864f0c9a0264087802caa031aac77754ef981a08045c354ed835236ba9d8c64b0c9e09a41235303a6060f0c1da8cdea6072dec1db8b2aa51f4a3c66f978d18c134d67098e270cde387267dc2011cc92f36a62806b2c1d1f261ee83bb998e08945f241ed82421f240bb8bcd04e20e2c67d91e324be3b743e48bcd07de397c0f687690dba0e9c1388121159a3a443ab86cb0fa205dcb898d3507762bc269ac1210c960bcc17d8d8113f616740434bcd99f6478c92f8edd0eae1b2c3e887c91d4e2f341c38d811a6a1b2c36e82bb2a6e0afc1c381770ece19243ab94d10c5a58bc2ab4d358c92193c10c8e79053254925e6d1e324be3a9c67d8edd02422b3474887570d961f4436e87690c92192ca658e7905760a6469a8bcd17264c0c1128b8699f70484566950107d2478c67d925f1d223a9c77782c718321fdc60b4cfb8d964e0439992a319f5304e324864b18261a3c6064cfba9960484566950127620fac8f187c902ee497c158838b1cbe021428e94ee8f93048456691e30d96192c92f8e910f920fa41f595011d4e53b47778cfb058e) (ReplayFast.packedGroup 6 0x33863b3875f0afe1b2c36d84c10b721d5c3e78a7b14ce06949ed8da71b7e370c2b093b694cf1d9c3af857f1df6299c7844a7b8ece1b6c2dc8e391c7638fc2acc4cd0ab1162665586db0c921b2c3268421098203fc2c48a3f8c66146a2ffd4c3283d16263258cab243a1d9c02080bf007a1d5c2a9858900de09349698105021a28fc71e8dab1c7217fc7064a3f947e06946d38dbf1b861584228861b252d28fe0208efb1b8a3c2471185ff805e036c228815725f655fa2c4c7670eae154c36586db0c92193421084c101fe230c3258cab243a16e401e926d0bfe021ca7f8ce119c63bec7848e230ac2162453d817d147d338e02681a7034a36ec6d38dbf1b8636c419b85611b6e4f841a78a2499c31d9c36d85b9008238f46d58e391c7e3834228802f01b606ec0ab85611c6a29ec19b833b0b8638c471582592969230e01e87670c921934041808100da01ec0ba88c3084132ae36d86d3017e13d436e86db014200f43af87670ed21d94325864f0eae013c8c492d3028e46e42a392d4824702fc60986d30db6192c1b7812317db13c490e41238276048a461d77b0bff1d9c3ab841b0aa605b4ad581328b131b743b497c88ab3156467385c919c115662e385d11a4d048e36d8c1306de1b4c05f84ef17da1d7c3b387690eae126465581230a8e152c2bc85591a2e123c6718d1518261924326842108da57f441788351202230c2c48f090b4a181cab08d228b131924325855d0c1a17fc68c8d1b0b121a447884ce39dee3be477d860d2ac2338a68bc7670ebe15e43b4875709321b6c36980bf09de345c77b8ef91dd64634b204d179a2e34567808f030aba169468a4d1781c257f441a88f52c82569c3038f088ab31d9c3af85790db61b4c05f84ef1c7a38e471d8e3f0aba181c31a8d168247304c65586db06de1b4c05f84ef17da03dc02086490c9a39b49a3846b0842123cad98e391c7637bc71f80e10c0e113c0dc85051c6a23cc47888f510d649f4ac680310112002c8ed921b052e0ad47178e2b04ae15640918068ab6756cc77d8f0301c257f441a88f50c26569aad9c1a11c0638040708607089e56c6b1c95fca68f1d5c3b385529cdb1da43ab875f0ece126460980f70da614fc25c8579017a4e74ad84cab86de03dc7208f0519563b647368e0903423c3c29f84b9179a02f478982b30e723a8a736ce411dfa0dbc782844f01c21da43ab875f0ece126436d86d3017e13bc5f685470a963c2c78786191dd620d447a8505091e39b2775c0e127a539b67878f051e16186431a8ce29957067c0d38e090a963c3a5f6c36f0c96131c90e934a86df192432684691cd904ee05f8c130da61b6c325836f02764d1c04995bb09e248749a5875f268e29a43b3864b18261b4c36d80bf012656ec278921d0b06173c2d99611273a00f4655959f17da56cc6bd4bed8ebe29a43b385832c224e747048efd03723b64bd58ea3017e1b4c36e864b1dd60b8c165979d0b922fb2ad9c64b182648743af87670b061b6c2d98b80ab3f3c3c77d85631c4532ae36986db017e13c43b385b30ebe299468a8d1f0b92381c7878f031c46256442493fb10621fa47738cab2c9255361f08120a68f02fc609875f0da61b6c3b386490d96192c3268757268e16cc92084210aa6130431981c10fd20484a0f94c3098e13d48c4855b0d56553430487dd0f921fb43e78eef0d1e360aaa6ce071b8a388c4ac808b01b62124418929ea98704843af87670c9648742c18d21242b4854942541f9c123c3c0db8dc6a68f02fc60986d30db6192ca3984f1243a4d1c9a5d54d1e0a133477e5347982614fc325921d0ece1d7c2bc81c11c4a496c3af86d30fd21fd4090525b8b7a345c9e1925a9c4b4d1c712525b8dba1da468f925b077a0ec41d38caaa68f4d1c2ae855f1c394d1e77c85631c41496e324864b1a32346c68f86ef0eee47e63e5897110561956347865482770dbc05f8c130ebe1b4c36d87670c9639746f8925309e2395c90e80e1099e395409d853f1cb226442bc855d0c7a345a2e7c6490c9a024c25c93472bc504ee325921d1caa37c49298e571cba1b6c3b385b31cb606dc0dc86071b5a393cbd585cf14d2383c2b196c50c9648748fc8e551be21d9c3ab85530b2a04ea534c04b24b5173e3af87670b9e29a42c1925b822a466a929c6490c9a11a4a3984211cb612c40db8dac8277192c68d86491a32041c0a88d1d24a61a4441e88491cbe04a409d930b06ea392a929c6490c96000c12686b124a52f363b386490c9a1d5c236934a8a13397c39a8e5686df304c1b7850894cf3c4471187ad0ac2507a284c509021e152c2a38041017e1b4c36d87670c92192c3268f0b1e1e39742d98f0509e2186422d80e1243a3bf42668a670842530c2368dc71e2600bc24a81bb0a0a3b6447995992c7e3af2533c16d23e2043c36d86cb09825a845e69337032514262a5854700821924325864d08d2108424784b10a1248747858f0f1b8e397477e802f0116036c0dd816d08a23b648f8959906763af473b816304b22064412957b07da3a8a284c0bf0a8e1d7c36986db0ece192c92d8e5c86df304c2a58547017e1d7c36986db0ece192c1b78e5b14ce142492dc4f5038215f48c4450988d203fc2a38f090c964874b0e8efb09a6157428d875f0da61b2c3ab951d0fd2142468f4a678db6152c05f86d30c96)) (q (ReplayFast.packedGroup 6 0x3562091c7670c92192c3268757098e4874091846928e610848fe86550aa6478c51f928f17aa131c3af86d316af58743f48aeb824229ee324864b07761fb48df8f0b1e261eb43478d98947f37946f08deb0f5a5874aae8de88cab19540914341a9ca37aa091d1e30c96131c90e94e51e0e3bfc2658f12819737ac39a8de2818f304c09180c70196304c1a0864b098e487432486ab29ca266678384cd1dfd0d0660983410ece51cc3ab86550aa5255e1ef81208cab11a407f84c7147d0e4e26385f525090d06609836f017e00f41a0804b021a070496943419826151c32584c7243a1d9c3af857f08d21b4c36587571c4a0d04a8e87e902421fb45ab434181fe131c28d40cb8c96131c90e8e5509a63972063c123018e304c06586490c9a11a4210864b091e0dbc9f486ab027753946e440cb817e304c36986db0c962fb436d86d3017e13bc60980cb0276304c2368392827702fc36986dd04e609a474c8e8705c20b2457c40cb817e1b4c36d8ce109de3bfc324864b0195031e09180bf18261b4c36d86490c96108c09d834123c6031c2778f0701972d143478b42818f192432684690842123c9f4836f008202fc6e48453019636d406f825f018e07041b78da70caa3694461c1512ec519561b78da708461b4c36d85471b8653fc2b084f51679031e06f846906de00f46d580c71b4e4f4c417883b108e1952063cdab011e097c06f845301fe010405f804b24da059c9698105021a3694aa8815b1b6e47cc1368db11b5e0b240f780c728a220ce43d883281970dbc23480bf007a230c6d5808f0196017494f882f1076211c32a8da700964b4c4ab810d1b6e056c6d240cb86de032c162921f1b620b346de48c386de108c3af86d30db61d9c0e08da70b0613d46e385631679032e1b780bf007a36ac04780cb105e20ec42386551b4e012c9698105021a049c6d24655ac1a042c6d2957f0a8e370a1a0c6490c9a395c234836f084236b424793e883ff0d74566413b824613dc36d84230da602fc277813b03fe304c72d853f0c9219341a0846d084217844c88b408683192c5a2864916861a3c72f41ff8db6108c36980bf09ee13bc0918c130ebe07fc1a087e902421b2c3ab87cf0b131fb45a4434181ee1d7c36984b9017a4e745a487e902421fac5a341ff9826048c09d86db08461b4c05f84f709de07fc1a0853f0ebe1d9c2bc81c11c4a2cf21a0c64b168a19245a186db0d961934260842108da1a3c78841ff8db6108c36980bf09ee13bc609899b007a1b2c969858903fe130414c41ff9826108c36d86d3017e13dc277899b007a4b4c2c4875f0ece1d5c3b48341020a0384020853f03fe12642bc8f0b167e2cf42fc8d7a83ff304c29f8aeb0c922d0c211875f0ece193c2bc8b3d0aba3824ac5824d03fe086473b458988461d7c3b38547021a15fc59e854b0ab33c242b08e2286831b6c36984ef1336304c01e92d30c922d0c9ce8b490dde1ddc1a08559123625bc3e583b1025e558a2acc64916864e745a487770dde192c32a8b44868319245a1939d16921ddc377864b168a0d041d891f886831b743b486cb0eae558c15f83ef068104ee211844f0246304c2ac813b0b110a663b386490c9a1d5c91a8420827716f436d84230da602fc27b84ef18261924365864b0c9a2d0c5a2813b09821084596846d092a1a3c6e4413b982616f436d84230da602fc27b84ef089e0384020876701ee29ec2dc8b3f19ce0a642de85c102750a66461899b08361394126848f1332192c5a28649168614144798819053237bc0ad8e31168e4c2c3488e428533151c14c8e3c99cf2cb405e85c5273a2d2214cc0f7007a123c20d850509ca23cc126886b103259440b18e0d1c625454a9b895723e60c6c19b8e2b1c5e38b471a8299278d29ee36d84230da602fc2779611273a2d2430fc7f7168d162636d86d3017e13dc27780e1008219243258e290b1229a47078b43168a266ca62919b1be204140a8861f08d6554412686930d5e397a30fc5bd268d16262de80e109ee1b6c32486cb0c9a13046d6842101161254055846b1052396447a86190a09156630f86db08461b4c05f84f709de15642de87670db605ec2dc858916924f0c5a045898b8a2cfa2acc44f01c256c209dc6cb0eae1f3c5a4412398261b6c3b3813b024638a42c4836f1cae038453d8e5b0b7206846f885471cb2186422d8559091e23c472a84cd2b6123c6070864b243a131c062c505018a23c22acc36f1cae02fc36986db0c921934210807f08c202f42778e55273a156253dc36f0a7e152c5e685088b1338a46d69069034a152c72d41238276304c09185890a9629ea655d4fd1ec529ee60980bf0b12339c6558d170db651cc36984ef1a2a304ca39853f1a3606746e18dc114f6371a68dcc1328e614fc7018e091c0a29ee2668a7a9a33370c6e08dc70c1a4a1268bcce70a7e1d7c3b385789a2b36fc0ce8e0099cf51cc670c6d30db6192c5f64cab98261624a398e3b0a7e38f405f803d0ebe1b4c36d87670ed21d943ab84ef1c7213342a58cab0afe4b549498e0c995738e436d8c1328e61b4c277803d00964b4c0a38c1328e638ec29f8e3d1c8229ee2ae860d24b5162605f803d0c9632ac90e858900e2112c236846908d649049698105021a338430186cb0db613043ab87cf14f6299c0d28da71b7e370c671c561252d) (q (ReplayFast.packedGroup 6 0xf4a6d82b517ab192c71e8e2b1c1a00cc12d8043296a156c2b091891c71162609180a9066e162440dd2430336066476a4589a3c654e4091953718260dbc8f180a929f253942c445ff8096539a2c4cc1306de4f3c054803d0c9e1934786858902c2012c0868c53005a02446f5412398260dbc8f193cf015253e401e86490c96193c3268d0d024648d4a72804b021a390c01680911bd62f5462982c5278a3a9cb8591c6824702a4609836f23c6048c15ac19b0bfd048e09180a91a1a478c609836f279e53e47218e3d1c7638fc71881b304c238d439c833b1c5e38ac90d80330122373c020881b2c79048e0548d0d23c6304c1b793cf29f219243279515246a048c920821d056a490e71f81b31c6948d691a9538a48302a46868c1306de478c9e794f90c92193c091819b0332087415a8ed4a46b53942c4c0a91826192c71385892ba2156c8c4412381520754609803d29b6048c90f819b1c7a38ac9d98e0ca43f3c2473a93b31c45048e091819b2a2124963bd8924a3fb116c28292650b1547e66708dc91b8637146d781610c3a47e2834c0a901ba192c60994ff2312377c6c4950706de33848348dc91b8637146d38dbf1b5e18742b091f984b652d2834cc1306de338405480dd0c9219342348421091e00f4369864f2c0a209440c824d254a306c026802d010e04040664f0b8c96304c23494ff2312377ca8386490c9a108424787670eae154c1b780a9007a193ca9b8ce11af6012407a802d240e022412682711cda3bae07480e31b6939b66c49289102a49cc0558e459b8618746e24ddfa90e3be422f8efe9b1305840a98e209af73384a838deb1bca379c6e98da31b9a378422f81610c3a096c07185612969346e39c8dd7099a3a6268cc047008a3a1a68bcf07092a37222acc5591df534360b08cfb82be3ae2670c033005e36ba629c0410152304c3258bd503ba0b1442d886124fa4f4c263921d183622bc0198e712bfa39ba60dc24d24864a925ead6db2ad92d5e07595649053372c7008e03104f133443245c1806200cc6f945899c863c1c71396d3074f3c34ab58efe86db39f467d8eae868319243258d0d0d36341a101ce2708a63872091ce3d1c861ecc71840ef98a61a6c2c440cb82164a5a063ce511c8a3bcc72381051be21d7c3b386dd0ed21d5c707811f06e20d44bd594491c9e0d141d3883710ce0c8caaa81250772306a057c049007a1b6c32486cb0c9a11ac29f8177084203bc26040a9818e304c3b386490c9a1d5c0658dd10092048c234947306de03d42108e5b1b5a123c0548e5f015e0db414b82031cb2154c30d928f2a6e38a472581a5011a0d04b1e420386da397c01e86dd0d96151ca678c5b04050db672f925d04071cdc72440af824602a472f846901ea0dbc3b487571c8a0db42a38df124a602bc97e97ad1c9653241a187af161d02be2a38df10c921934210848f1b5a00f42e0883d104e21b405880af01ca002c72482032f5a392a2e0cdf100921b74365864b2c1a58d47078e4b15e605aca6791f328862bb21b6c1230152397c1b78dad28e6396c3b387570aa64a3c71481a529c90d06a1288fe81530dbc6d686490c9a11a4210848f28e6396c3b3875726d23924072834106da39642a9861b251e38a40d280a9105224542e985a51cb9142613a920688370ceca7a436d86de11a49b483411b5a392407286490c9a10842478547261e37c4725925302b602c4412883b02560c6ca7a94c8868319243278297153e4bf2091d1e30a11032e60981230b820db48f18d1b0682032c2a5803d0ebe1b4c36d87670ed21d5c3f48b570af213ac0908bd5083607140e18c571c4a126468c8d1729864e747828f0b0c4a497a1b6cc130246170468d83410da6304c1b6875f0fd204849e186db0ece1924326926f0bc21084230857919c10db6324864d08da0db268dc3410ece1b6c2d986cb0eae1f3c8f18d178ebe1b4c36d8767019607143f48b570b060484670c4eb14f528fe39a94d08bff3c0c39a8f108b83304c234876702460d04a3991fd0c921934210875f0da61b6c2d985ff1a2e17043f4850723c62baa2ffc75f0da61fa46f48bd71bbd17066098d170c92192c35585c0868300f43af86d30db61d9c36e85470a7e33841b78633068201240e281c3147e16cc3f485ff258a3ba2670c53f0a8e0a6401e86db0d96130462b91e30195315e327864d18ad0d066e58de7036e368a091cc13024633848f195af0682345e3af87670c9607142c18d1589c64872670d1e30a7e151c14c803d0db61b2c67084c099cf1d7c36987e902422e046f44ce18c9e19341a08c57809202440168a3f8ece1da40e281c3023d048e8f18c13147e048a2c4c64b18ae314a091c0cb0da6048c3af86db0fd204842c48b5709d61fb46708d891a6d338636587570fa20fb4a7294d097db53bc1c74bd58ebe1b4c3f481210c92193421091fd0bb629ea5abc75f0ece192c8c481c50af916263af86d30fd2048436d86490c9a18d42c484eb14cf11841b64589a786048c2c44a3f98261d7c36987670c921b2c326846928e60dbc21091fd147e5b0c9438b56947f304c23480ff0ebe1d9c28d834109c615e42e0c64b1826462423480ff0a3651cc8fe86490c9a108436986db09ea176c0e28a671c4a28fc6a0838f0b82356251fc75f0da61fa40908c1308d247f46c446558fda) (ReplayFast.packedGroup 6 0xf4325864f005e0524a7f91891bbe346440a917b24e60a5c0559605011202344cf8ee9025e043c10e92b8933f1924327806f009208646bd4693803a0b0409186490c96495c4dc804b009e545c4d989ad133e34d41d385610d2626ac6df49b9803a495c609863f08d219243268421024600f44dc813b1357007492b80a905820584324864d182618fc2348421091e1d9c3ab85530246192c01780e3029253fc8c48ddf1a3220548bd9273052e02acb02925d011a35ec9478e3f1c8618745ea41498152038c0178161182600f42ff8089015649cc42e81dd0c3a3c44746845f1925007616087670eae304c31f84690aa619243268421024602a401e875f0ed2478c4d5801d136204ec0718149166a0994903808702ca0daa59ad4e51d4d26c6324864b020214447538ea10c3a2d920a4cc13007a18fc23486490c9a10848f18e35003a02a416081610246192c09d802f1362345468b814916032cd494549b18152048c31f86490c9a304c23484210582478c01e801d027600bc71a81611bbe34644d88819104a052200ed1e30ece1d5c31f85530096007403693e11e1654dc8344149a3c60d2405482c102c219243268c130c7e11a4210848f024600f4325813b160202ac8c4808929fe05247744e358ece1d5c2a986490c9e09349528e7b2a6e086ca74804b02025dea580c02f015658140058deb1baa55e46f049b98ece192432789b89363478c1a480a905820584324864d182618fc2348421091e1d9c3ab8553024600f4327804901ea04ec07189b113730934952977b043526ae8f1834901520b040b086490c9a304c31f84690842123c3b387570aa6048c01e864b01d22f345808d151bbe26ac68c813b13634a3c0178819100e20940558089001202342ff94491c1926ae8f1864b182618fc5808d151bbe1d9c3ab84690aa64a3c5e680a901d20b040b086490c9a108424781230276362402389ab136226e43488efe9b1300bc324917b10320a5c14d8825240257547154b018ece1d5c609863f08d2154c8f18bcd015203a416081610c921934210848f02462c0468b813b166a314a68dc6490d96192cb618b649a2f19243258041135626c43478dea966b117c59a8dea98a700bc324881922f6209414b829b2c0a48046e94bcd84be095c12e8e792a6e3b0259ac6490c9a304c2348421091e192c6ef921d098e4fa2580c0a901d20ba48f182c102c219243268c130c7e11a4210848f024639eca998987005e2c047488dd508be5bb2580c0a9024618fc324864d182611a421082c123c6261c017953305d239ec0748161091e2c046f58de708be18749444b01805e192cb0282c9104a208440c927d1bbe52949f249878dba1b4c17482e10c92192c6e48da31b620b24580868f16050b068f182c090cb09d48dd42c18ece1d5c609863f08d2154c324864d0842123c0918dc30152038c59a927310ca00bc78689871bbe4f3474582c119252cd60559605011a37949478e3c8583370c36e86cb0c96547c68683372a6e0b047688e73053e2bb24c3c63f0246370c4328ddf1e1a3be402380a901c600bc324864d182611a4210848f0ece1d5c2a9803d009a2cd46f280f5251e3bcc71e8e9f011a097c0558e6d104a54544c3977a966b038c017864b0c9e5814412882124fa261c12282c52f5d261e12682671a1a56b2432c6490c9a304c2348421091e192c90e8d15098e4fa46f248118da61b74325864f04ce09148f98101264d18fe09180a903aa1b6c36584c1130e20447848dc3092a18fca8048118152261c0758c130c92193436581230db61304210846108da112c041829929f20584408858b1206240442f886519362cd40d8819b036636fc6d58dbb008e47c419d91f8966b371477d802f032e06bc0238e3f1daa22bcacc82611d75219605480eb1826192432686cb0db61304210846d00e200f4a6381e4902302a40b089871826192432686cb02461b6c260842108c211b4225808500e20a64a7c803d0c962044a638f111dfe345c59a842710c9204636586db09822044130825b13322f3475d81b1092a2cce5998b36979b192c3279537254a39bc123856106ba38424cccdaf2a6e36da408c6cb0db613044cc94f90c92193c5e6802f19c254dc10d8db706361ecc4084999808e3bec6df8999036226e25e6c16101d653e4532c8af120657ea4cccefb1b7e06c424a8b32930f304c324864d0d96048c36d84c108421184236844b053202a4a7c8f011b823c1c77b8161005e038c0238987025a52d24c3c26104b63adca9b8e70825b157478241238152304c01e836f0246036407580e916ae3c0c74e804901223ba490d8ecd036604b41b78985a9ca3c1a096cbcd04e604b48dd41238ece1d5c09185528b27164c71f81951c0d164e0cd81ad1bdd162678181ad1c05048e8f18c1306de02a436986db02464a3c53494c5009e545ca9d84ef091e16242c98deb074e266453245938b261924325869b0d2a2aba2c9c04f14d236249e794f9130a23d448385931e02379477c84cd0a09261636d86d3009e13bc026803f14d236249e794f90c96314c73d8069130a261c68d94d498a729a46c486490c9e4f14bd592a5243e01a40d980331cd11626a8b804f056b192432589b3135a267c34783a68247304c1b791e3015253e409195370b12545491a80a92a3e4f3ca7c81d51826)))) (q (q (ReplayFast.packedGroup 6 0x1924365864b0c9e19340a4825b03ae12e4210846105e209140ff8341299608649e283352d390d066f98e711c2239bc313810719c50bc6324864f1cf64f1495241d78152048c001814904b604ec126825f03ae0b06a72952f055a53b46f941d78dba1924365864f1cc64bcca6541498246000c031805f049a04ec609801d28e602a4324864f2a6a382c0a494cb04320c6c19a82971dba06ac0eb93fd1b91075e0918e0b0152007409d8003182651cca9a814929960cd476e81ab0c92193c32684b9278a108473d8461159a50e41ae83a68293017c0548c13254a306c73c8acd058a095c1a4835d1d4e389c779955b1bd62124a5b88311c865ebc2e78dc8825b3c3412d8e728007304c00e854b000638140549553027604b41bf8c13003a51cc78080eb279e0e3471e81490b9e370a0a4c0030152304c00e94732aa6381478080eb025a00c47868ef92b5a217c0a4863e825b05240548c13003a51cc0018f0101d604ec1b993cf0c92192c326921d08c2131c210854b0bc2123c25c95531c0a14146e18559035223cc4d288188007304c00e9473015207544c8813b18260074a3993cf0582075c0548003091e0bc4096837f02c20dcc2ac8a64825b00746099473279e04ec160864d0c92000c247854b05e204b4210807f06fe075c05481610b9e56f405b8089068200c41c688191c72373c417958c868305847008def1b9657f420d882e825b0dfc0548161182651cc0968e03006252d2178cc1328e602a45ab95bd2a79000e609801d28e602a4178801d182651cc9e781d70582000c1a086930a963802349d4730a96380c2658e08868300746099473279e04ec0eb82c106fe02a40b080311032217c34988ad0972499c34a8340915b304ca3987351b811a4e054863f835207922c7c1972ba915660188033005e26646d2437f9a3207fca83400381520584609947300060dfc096850511e6106e48095fa825b304ca39812d1ded0e360ca855886ff304ca3980a905e303645ab953d0122578a001c1610b1623f4469800301d603a45ab8ef71d3a10bc77994548007162c48191fd00063bda160cc13003a51cc05486490c96193490e84612312131c210855b0a96123c25c85e1029254f40b0858b23fa241c6e08e03005e06a44d2806883af02a40b08c13003a51cc324864b0c9a3c1ca9a80eb03ae48742309189098e10842ad848f23f9075e054816118260074a39953503ae37241608f0701d64f3c77f8047005e4a220ebceff008e02a4609801d28e63c1c075953502c24f3c2a58e0b00620dfa09dcc13003a51cc9e780a90c92193468682f103ae04ec7868f071b9254d4075854b0972382c210803108c23bfc023837fa96a20541d3883914d250ec721413b9826007417881d701523434a3993cf0c9219342a5813b1d723adc6db8df90c4e03ac25c8031084211847598047296a20542b088391c2e50ec5348e308277304c00e94730a9604ec17881d7015234349e7838d003a304c2a594730152106c7808e051b8603ac2e7837f102a5774ab3441b803a304c2a59473015207543d9841b0c4e54b46e084b90b9e56f4a94956716ae1566084955088370074609854b28e602a41bf838f01d62d5c2f095bd1b8104ee324864b006238143d9813a871b304c00e82f103ae19243258041071a1ecc55a868f15850e366e18de5097256f21bfc01d0152304c40a80691072241cb1e8e051b8650ec2e78e3c85e30dfc12f826104b63a4c1788e6486ff3b0412e82591d4e39e4178c54b18b5075e0a480a901c6304c00e9473279e075c160854b2b2a382a160c0a9182606a42a58e0a83af00740548c130582075c0d4854b1bf1075e609801d28e60b040a480a901c600bc68693cf03ae3acc0239288858305240548d0d18260074a3993cf05820bc42a58e0485e302a4071802f1826192432687b3071e299c2a59267008e3802160c0a9035253920ebc6490c9a118421085e12a2505260548c13003a51cc4c741239826152c00ec0a90ece1d5c0918553003a052472281b1032e06bc71f8ed52b320b0400e80a90292075c0ec87670eae304c2a9864b005e06c40cb8f091e223aec71f845f0f6609849478de70082022cb1f8069115e20bc48388ad2b96163c1bf84c706364874a8a8558829300743b387570aa602a40a4802f01c606c40cb81af1e1238fc76a8161251e56646f38ebb00820b04788845f0f66098493342c1815200740d887670eae304c31f84690aa6065c71f928f1bce022c0d78ed52b323aec07186490c9a10842479369071a106c7508e8d1d0a39d4164829b05e255ea0a4c01d0ece1d5c2a981230152370c6e28161033606cc6d58dbb251e56646d1804101ba478c6db8dc30c92192c6e4845f0f660984933813b957e1a3c558401da3c6007416086490c9a304c31f84690842048c054864b0c9e04ec03e810101ea26c41238149130d04ee00e80a905820584324864d182618fc2348421091e1d9c3ab85530246192c32786931dd6267c123824d02762cd44d594ff2312377ca838d89251e314a4d5c0a9024618fc324864d182611a421082c10eae00744cf813b0c964764670864f048e093412586931dd6058424787670aa600f42ff808901a202ac68b8b00933f1a4c091813b029339ec05481231dd60b040b086490c9a304c31f84690842123c3b387570aa6) (q (ReplayFast.packedGroup 6 0x1460980030a8e37dc12f836f1b4a00bc054853f29b2011c0748e0702be4a243058e08803b001460980030a8e37dc1b78da5015214fca6c846b007a1b74365864b02ee47cc6fa866f003a372c0248a99299e09b46f9829b15d9007660980030a8e11ac0bb803d23e637d43378da5015214fca6c80051bee0a6424786d30dba192c05f960505920b8441289ef10ee021ca28826d03de37ca002cc13000614fc2a3829908d600f436d86cb024613040809369000a382c00e8e01007e098412a8df92b8e37d200ec1231826000c2a380051b4a1b2c29f82990db6130400e848f0c96487468a84c727d2372a01fc0a9000a304c0018547007e37e40af81231b4a038c017846b26d2382c0a4801d008e114c944403f8152048c60980030a8e00146d280e3005e11ac365853f05321b6c26093691c16040400e848f007a5eb48e98dcb009600fc02796051bda3804412815328390016609800308d6151c091936901521da43ab800501c603746e48da32f5a316c1a18db71b5e0c840774005803a001405481590292208a002c1491826000c29f85470532048c00e864b08360dfc0028dbf1a364872002c41b06fe0d040548159066a304c001846b0d9614fc2a382990db6048c2609369003a123c01e81d72c0a02ac04480050012554427795f30406012c5798ee9022a38e2101c64b040634546e644ef982637a43258d151df9106e19a8c13000611ac29f85470532048c9b4801d091e02a401e8dc903ae58147218deb009247ec1d3cf132be6389a1bfc0470152056401886cb1826000c29f854705321b6c09184c102020074247846b007a114c1a088c3102a554441c8009025602ac18d8da727ba012c6d791d32c6a36da1a0c6cb1826000c29f854705321b6c09184c1020211ac01e826104b609541a08db72b8e36c21a0cc13000611ac29f854705324da400e848f01525814a20829724ba4a947798dd2866b304c001846b0a7e151c14c812326d2007424780a91c0e3714788834102b2038c77d804708a60cd4b0280ab2882379c00482971de6554492e92a4866b304c001853f0a8e048c0548dc501c6381c0ac8149003a208a0a4c1231826000c29f85470532123c054813b05e2371407183411df60cd40a48e3e8683304c001853f02463714365854705321b6c260801d091e192c90e8d15098e4fa46f343358152304c001853f02460bc46e280e308d6151c14c93691e2204ec0ac8031003a123c22983351bce58144129273107656b4649960d04c23a3471181ff1d750cd660980030a7e11ac091936905e23c446e2813b015200f40248ef323f63a34a228e2285e3188c05441d781c60526a1d93af0b1d04ee60980030a7e151c05486231c0d048e0918c13000614fc05482f10152304c1b781230292000a091c1232f56304c1b7801d000614fc2a38299091e02a409d80eb1e06380c71d943b108224542e985a51e0904ee09197ab18260dbc00e80030a7e151c14c848f015204ec7018def03ae372c19a883524fa23d442d81dd00ca141447884cd1c010cd660980030a8e192cafe93d3294a38020ebc64f0c924f1460980030a8e04ec6f9836f1c06048cbd585c1003a11ac054803d0ece1da402480911de65eb47748df51bf2047c022824f02be2bcc700844f289904ee609801d015200f409d804901223ba4082956e8277048cbd580f90c9e19249e28c1306de0074001846b015200f409d91d306fe075c19a8e0d0c9e19249e28c130006151c07c803d08d6474c09197ab2a1a0dbc71d87690eae0d0c36986db0c9605ac579808709de09cc1328e2d1c72390c2668c32866b0424ab741d781520564609800308d637646e78de31ba6373412c8af31bc2011c227838c827702a40ac804b009e0cd41a08c13000614fc2a38299091e02a470e8dcd089e209a091c0f90c9e19249e28c1306de0074001846b0a8e02a401e86d30db61da43ab8345024604ecbd691d316ae012c02784ef03ae0cd41bf8e1d1b9a384470d84cd0646280a1bfc0a906830564ae1960c866b02a45ab8c13000614fc78195bf1c3d075e36d86d3009e13bc026803f009602a45ab81591826000c2a387570ed20d1429f864b1ca6075c7388ecd1c3e0c8c9f38a11084e280a0ebcc13000614fc0548621089e39d47118e8d049e230a09dc0a91826000c29f813b03ae0bc631082c18c2a3c3a0ebc0a91826000c09d836f029314fc3118f028277304c0018123003a02a40ac864f0c924f142a3831f025620fc3f3836f0276017c0758b571d6e3bcc1bc8e8906963b8a09dcc130006048c00e80a902b2193c32493c50a8e0c7c096d5c30255048e60980030a8e193c32493c50b8203e41b7801d0a7e11ac054803d1c0e380c31080eb0246012c0b58af323a6021c7008df9049a011c227815f2511048e0548c130006151c1b78e0301d614fc70386210c9e19249e28df3003a37b409194e9063e37e492b82591bea0d3c45541238152054c60980030a8e0dbc701853f1c0e188407c801d0532123c235803d2f5a474c0278e01089e20a200ecc13000614fc2a380a929b20074bd581231c0e06cc6fe41239826000c29f80a9035a06ac76a401d9826000c29f85470b2602a2001d1e301521924327800302460074786812d04be096c74f93c5058100760918003049a04ec609801d28e64f3c05486d30dba) (ReplayFast.packedGroup 6 0x5fc329809101b2048c06b8005009200dc7748ef30ebe1d9c3b486490c961d5c2ff81470932285c37b8121030a06047048df503ae38020c0c0910ebe036406b8a1702421da43ab87670932000c3298049006e3ba40828ef30c92192c0c0832318623b647408ec903af49a43378d68830b486ca9f418180ba017c3248125106e20f4427886d2aea081c7168e8f001649a40c1417f800a024406c812301ae02c43af8eef142e2f5c7894123809200dc0488ee9020a0014058864f0c924f143af86d3098e138c091817f0fd22f5c777417f8c9e001432493c5098e138c0bf8ef300061d7c36986dd0ed2192c7168e2b1c7256240f7866f11b61fa492c8e37198e21ec09083e128a105fe06a864f000a19249e280b10122012401b8ee9020a131c27181230ed21d5c3af87670932075436986dd0fd2073492c8121028a05fc3ee8ee082ff012401b80911dd204140028ef30c9e19249e2805102fe1f74741417f80060ff4325866f2b12331c46a813b1cd60f841ef8bda8277000c01a86490c9607bc329880102fe35a2091c7690eae1d7c3b38499000a3bcc0288003006a1b74324864b1d1e39dc7208efd1e2607bc1fe86530cde56246b488d5100249640bf8cce816311c49b4403f800a024402480371dd2193c32493c5020a550c01f8ef300ba018406c80030162035c26384e302463a3c74383fd0ac6007600e813882471d9c3b48135023e0414002805d01b2048ca8581371c4a0d3cb0082711d7a158c7594123800a0184424884311b2216c091819b02763bf40a4c60b03bd04ee09a800307fa10a4ac485631c4a3c4c23793688247000c72095b71c7102c632780050c924f140488049006e3ba408287670ed204d408f9543007e3bcc02f82c50276212c058887b1c5a38ac0919602827704140028ef30092017406c950b026e156c37b813b06a20d3c7708eaf2afe09c40b78a991dc904ee0828e831d0e0d34abf8e7d1d1609c4b0040b18336001416280912436012401b8ee9020a3bcc3278649278a018402f800310962114421887b10a2232442d80b102463a0c740839103be06140c085bf001a1032091c64f0c924f1401b805f01b20d441a78e6b1d5e07bc138930f02de08a40438eef08c619bc77040b1918221ec09180b11cd6580c74141239d02580c73440b187220f9201fc0051de6017402f80d91cea3a340f7803f01ae0b1477383510153089c09b403f826a01740308003098e138cacf8efb02720ff400ec84911b210a2002c0e901d627ec7758e9d01220014aa18ea0800b03a477589fb009200fc0758e9d000a00dc0488ee9020a0074751403f835a066c6fb94c51c5d007630581df10b6210ca85855b0ac61bdc74c4005809200dc0488ee903da38545348e2f032a0014a1d883910ba077a002c6171d45000e60980a9000a000c775836f0161000e0a48c13000614fc0548547003a00fc6e294d902460564909403f98260dbc01f80a9000614fc09d814985e200fa091c03f0152007460980030a7e151c42e812329b206b41b7813b85823c0a091cc13000600740548839287600fc29f85470532123c057960d02460dbc09d8a691c3e1884711413b807e304c001853f015238ec3108e3e824700fc60980030a7e02a46e2860b1b8d00fe054801d02b200c40028c13000614fc2a38299091e00fc1b78eeb29b2048c09d814910ba217c0578db51dbe36fa0a4c0a91826000c2a3853f007e0dbca6c80051dd600740ac81e48277048c01f8c13000614fc2a382990c9648742838bec824702a460980030a8e14fc01f836f29b20014775801d02b204ec09195c10152304c00185470a7e53640028eeb003a056414c848f107202bc0958db706360c84a7a8dae824702a460980030a8e14fc01f836f29b20014775801d02b20a642478122827702a460980030a8e14fc01f836f29b20014775801d02b20a64247930f02473724ae080afa4e620e490580aa807f001460980030a7e151c14c86db0d96130405891e3015e00fc7838ea702920974760403f815e001401f813b04c2097c749403f9826192c22e845302463bdc42f804f007e487209dc13b01620074aca80a88277478c60980030a7e151c054801d000a075c2c440af8d9600148f180b11826000c29f854705321b6c26080a9003a04ec057814929ca075e0d692ea8293007460980030a7e02a47888149035a011c22781d6815f00140018c130da61b74325864f049a39ec05782e30489075e054801d02b20e344618e4314d2389a0a4c01d1826000c29f846b01523c4477f8af3074d04ee00191e3182614fc2a380a90b122612091c0b1015200740ac8c13000614fc2a3858903c902c600280a901d603a474e403f90761b2c60980030a7e151c14c86db098202a400e815908d600f4369864b23122bcc2ad84f101223ba408281272a42211ca8580a8803b192432586ab1826000c325801d23121654054853f0a8e381c704860b071e53bc705401d9826000c2a38e01003a380c0028c130006151c39d8df6803b02a40028c130006151c6fb80e90a7e0a6424786490c9e0dbca6c8da5003a382c9878df902be04ec0f2885d24e602c414b829b153e37ca00ecc130006151c1b78da5015214fca6c80051bee03a414c848f08d600f401f8df902ee204400e8df501ea372cb0282c9104249f4bd7403f88a6))) (q (ReplayFast.packedGroup 6 0x33b2092c0e70ebe1b4c78287e902421f7477140d18ebe1d9c2be805101ca036c002800308121d9c3ab80d1024a075c0f681850302383a0f6c0030c9639646f28e9f0c6202c47798e251e124f3424b8cec83af000c204875f0da61b6c36584c30a0e179431885d71c921fa40588aea830b180c07280db000a01740308003030a37447248e5501623bcc1fe8561288652cc2164185800610243b38757030318c42a7412581a2014407280db01ce001472b8e1f1dee378c74e8f011de61584092417f8006102495541259d121b6c3b386dd0ed2070caab8ee324b238ec2dd835118c62c6c0be8c7881a3180c02880db01ce018400184090ece1d5c37b8e1f1bc63c0478280d11c764a3c2aa40d18abe032a028cdc70ebe1b4c6068dbc807f1fa424c839302410046aaf8002800b018400180e301ba001401f953d1b4602c47798dc91b6204ec6df83fd0cde00446d380511b56042c068842d286e542a068c13b1b7e158c6e34051800604ec6df83fd251e36946e385632bde2562008c0e3007e0014a9e80b11b9203746d18ef31b6204ec6df866f00a201248fd801080a3000c324864b007601445564011807e038c00280dd1b463bcc6d8953d0162372409d8dbf0cde1b743b4864b1b5600446dd83ad198e0e446de40518ca636ba008c011007217fc01f80e3000a03746d18ef31b6254f40588dc9027636fc3378003055a36bc329875f0da61b743b486490c9636f492c8cc701a21fa4aa68c0a8023038c01f8dab000a03746d18ef31b6254f40588dc9027636fc337804900061d7c36986dd0ed219243258125055a36bc3298011155a3ba46de9259198e05143f489571921004601f80e3000a03746d18ef31b6236bc0f780032a7a02c46e48da50212065409d8dbf0cde0ff40288061006a0224008880311ba214cac4842d030617dc6e341259b5636940ca8ef31b6202c46e486dd0ed236ec1d681251b7a192c1c88cc70cde034c0c28dbe824b3bcc6d880b11b9201243258dbd072226546638ee90cde051c37b8dbe807f0014075805d00061924325864f006e4f1401f8b57186239c402480911de63b347748e89020a05fc3298f07030207b471d81d70bfe04947018ee3107e0c8c3f3921905523adc9a4898e83db193c32493c51ce253147019555052e58ea0ebc0eb007e387c0028b571de63a246188ecd0ebe1b743b48e3b075a0664771837106a20e4458a418181d600fc32780050c924f147388b571de63a24024803701223ba40828c3100ba219c436883d024a387c0c08ee2824b3b3401b812482ff03ac32780050c924f1401f8e7116ae3bcc7448049006e0244774810518623b3402e8ee302fe219c436883d0302387c092ca690bfe54fc70183230249060602e8351289105fe0f7805f040a0a5ca50403f8c9e001432493c501ba000c058803f1bd6374c329817f1bc2075c0c08de50406013492b8349044e07fc6ec81ed0f6634c4213814b1aa1089e6f28de103aa000c6e694131b9653140e4420381ba00fc0c08de502fe37840018005016237ac3278649278a374c329864b1baa19bc6c680b10f5a37aa0f6cde51bd619243258dd903bf1ecc6c6418181ba00fc0bf8de1000600140588deb0c9e19249e28dd30ca600dc06c864b08de077c6e681811baa19bc55791d329d237641a78c9083bf11bc00180dd007e05fc6f083fd000a02c46f5864f0c924f146e98653006e018406c804b02d6474c0438dd904ca375433781d9119e10420ecc1ef00c2017c43d886f123208acaba83750d49075e00180dd007e05fc6f083fd000a02c46f5864f0c924f146e98653006e018406c84c703ae012c0ec846f02d6021c2088265118e3754469958883b300dc01f864f000a19249e280dd1ba605fc0eb804b098e378400180b11bd6018406c84090ece1d5c0ec81df1baa0994043816509e6372a0efc00307fa194c274958883b300dc01f864f000a19249e280dd1ba605fc0eb8a69098e378400180b11bd6194c36e87690c96142c0ec81ff07d237546ee83ad2b1219bc46a8cc710d255d41d9964e83b3037401f8de5000600140588deb0c9e19249e28dd30ca637645f687b303b22dc20ebc4c701ba37840018005016237ac329875f0ece19246e681d708de142c6f2857f0ac2351c0ec8b5083af03746e6800307fa00140588deb0ca601840eb8de50ac213a421441d781ba37340018653000a017c06c86490c9606046ea95890cde236c557887b23a64fac6ec4181809a495c8e994e8803b0174030801c82ff000c00280b101ba00fc6f5864f0c924f146e9865301b2013c37b8463030a37a40c0861702fd060606c80dd000a00fc00180b11bd6193c32493c51ba6194c37b8463030a060425a8de90ab60174030805f08121d9c3ab8af31bca18442aa858b02ca043409989052cae0c6c4378297041506066f4804f000610243b387571bce182c9d8817f806e07543af86d30ece19246e6857d23a653a46ec92571baa0d3c64381cb2d764fc209dc4e3030900fe01f87572c66000c2048049298a048e3b38556807f012401b80911dd2001477980b10c9e19249e2805101b21d7c3b4803f0246035c16283af02fe061409d8181142e39dc5eb8e6a8277041400186db0ece192c7068e111c26387469a954303de0ff4a288cc70b7204ec43a41858c961934b0d41818006) (q (ReplayFast.packedGroup 6 0x2b42167d01f1eda06a484f4287850e13cc1ec87870fe20f540c284bf28d62764b898a2b1496297c17f83e32ea626da143c1d70fea1fc4101807300ee0bf41eb870325c62acc167954b0b7a17942ec86410dce0a1c52f89b7152e292c23c817d2cd513ce3f8855909e61fc44ec455985d6075c5598a15040215649518a5e8ab300ec01b8f61014e26da279c3d72d8d13be2d8819289d328043788a0c898300dc01d82870792525225fc03900761e1c1e391a889370f4c1e389c888370c041c943e5807600f437e866a875f4d8c94e918e8407080c3f883af07ca080c3dc841b03ae0dfcac3873315662a5c1d886e50e06190438589d9079626dc525827d0d8d106e20d8202875f080c1d78a5f2546106e3f68ad0881b0a34120966287cb080c7b183af8fe2080a1d3c6951559080e9788ad9074e298c9518202874f4bc456c83a7002a004c03b8079075e075c1bf86b515361ff455385e32342293c4e081930b8e05f484a43afa5e2077a1d3c07500e600ec01e807700f21a3434d965515750dfe2928039007a1dfc1bf43938c824a021c6c20129010db603a8039007a01e43aa836c86ff17742ab436fa0223d640ce907286db1d843d085a10aa90d0601c803d0f0e5f2c3b58556866b00e401e82f18eaa1d842ab42c1a0265ba483a42a99e4e402c0cb8ff6853329140eb8a4c844f19044a1887f259d080e3fb8ae083ff00ec01e86fd03d9077e0ef8ae083df4e541d992a883db1acc33341df8fee2b620ebc77d2df5061618383812f9502b6072829b2c9e21c443588d1104a5bbc00680ac830303cc8d5413b88c25e0a092c189062e4eb2091c02f00825462077c07d0102540c8ed40d18a7215243b640c78ffa2c8a052c79b281900fe01f877f165100fe3fb8b26803b161400dc4f70c69003e00184090ece1d5c01f801d001e18c4063400f801e006c06c960f2a62074a00dc0030812006c3ab87670aae00fc052801d001e56bc068804f027653140e940d18ebe1d9c2c140a582fe006e9ce801d007e003c06c800308121d9c3ab9633096a17a405b8021014a155400d816d07a604ca052d3df2b09006e007801d096a036405b80210ed21d5c3b3801b007e000c20486490c9e15540b68133067e4f141f9401b803a00fc007800308121d9c36e86cb0eae006c9ce80a52c6618c425a83eb0bd20fbc9ef82bb2b0a54dc2aa40a58036029401f40c78c66153a052c00308121d9c36e86cb0eae0fac1f782bb2a6e155a00dc03f02e6007400780d9000610243b3875723b6595c00d8021096a155c2a7813308de5e1a00ec03f001e007405280d1006e315a028c0510005029600e803f001e00dc3b486490c9e1d5c62b80c7278a0fb41a1831f0c92192c35580ef1bd60384783401d807e003c05286cb0db6000c20480d9003a008405b84bb0c92192c2a185e11cc204843558caa803b05b43b486490c9e1d5c00e8133018e4f141f6833e814b00fc00780a5003a03461f780c7aa92375c0708e9c814b54dc01f800f01b21b7401083eb07de25b201fc1cd001e001400184090c92192c327803f1cae02948cd801d009a013c6e880df1c924f14058943d28862aba052c003000a003c01f8e572c66043c028c4090eae048a01fc00f000a0174324864f01c203b46e88e49003a4a3c9e280c6803b00dc327864d26e1003e02880e501a2029409294ff0dee003c74c8e1501ca3a7c2b0800307fa036c6eb875f0da61d9c3b4875700224a3c717810b003a00fc751400f800a0604007834924ae0fbc7078e4706a23942007c18100a2036c002800f1de60fbc6e8400f8302049405880a529fe1bdc002805d00c2017c001818507de396472394431caa0ff42b0842d2be2236c0079576830b060400283ef1c1d060609280a501a20604a7480b129fe1bdca7e8e2518f50606a749257016253fc37b81ed03024974a7e838f2a8a4e74324864b228e389a0c0c6490c9606047108e271a6a075c0ef4181830a06020f6d4e924ae0db20c2c003081219241a78e871d2222c42b087b31aa1060675c834f1d15049605280d100a2039406d80e7000a395c70f8de31d3a3bcc74483ef1d6e53a41a78eb71e021b2c3ab83ed1cc21f4409087b109363272052c05101ca039c00281251cae3a741f7818108ca0144073812501ca3a7406d8de31de63a2470f86491d6e53a41a793691e0e02943d78c6a830301440738125000a395c0728e9d07de4dd402880e501ce3a7406d8de31de65354052c05101ce039474e80db1bc63bcc7448e1f0006102436d86cb097e192c75b94e9069e31b40528b1c824b034406c846f0a36000c092805101ca036c6eb813b1d320ff470a8061098e3a8c2b184292b02235424b80a510723a84b0685431bed0496092817501a2014406d80d900061924365864b0eae02c40c2813b1b9a37ac1f794e91bb2495c6ea834f0302260c1358dd30ca6321c1f687d1228d060600186490076060451341d78006102432988b11d620d3c708418588de1d7c3b38583284106063298dd2824b11bc02880e501b6001406c8003081219243258dd11c92012409d80b11de6391ca21812523a600eca1e8aac824b397c707864b1c9653a41a787af192d034602880e501b6001400184090db61b2c32580d10b2a049431986f70c5a383c6e88e491caa396c72e80b11de6158c24b94430986) (ReplayFast.packedGroup 6 0x3f547e482c71fc5080e179937d05ba4884b1841ed8dda09ec17582a283bf0c041ba836c830b00940148192819303d4a0740798e0a0a2405982bc80ef004c3b1876b180a5d1c016407582ae04e201ec50309f632b201dc01300964a6a01cc0e1099a032201bc571295a00a42224019869a556a00bcb370b9233da009c287002607b40c28039002e293c1828a2e802f004c01c82ff2f961e1cb8983e900ee080c00b8185048600f432881ed006e00ec03c87e30d62006418289e31496126c6638691044a3da4869829b21e100660098185003228aa01cc01900ea00e41b98013030a00f4143820315b227cc51583dd11421f8c56040198fee006203ac1ed00321fdc52540398026061400c803d0eee1bbc0f68287040600e401d833d076201d452789e31442292c0ef87cb12e224c4b3b87e3198d077e122801280eb004c01d8039067a0f4c1d88019007a1ddc37785b900ea080c00c85bf0026061400c83dd0fee28aa03ac24524a900f60ef801900261e1c01d803d00ee01e43fb8ab300ea19a2122c5bd068107b625f801283af3c640d48faa80e70b3484d4019802612fc00c81d7048a298410189f7149a09fc0398a2d06fe4abc45c888503da276c1f290b113790f960eb801903da276c10182eb13ed07b60f6801286ff075c5268019006e00ec1d882b913b60ee44de4073830a004a00cc013007a0064101807300ee0bf2191c27b077242c406092ae80331e1400c424580261e1c1f2801883ff3f0c164909c8033075c10189f70026006417482eb13b607b61e996c68033075c55b807700f21ad40eb820313ee1c3c1438ae10026005c03b84bf030a29341218a2d04fe0f74b6492b5158d00567eb9119059a43c2009c1df03ae080c2c080150032004c2e74015807600f4334966f0ccd004e32b85810fee004c03b81df0fc615fc03c8015098227642c781ff1565005600a8a5e8033077c3f1837e8027164c03c801903be1f8c2218015002601cc10180d700ee4c4c268824503fe07b45288a5314b60bf47e789ca848b077c3f1807700f21abc1bf801300e6080c2c980d71fce005c03b820303be1f8c122801300e6164c06b857f007200ec7e58fc71f620b1c19183211fae3f7c1f48fda89a3195c374801700ee080c0ef87e3048a00542c9857f007200dc03c84d114a228dc53881ff06060edc3578a6d0d1e19bc81e8f910c6a06dc9f444d183be4c4c2c9807900321f8c221801700ee080c122801500e613440ff81ed14a6296c17e89cb084e0bac88882cd21d113460ef93130cae1ba4387859300f200643f184430afe01dc35784d106ff0dfc559868f1581134600b8077040609142688a47147a109c31f910489a31edc1db827f0cde455c776938d09a246d2337c03900760b2c16690f921a6406c878832107d243d232bc59300f200640ef87e30886005c03b8203048a0054009807301ae075c53c8a61158e07fc55b86af0d1e4c4c5458427220a3fa431fc2cd22ad18d63bc83b72ea107b601d803d00ee01e437f81ec802b00542c981d714f21fdc53b4015802a080c0eb85cf93ee16fe3fb89f28b03077c03b807900eb1f8c359401580e601e42c9848f0a2e004c10180d70afe00e401d84fb002a3f147d783211fb2077ca0d807500ee0e2a00ac4fb00e601e42c9848f0a2e077c0eb8203002e006403b87e3048a110ca0d8015158e16fc51640158b82077ca0d801300e6080c2c980d700ea00543f287a1029a16022e0c7fb0fee0e3a2dfc2252206134c88345b185d659ea0efc28703bd164e14392e503bf075c0ef457f83ae286c3fb8a14866b14842d641d78b62075c19a8a090ffa28520ebc57f0f0e075cb8987630b2516c618d81d70afe01d403b877f0fa21b242d8917d071516c60eb877f0fa21c0c039820300ee0bf41f94593a4721f420ebc3d503ad13a60d481951e750e9e13f867486ff1a6c1d3436d8ef64de20ebc3d70762075a14cc69b2345075e2bf88f7066a075c101807500e601dc03c837f25460a644c589e1141227fc4e38a0709d2280413f935e853300542bf88f700260dfc0c9833506da4a8c0eb859305320c0c2dc85b11566297c2df8a96853315fc3e3820313c60a645198a41139211e43dd96790e36461451b45b18afe075c01b83030b72170452b89d315221be4053817d1b5216c22e0c5b90f7a15fc19a82030c8217044f589d114aa1bcc100919310fe1fa4b9187230ffa348a2e0c5b9060605f41ce85bf0cae272a2dfc6410de216c22dcc20304fe09f44e245b182fa0e74b3688b88b2715fc951837f11ee0cd40eb89a9136e268c4cb89a1132a19043bd83030b264c4c4ce45938f1e4c522c7c20300e600ec03b829705d6080417e90d88aff0a1c56c83350ffa2a9a19ac1d70afe26a410189ed050e01dc03a807300f22aec01b92a314ae1ccc2f183350e06461417e89d314da145c17580a709f63dc22bfc1d7040601d4039807700f215fc4f989890d6a163c95189e48b1f080c34d828713f25d044f580370b8e1ccc2f187031f4a029c4e2457f8afe1904373870f050e2b64ba08a970f7626dc95187332b0e297c38183b108f25a544ec457f850e15fc3bf95870e961a6c9cf83b1143e468c4ef45898e061cca2bfc7330bc60cd491c45598f761b1a113c6f3044d13ce1dc82012f2251b2143c2030fe227cc14387ed0fe2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfa1cfc30502fa0e7a26ed2390e65127e06781e903a1126e17581ee87a31dfc2aa43cd8cfa47621e0c94d02fa597a0dec6f9014e05f40de839c875b1eec49143298a4e101a153c0fb0a2d0a0e2348516803b06fc1d68acf003a2a1c98983cc803b06fc1418ab1075a2b3c00e8a751012467452e8a950dea11e429085c5054e237c29485a70bf24b9456b401d8f321c4c213832914ba176c2f092ef152a1a342fb852108f6126c00e856886531c4c1d68acf0f6e190c37a84770652238446f88e3248a250c4b889690d1a26d489d8a1326ce0f044eb43298dea0ca2141c1bf05061bc41d68acf1366249c47282a7152a467453a8329936e17444da42a7805e00d423c85c5093d0a0e52e81bf075a2b3c37789b3123625bc494889d1112247c4958777054e275c1418a13065227c41e88a492c2e59a451443d1806600c41db9730865300d400189b5263a172454a87ed2e0a2b5a141c1bf075a2b3c3778777136624a4444889d054e275c3828651006a0f4c19483d113e20bcc14186ab0d1e0afc89f910f0e7612c48a543d1875a2b3c37789b3123625bc29887771252222444e82a713ae1edc3218715266e292413f881d08ea26d42e4926f15290ca60df83ad159e1bbc3bb89b31252222444e82a713ae4cdc52483bd13690a9e1d68acf005e00cc1948a1307820a9c1e289b4878309f413d8a4926b627c2194c02f006600c41e082a7065209ec18089f114524e0c1e6c7ed15ad0eb60178033006a4b9c55883ad14ba179438088b525c6284c1d883cb13ae463c52486f3125209f49cd43ada5ce2ac437883ad152a176497189d70bb21e04ba0958723420ec426e83d0875b4b9c55886f10efe561c8d0874b273e0ec44da89d7006600d42e391c912360eb432d83cd13f90f4601886b90d7616dc1e88a1d0cb22ae235dc031147629fc32c8a048d7300c44c9898d134e1966347830310a516de38887b90c8600cc1e8827d2326220c43f891b238a250c23b8659141629ac18196d70b6d196601980350d1e19621e8c9fd14860eb4347891f125646744b48a34837f2afc0df87f1159106fe55f81bf152626c456297410ffa2a720dfc9b1158a06fc4d785c7254629620dfc1bf135d0eb601980350ef6196a0dfc9b1158a06fc1d883ad198e23dcac38ac90fea2a721d6c9b1158a0ee41da89d507b2283a0dfc02f00620eb435d86b907a2331c0be81bf10aa14a48e285ad0ea20e721e8c3ad07a227544d88ac50de64ba455543d1875a1b944d88ac507a24d321e6c7450e8600bc018817d037e53dc42a43ad90561d0c4d88ac5005e00d442b8a5908f2127c46f88e70a5222242d685a72ed205ec66383ad141e1dec55586fb0e662a744a685ef0bda2a0c56492dd14dd0eb64d88ac500660f3c1e6830913aa0eb413c919290af26c49518ac4905726c4562802f006600d401888a3037e215c41588e30cb64eac5558a590faa179c20f91991f2a40fc845833b23e201ec96c48a382f605f466389b1158a00bc019803107960ea445191b724620bfc50789d504f20ca48c882a6936f00bc01a902e936700cc01a87770cb526c63fb8abe935b0d3c9dd48eb8f32109c38985f708f6148447584d48bff4f6c4278d648027004c2ff49ab802628c24d4c01327f51236009848c9307004c4c1418b8026062a4d2c0132685268e00997b69343004c8f3431180260c424cfc0131431267600996ac8a1f004c2874999802649b2186c0130619265e00991d2932b004c8e649918026531a4c7c01328c5262e00993349313004c8dc498780264f2a4c2c013215d0bde00982f692f3004c969496d8026489a4b3c01324e1255e009924e88ff004c23f45278026149a497c01312f1249600991f4805b004c01640878026021a455c719115524265ee83e307c2319a298c77723b914ae298852b089123d6009846f24c523ce0aa81368a0b133c3038505231a5732410c70f104102be07180ae89e709f427948f181c64b6a46cc3092259230e24a950087571e541d548b18c064a0a456c15f03c922ae3ca955891431eecb72486d8ef65e9a429c6f312490a2627d828883df09f40f7485189ee28fa427c5c319f11f0636b87c0908f11f4a7d41e187ba078201bc465006d060616c8180872b0c1c1ca452d8a5a5d1a41fc52d121120ee3c3933e906b1e1c99c433f8f0e0cfa1a2c787068920a63c39400846b0bd411a82dc904f1bb4b4348238f7a5b02410c6ed28fd20463db93588fcf1b5cba647918e124ad2280c70d0a011e163bd92ac8efb1dd43c846c78eea4e4a358c01308e609cc93846afab221854b6d46938cbe19fc96b42af855e58ea214c151020e158c214952a8ceb1fb45524671a41a0342337c7f1071d199e3fd8ae28caf15847f6463fa0be13348304635929a4b844b343438f0e0d0a2e7c1952af9060e04780dd106e20e493e884f10ba4f4c0c185ed03b916fe009831124a1163e183858e8b730244af04593802633522c7c7a92741005e00b8b771ae6171c6874017802e17442e28b5e885320c446c929f001a10a21bcc15b06420de22c0c3fd089a10422bfc02f01b6201a268d5bb2a861542260c07f00fa1aca25fc78f0e1a109c34a849b8ce224bc26a436b86ce4dfc1b543e581aa1c9c950437f82be0d0630b81e28547115422e9160851311dc38684d4850f0b2c16490fe848b) (ReplayFast.packedGroup 6 0x96419082c2935b0c844d64a99809a099404349278c2e249a54bc5c1182a1ff46034a95a5ba3dfa33ac7f50ce92a4e6bc838e9523022cac846a388aa104234fc6a30d3e1a646c649b9809226e2545d12708b2446a543cf2b0e6a3cca541cf570e6a3d7a53fc211070e0cf200fc5570aa6007c0434a7981b6039c7e84a778e6a414253acfd10e6a3f5a538cf770e6a3dc2537ca6f01c603ac7b84a6f9e9e039c8504a6d92ae063a52eca5d1f7a036c7a745d38b4a174a08fc5270aae047c5054a6ba0f21cd48384a67a01e1cd480b4a65a7aa4f447e84a6382b2485c0ed4a61a1421cd4853412d82b204b252fd0270e6a408208ec4690239297607180dd1e3128f68539027147a3dda52dc27d0cb5296623985a094af295c56a87f115c5047607d811c94af1fb43fb8adc94ab0e3c529c7f517a1294639096e28587056c161492397ce248c5f44a4f81be3f02526c4b12b25292e0278461010d2926010814c948f05640ed4a4582d20d740a64a4380823eca520c0df01ca3c5251fc4050aad0476ad4811c947b056490b8fcc947704540a64a37858e0b2c7d44a3581f61472519c73b1f4128c61c787fb193928be39d90449257056ca29812a8be717cc2f58b62925324ac4944a2d8b42156c515c95927725832298c4650ae205ac2d044f9870e14c2055c0e7100e206493e88252b9a13e40554a298f0e0ccc3b64a27944e28a412f825121e928a651390e704aa4432513c25304c209748784a21a846160250fc6030fea3602217c5612afe50dc2174a1d85b209941214a1ba6ba00b250cc7290dc5257e15481af12bd285628184ff19c9284e34d939094234604b3a932500565a224e9c303076607bcb9787848347067c0d18f1e855341b4154400b8592002a315c9d30c5502b67de8fb91f863eec0568fbe8853113c2658428941f3dac80e819d20f927de26989f6941b17bc5a64a0b882a00b2504c7fd164d281e3f88b2a82f3050c0bc4a05960a1ff457f463595fa2bfc57b8af915f618d45814669883219a2501c4690a39122e0c9848b0059280629093072f4927fe07c873e93fb1e1c32587a728dd27ee0b980ff0b250cbe3c3832e93f3148c2cb855493ef036c21449f388d250c24f8c75b0ed6153a4f7c4cd2bfa516c21542e38132027417149ed82b60c8464549eb896203ec234816d2b76595ca9d8087004a084ca7544b989724fc24f2c0fb08d257624f1c161252107d633081f526f5278607a804902ee164a16dc1f105b60134236866124020aac23f840093bf0204ba449db89f619e21d5c17d0755253e0be839d117a253a4eccff920de06a47a04857ac3e23a242ac85510ad27560fc824693a306544e8462ba0ee18ac84749d38c26185c83849d18c56410a4e5c19b032a411a4c9cbeb174630bc8d18d0a8fb31f644e289929393021428e499393262eca4e3cb4f0bf22d6a4e2c9c50bde17cc5d449c5976e17ac5d849c1804e04ca42bc8571735268617583a68b6b16d44d049bd833a065c806417983ce05e24dcc0f3010d26de3309474936b3cc47bd83211ec90f0613e83c09367523c0e981cd01e2021a4d8c04d04d2021a052c3010149046e08d876d2656064a4d7c70f0e1a1c245f849a7836a06bc80a49938bf22eaa4c6c50d0a16021a4a1c6cf0d92012402784f4925724ac2f785f3187524ae62285f9187924a66288c4b0bd6310a191c2eb06451a062fc85fb167919b63368f55215606d4806466d8cda06ac34049278c5618a48b8492389f62fba48fcb3109f62d0248dc64110d90306060893c91cf3e1481881a921650a7e14f86531025238603f808505f900f601e8ca509fe328a46cc8d90e761cdc84848d9a0fe1cd484048b5838216ea458c737224921b61dc886c90af2dfc1f18b8c90ab215442b48a39146333464783dd1811228e4518bdf07c63192451c3e107be2f62444cd2111112276ad495ab0325222690a88b11acd21b613e86f90ab1215e5c983dd170d21561f083df16f9204e4098bc90fe22f12336c66d205520ae99e81c8903b0c2c10c48139026506c5c74813978a4bc45c187e31786204c5cb87fd24ee1fdc5dc83b12b0e2f1a409c7d9012a2f1c3fb8bc48e8b1db42a7840900051d0e1df8b9a812b468447b9387012a31443fe8c5e87530c5c0c483a8812b0f2c8e780948de70bac5e846f198e2140c6474681a01a06bc79441df8ffa323a04ad22f0de223dc1e58813012a35b46ba8b63077e077a04ac8f7012a365447b83cb2b0e1d1204ac68110260c6c47b83cb0402561c3ea86f31a222de4a4e8095043a5202379c30106ea1ff43a18b6c8d0323dc379868119291bce4098c3f0b7a23dc1e586f323421a0464f8c8f0faa31c45908479014e1a6c281939528f61272340d3a30da21a02409c8f717a21ff48d08bc08ea31eecb5447458ffa35fa0efc69b272a24a444e81df234632123a1c69b10d91c462898f808e031ff45e846f187964c5a377c08326811aee22b84108d7314cc37089570476598a145c2410515154ebbe85528d1f16541c7465b8c86109c40946598d9e1b5c25595972bc119461e388d88b8b243c4899261104502a6183833e80170944a15882f0186002400580a886fb1ebc1be45b78216157c09c428f81b65b6c756428b8e3e596c21d80d505ce0a3c1458311005a05149d4456987c24ed2298c3f304d6)) (q (ReplayFast.packedGroup 6 0x2b320dac5ff145e06d457989f68233506c97887e525ca1d543b08118825b4b94096428788de18b45e4412da8364bc43f287550ec20a1c5e3811917ce18d44af970903a25e6c03e80d905ca48945178bdd14c2180caf5831b025918d6a0d92f1039a073c0b5814d0042041406b80d905ca03cc3018a2f17ba55bc53041198aa604644af9709157a074208cc1cd039e2fac08c4287a30e1b5c36487e50ec21d543f1941b25e205d4ad783ed07d607ac2d08a590bfe28bc59e846b0aa64be41248bd7265e0f5c31a819d11b207040e183d50fc60a1a5ebc5e9116a16ec0e18bd697e32364160869714c22b045174beba7ea18ea55ec0f5150718ec1724a5d8fca461c3b193a689272a0c24990be84172af41054a41948229725f4c62f0c66509a5f3c62d0a252e3639a8b3496cb2d940cb81951e492bde57b8ffb171a41c257bcaf7171a065c7954af795ee403a5eecbdd14c129ae535904e97bb17fc0d48a2e978f1f8c23991d1178d2bce39a873b221d0c6636c86c9057a2bcc18c4b93831a0c54016484f972642da359c4730d6609bcb0344e989d2419a160ca6111b2213c0ca82c097b7151c25e496192c20aa40cd81b11e3929060748a4097b33edc5ec908896af17045ab87fd199605f46b247058e0a0afa5eac5c1152e2adc5ea839097b30b3483d47e7af661f9a5ebc5c114622a5c55b8ab317ab1cec00a42858e0a0a1415e4a658d925dfa527ca65149d286e36b86c901fe03dc50d935095a3094c87c436b958a1ff41b54a318b8228c46464ac7aa7625b4b574a778e6a2b1c832915f069a44e2538c73b14ed28ce2e58b968bff29c439b8a328b9717fc2e54a6b8e6e418a533ca8314d606745334a318ffa28c255cc07100da16821b5c5c11a0613ec6964287843e2ae4392836b050d2ae68be9309050f09241438ab315a22afc39b8ab8850f1cec1434bc98dde16825e3c7e3261a0fe252fd43b145f297c39b8a2e975317045bb87fd16d52e5e5d48b96978b25b41ed4bc385665aba5d4c73b17512ee6237851c92473f4439b8fea850f0a1c4914ba98e6a44a25cbd1230e6e45ca160ca5f0e7228ba154c2a90581213e46c8a61172e065439b9044850f1cd400a4245850e0914427911490a3534442887371d392e5e83f9021032a4282530d0c914c12e4e7c481a920692e3e81e81a91f2104660b5814d0b4204642a9400b82aa002a050c48301412e0e7ef84cd22852d468cc8b5125e92bb6576904903523e92575caeb170606c40d68f228c6b2bec31a4b51a9461f02580cb5116012df659a8b8f200513a65be84e9032e3c8a5c7c1a91e952a7654e8b8d1e56065c7fd4b8d832a06a47a14a9da0e23d5c0ce8a9c97073dd40d4902489771b2c36d84ba96ff1b2c36d84c2867b0cf48ff4a1b8a7e509a505c47f14160ca240ed49d0752286a19ec81d0679172e9ed85cb16b52a9636e8c20909f0b3487745ff909e17fc2e885c919e52a7e086975680170d3c0054a438086290a54dc035005e2a7a4afc16b147524ee54d8aa521aa096c88642a992c23ffc0cb8f2e8347257c15481a312763fba5bec4e91fe52d9679e81a91fe92d5e1c784ff1a4a05f46574b51ad6a3e1c0d49032967b0214a194b35832a065c7994af38d921b64369832f05790cc619880d08dff1bfc331433186622bca586c27313710ede5868b6b076e2c8a596c26b13712ca672d8e4f034e38a2143c28704892bae8528aeb200d18d648f86351586449a089c1710226500c0684b2196422ca47c381b31f492ca60d781b1229d2c867af90b503764342581d515021a51c40a641b996422c0c0dc8f1f0376404a590cb21035e06ac0d98f2e96433e0c0d681b11e4d06e60dc96bf1eb52c0e7a996bf20152c0685a9017036a3d7a57fc69b0d2a341a48fc91f0a0613fc5964afda02e3d7c0ce907895f7546ca714af988ca111a57bc19d1ead2bce0b8930095db06b40d88f3295d706dc7a74ae1836e3d7a56dc6410c86364256cc70b15b52b36566915a95af1e0ca274ad1983e1ff460e4acda26e0d348314ac9862e00b2563cc8d09fe31da4fbd02d2282452c82b91491fba3e0422989f6955f14dc5578420958b28541c74a6f8a8214d49fc494582b22512194c32900590e4655b8a6f22b642441c8914a9587456c16391089583577c5234abfa26e438c190904495770c844954ab9a042442c19090d6912b1ba43768894956f3364b5c8d8e954f30dc62c8c4911d63102537ccc7197632c44758cc2815b02b478a469794de2a9a151c697054645a422691649487011c5214ab5985613fc614469f8d562a9434f8a9b22192ac655a8ab095372a9454d4ab582a6057c826873920a92a7e54f8f6e94df03a45374aa794de03b40728f56947b28f488690d90642409a350c4ed08ca2a9a34ed43d25fa204a14fc003057236d474b8ea7053e398a151c44f05451a5e34e86a10d2e3632559cab3225e41641a790fa95672acc829834b20952ace1a6835121e52ac60a9815f20a50dae3d1836a955f19349584aada94652bc1a34aab8d661aac13796fc954f1c8c27884ed090a1112532c0e914c9293e53280ed149d2a9612f825704ba289c86e4a9f9f2e1ce47c94a9da01e150c862400d806a206441284972b4a003498d4a8b953a2a2a54dca9b144f0934a588a26953b115422e911c9537096413090d88587) (q (ReplayFast.packedGroup 6 0x284006811f030e072a08fc11f0a923e64178c7bf29820cc20e5c57303950ade07b8f9905474a8c1eb80bc830f3e6495195bc823f3e642cb852301424a8c98c877f0f9e155c15b8421004a02ea050cf99001a028408f82f10a8e15242cb81870f7e1f3c98c94c10d921b3c3f083310f4a15bc55584eb05450bc608f8bdb0141047e050800d08de230cb148bb900d603d40e5810d12f23e642a481cb0ae61efc19840a19f32230c00683f903d2028498985970a46061c3df877f26320f2c3c087cf0aae24bc368813b0842009408f84012b061a843d282a3883a2bec2f7891f22e9047e291877f0aae1efc98c8781125e074a050c0510b2e166429182a30a3a4a8c35a948f010e028427181c501a6560cbb387550eba1d8c17886ab023e12bc26f81f703e609da050d48f107e11f429181d3029615cc2b881472c6e13d405086d514ca504418b8319061924be2cb814b0ae62aba200c77f26321f3c2ab84010d9204ec27548c3a5463e623f3c4ed0ae2074a151c46f1595003600681c307f100360069715003f4cbc7bf400d801a3e643bf92a30f9e0adcb42400d9f321efc3bf92a326321f3c36486cb0d9e007c27a8f990f7e1dfc95193190f9e1b2c00f86c90b32144c00681c12b061f843d286ab172e0a8c3c091f085471f9c2f782ec803f148c2b7813b0662155a006ca411f321dfc3e786cb26324a8c3df85970b32144c081801f021e151c8f88331079e1e843d2856f0ae6064c3558a432b522e5c53085ff0546093455881b1118600342f79162803f3e64951851302064c643bf85970b32148c2ab801f084201bc0c289ad125d17ce2f7891f0be5271e07a91a4938b25843df83d5023524ee513893a935b15cc0e849618f8a4dca497c7c5074626a43b648319eaa0a6c84b45f592b2211442492731062242c1758eac8bdf24bc2fa8b4b0bde2cfa2fac5ed0bea2d8a497cb6d168217ec5ad490985923d9a45aca5f11b122c63108c9a8ceb2f041758c088ccf19d43338aa885db0bb445891748fcf28bc0db85fe8fb31f644e28bc08d6b1e0ca3046a18d6a1aac03e826928b2035a340c9090d0233741ee8c9e8d03242460b46638cc61a0459f85fd1699198e5ac8b630bee2d2a2f9d135220e410c87089ad20c116ee69f93d9254e35fa214caff08511636b4b858d0bf617e468e458d9a4a17f46a044bd82761aa48c44415953e27f4a8a42df8d921b4416f431186225bda1d0c159024d084e1098ad685c312f4170819b03623d22170d077034a3d720fcc7272c6e29b40fc82e0862f1054a088315062e0e84050802c8a7314e45b685f316b114e64e385f314191316262853920ee068480a4539939606b480044c5a126411c0ca90ce897b3e8c8498197219d120e17383e527c50c2ea34824b06160cfa19ec26b06790aa6154896109063cdc0db8fee890706940d08f1e861b0c341ed888b15910cf619e821e885331546844119a5ca046424184bd0852120c08c85430a8e12f4ad787e70b76131225ed41b153d120e08c853902e22c0c25e848325e25e6a25ec4830fc61acc08c85470a8656bc25e8549230e1b2436b87cf238207ac3f1848325e2506c8eb8119153e56bc2e583ef1462170453b8ab28907120c08c92f128364cf454f81d12b5e120c08c85430a8e16342ddd2bb230d163608c941b153e4bc499e84c4890704642a185490a8e1f8c978941b153e461c36486d714ca1f3c2618483238256bc0f58a3289070744b8484831505130e23986630d55120e07a855301ae120c261455388de4fd220ecb970bfe069446c439181fe18cc8d24119a5ca046420e85bb083a4bc408c933d0b1a154c3f1816b009616140e0862f283605348c38a5d004e008429f94350d921b5c497824b2bc24be42f386a107da170454b8ba9156e0e445ab8bd88d43297499e87e311b22f5407b91db0fc60fac8f083d30b822ea455b8b57157e2a9a2ddd41b25e2257cb8e458d82321634350858d083a0464a0d918725e24b944af92bb267a073c2358a1a8b1b107408c85bb08de0a9c8c294b90b1a57d417845bb883a05ac45a863b0b4211ac2dd48b5883a046407b816b2836543c0a646b388e64742350c4b10b770bc43f24553896a2f9a20ec119083a10a697885bb03a1107645a941b25e204643f187e70aa612d431786a115f21f940e987550ec61acc59e94212c22107499d92a3049210a4bd583ef23fe17045188ba9156e2b3453c8d2d157b1ff469b4a79970613fc53acccb076a313a214ca2f0b822a5c55b801508522b0a2a9c7e50eaa1d842a98a1b83d65082214c73b05da29d4890905101c210a245ac1192b7a22d40e849f7a7e2072a45ac119098a1f9e97885bba5ca4cf2262c0f727e2074a08cc5bb02d6506c0a6802112be4bc408c87e7098a178431d85070a22035c0e744c5823216ec0b585a108de11ac26291868fcf56bc0e292c1230e2fa450d87e68b77046497885bb25ca0744b8482e501ea1f6a31acaeb0e6e2bb48688ae1202d16ee08c95af03d607a48c392e50fcd0dae2379622850f11bc5e441b581ca29e2096d11d0e76459208cd41b25e204b497281b507ee04641fa8bc72f360a1c0bb8a3b0c6906d63f192e515f2461c36b86c90fca1d843aa812d2f26506c0ba95af03d61684a1a846b0aa64be42f488b50b76070c5d481b507de1704518836b156e) (ReplayFast.packedGroup 6 0x433a305c61b0c4643322facd670b922db22f9ccb5199917be60a83e119b516fe36e8769135249622dccc1924ea337a2ccd087207606747c74573aa6202ecb2b809709e1131695e960f09890b861be854305c102ce0598a0a8adf1fc46bf42c3999a31446478d85058630222b4cd05014e2f021bec37d202a3d740ce90768987130c16382cb1e2d130e4848f1a892728dc80c82c91f59100660b87151b350df61be9001032e3cc21bec1a9032a3d22197c003092e12446e042f181ea146a161c37503c1087e024804f09d907fe11f802c836b20c484f4103a32e15a2006c00d0ebe1b4c3f481fe801b00347cc83ed0b32165c1618103043e06d417a89b90cb1087e951877f0a46165c3e784010d921b3c178856f09d506d67cc83d7001a040c16183ed07964a8c5e185bd0a86087c29f92f70cb206040249399062e4b741f480d30b7e06d40e38573065e130c1be87350a06124c4518b8e86fb213c559837d014e21520dac573153a299c0da8b8d1526228c8444573865e2de43fe8b6c8a6309fc2ac437d950e3cd47d08f79020e0df2261cd1106831ff468242c386823e643bf85990a46165c081800d07d20fb41eb83d507964a8c9979319262648ec5e19625058647c4210d51503990b0e2ab82c3084206141544341a62600341f685990b2e0d042b984c32d360bda261c3ed2f350d060818f990bce150c2ee800d07d2087c1eb83d50a7e4bdc91d82c317860fb42de877f0b32148c2cb8c0505ee0d0454e832f03f10d064e2814b2f350b0e2f7891f21c244d482191750f5e0b0a10fc53f0efe148c2cb86b3043e58920fcc6a1023e13fc6744103801a11bca1892a3001a11bc54a94bc801b0d0408181f910a200342f3832f0a264b74090434182060cc63af86d30fd23dfa0ffc32f024107e600681030a7e1d5c365864b0985077e3e6962a8207003408181df0a7e1504198847307d6148c0ba81c103d226c41b38f990bba2aac3d289c483bf003429f8541020611cc0ef87a5098614c455586cf0681077e0818473066205d40f48523180a021c13781f90eba0cc40e9800d0b72040c239962907d605d40f489b106ce4c4c2a1853f0a820cbc7cc85dd0f9a0f5430585f303fe1cec55981df193d07fe2fa8a0f158a2ad41ba86f083f30cc40e2810308e600340f4931302ea148c36a96290fce26c416e85430a7e150434683b1065e3e642ee82a307ae0f540ff89930d4217d433a87fd03f11a86281811e8beb17d42f791248cd7469c75645f58bea41fa315c44f13dd17d67b8819d204114c635586fd09850cc6006853f0a4615040818bc707f23dfca0a9349043f1e940ffc7bf0f9a0f5c1ea876d292e4ca433541f98de6305a0dac61513a218aa096c3fd089a10b2081c00d025a11bc08186d52c51040e291800d0a8204b42378543285a1d745dc851300fa01ac07a92dd273206d47cc87bf0bba0f5c1ea821f065e0cc42b98531028e052c3b682b1138a07e44ea81030bea3d7c853909903fe0a6c5c345f58e6e13a457d41038d422bec0818a3c866304b43ae8bb901ea0742081c6750ffa185c0818a54865f1fc43fa868e836b14fc291854108de4be4b2a83310d921b3436781b5065d0cc62899399177201f4291846f25f2595437f86c90d9a1b3c994876d036b15bca2f41838ffa1fd45bc412d801a1d742a085990a7e150c09685730a6228bc0c181c1038a1f9c0da83310be906d646c931305da17fc0ce81b483070bb40a3804b0a461ad4ade84ed0306258404993f1013e064c194807d2db2502c1fc4183945e29840ac88d9058222d40848183123e248a35ac2ed17ba2fc40e384ed262606d62f785dd1f3104b600685430eba1a5c09681b506625ccc2fad3bd07ae0d0675485e8836b56f42ad8a2f0d2e25644218151149e298442d834105d904b60068543145e0544083855b12b2211441c8129063621242cc8597145a010c018853f0a8217fc5ee819d11b2070c0da93130d6a22bc5458f7f0bea1cdc97b83d7014e04b420588128ebb1b5400646df833a236236ac5e71f311ad61f5893a8beb1cec2fa89228d5f216c42e884324e6568409c46a189d21abc350873716691abe0d481970e6e400a350c7371e951a5e5388a6a8cd3042ca854659a53213b2305c4c3136249322dbc0dd03b915fe07586ae830f05640c3430ba69e0c2a2a4c189172513be3dd96f8813f027c277452d82c216da26fc0410afd0de612c8378849f093c9f544af82a2515a246c6d3154911f61e98a7e883b1e0c33443318dbe196218cc24f2c990c5e242852c861b055cbd141cb84ea361a0c3c0e316d1047e69784fb1a09040e872829b1f4d02be4218958801b003405783eb066e5454acc81cc815f02bc1f5800c815f00340e5800d0206047c2cb8177172e28bc53081ad145a061c5178a61035a1a5c2ff8ac1148e236442e81c7015e1254535411f81ea230c5dc4103801a0fac08f8a4f001a148c08181cf253226b418691df0bb659fc914969b27e21234158430d801a072c0498a61172e28bc0d68a63148e0c6c42e8839074204140c986bd07920ade158960e8207047c006859702064c4c94c84ed03a200ec13a8bdd14c22e5c176860b0bde1a3c99797448397505498c8f98823f3e6429192a326321dfc3e785130aae1b24367813b09e902860e8969b022a00b2006c0a1056e)))) (q (q (ReplayFast.packedGroup 6 0x1e9c93785d52d361f0411f818a804b59d48c096a5004a00a40c28405082e0f6c50880bb0d9a0e640d1430bacea5064b52968306ce00940c2807f07b654548ed81a2850701ec14142899142252a08fc3f5178a0fe200fc01f25ca00f45a08b4f06162d9c08f8427071e5dc499792a312662d6c59888ef0bee0a2208fcba9007b007c08f88f700790dc623c8750807b007c972830b023e00f465b8d490c861c249978d3d0efe4e7c9518bab10da33aa01ec30b023e15a42dd83c5198e32b41b8847b195a0e3c25f92a300790f1600f811f061610542b485bb071e4bc40be85210d061d4c2fb847b07891d4e639973f17dd1a0e6018c890efe4a8c1ee8305273e33fcba98bba8b7732fc6b08d230c861c241c7875d125a1dfc3de939f25462ecc5ce8cf304fa5c7a2b4d32f023d1056a0d801e878b16bc94a9770873310549828366823f0e3c00f811f177a0c2c2e08d83078a0c2499b8bbf0dda4b9438486431aca1eec6a68d2d08f65dc449691f711f25b7c1cc43c5871e1a5400f8bbd1aca1eec6a68521189e1dd41e28c8d014a4bc460343c5803e2ef46a694b91a5a5dc449691f72dc20e621dbc6fd0d050d5e998898b10690c2e3f1801e823f0edc3ec801f023e17046a68ccb1aca14840be838f0f1e0d5c64683050ad20f141858c072ef251941cc8d7d101e19043b987528617251c45c89312e720c2a2b4c38f0ad2301c97283051a9a1e3c6b2817d0a4234b41cc870d08f6243c48986c324c21dcc4118d7d28ca2efa2b4c38f24ee0c2a1abc38f1aca05f46a694b91a5a0e6448789312ee20c2e3f18d82823f0edc00f811f0a4a51c42e08d4d071e1f8c9788d830d2a332c6468305180e49dc1ee822506ae0ec418585ba87330e642b48d4c86e30dc465b43b7876e007ca0d92f10fc60e3c51887f7152e20441ba8ccb03c2360a408c7f7189d1f663db87bd1995007e00f866f8cde2db2360c77907861f2c408896b0d825b4200fc66f003e025449147c388f648fcbd243999a9a35941cc8d2c8d07107c34146df826a4f02341c7832d11031607080c48bcf0efc8d145a78d364e520c8c191291e267a2a8c5a7033616ba19fc1fd2331007e00f866f19990aa618187750d85007e00f838f05523dfc3bf811f0cde353c36f8d670a42154462883d50faa3414b59890f12262214930833f191e251c604974317820ee4be1433f87aa0c1c1c0833f03fa4e7c3418bc08aa31ef41da83030eea1b0cbb48d050faa179c1eb8bc104fa0e7445b8899072635fc20f91992fa21542361c7bd0d851d7669e8d612ee2348a39dc17d07311cae8d68f7e8dff1484bb446b78ebe20c2336c7c30a4a27f22f9c459082116ee880855f21f9047e08c811e8adf2d9442345699aca17dc6964371997e17dc656433d860e0dc2154c78b06790a1e3ee866c823f0e3cb9b828712461dfc59e811f079646c49c383f5061e57aa143c9230efe0a1c1d887d312460a1c1d882a90faa1dfc172811f0a86068c9d280bc8553248c14383b10faa1dfc1728b3d023e4fc42b485dd0a864e9415485388ad30e3ca5d939716421a6c2b742a98be60ee43ec428792461dfc172838f023e4a8c14385bb273e02f42b482a90f0210822b4c77f273e5db4951854315ee1fc43958ccd0dbe359c6828bc10ad236a443645bb823e248c17292a327e205ec3bf838f265e5ec49cf85bb0f024c64a4986ff098916ee997817b25460a1c3bf8b3d071e14fc2a186b7239e1d749cb85bb0d362c0235bc7cd273e0f54b4486ff0d6e1fc439d8735199a2f0462881ef1afd1bfe2f987d9125216ec5ce86fe92473e2c1c748f3aa7e393a081c3e102062572473c80f12ed236672e8e090352371a3aec75d0a8614e2444c9d9137a3d540ca8f28908f40247a8819d20d51ade7cf90430352431a29cc8e7134e3d740d58f308987211c04344938cfe550466b43298752527499d8957124e00b211bc4930352130a08fc119003e047c1f783eb284211940ba8a592b5e23cc7bf931f2699025e2ed93f1016e025c35b411fab5e047a10fcfe52266445c82e91010017037c005418f8da61bdc27a4037ae1e063c11b8235006d033691180cc823f05d408c8a5903d2047c10f853928422cf4232846b1346070c069888b06520ea41e58f7e8a73047c10f81e928422cf44d181c301aa2e8429c888907da0bb229cc38f0a72248c1f688d90fe21b7a491d42111130fcc47093851efd047e491838f1efe473c99787d51112047c2b749278ed64b0a08fc7f10d36047c8ba492387da3dfc99788f29213029c4da48f391120bb2194c95706511b7e6b3817d199917fe51786df0bfd230e66b9189147d22d692c83da90ab33241fa48318eae1da43b387448c27184c49388308c27249c86686132185213e4278bd30ff22f42427c7f30fde2f3a424c46d136120fe080943e9063189430790c68fcf0d3447947afa4fe078a3aed14d216606c47c246ff84fa0c0c100972c8de724342d746f1a4fe4f4a1e2c6f1078a0ef45ca46f1977e0ee466543b7876e29d41db83bd0786308a377cc090fd6301a2fac5f51b151b563f88d04867b1e3c6a742fb85f65d7a155c2ab06791ad607d93f080ff01fcbd0436784820d9a359c26b010d1a8637782b113920e2a32cc46908c6101a305c7f11a1d182630486590c1e185c86546098c12182a32cd1770c52) (ReplayFast.packedGroup 6 0x1fc46bb43999176203c0be88910dfe344a1bdcd9d1a26190c37583ac847f35646cf8c15002e35cc2f7817d1155078600d92e503c108d61ef891083c31fb411a801f003607841bd40c184fa030485841e183d61ba48ce839918fe2a3c6a285c903c22fec06a96b12ef25ddc0e88cf117620454bd88479014e25dc4ab88e5047d07868ce8d4502fa17241de86e904fe1c3c1ee839b09421ddc2ac81e11aa50e668ce83992d625de43fb83c51a222f4429088e72ed10e66a9283990fee1a021ccc3bd03d61fdc4438d11073205f42909355117a5da21ccd19d1ae90a063c58c7a847f5c3424e4235847e1fb41bd41ab8f4e06aa119c1eb2d3603543938233046a470c4c694aa847f08fc00f801b233a1fb41e281eb0466221c1de86e90fee366c60b84011a22190c298423f803e006c8ce87a7035608543f683c50b9205f41de87f721be12fc60b830312d64714b8c423383d65a6cbbb9721030a045435c42158f4e07acb4d83072e4a483c0a0823f047226340a28957134907864048cf0835729441454199a3021b7c9d4418b88f614843ca96f50a3225ec8fb85af0aa205ec0d081a5201a105c7aa41038e9a1d1c3a786c30b5900963f88c14803b0af41ed401b803e009400e81ab020632ec6588cc30e1a046429085f708f6006c5f18a170fc61e246638cdb084e5dc4496893323ee23bc47d85af09b615ac0bd80bf026a074a00dc47b0bee1c343f1941b198e31a421382250bbe24b449991f711de5e9426a85bd0035040e0d592f10fc6506c0818d591a862fe46ab819918f9040e4d7818b03c20854119878f2ee224b449a91f7232a08c44528103190608941a942339ae232640be8103117a251a10acacf1ae608ec6cc41e19a6e349c6998c77033305f4b9f418b97fe2fd44fa823b1821007600f8025003a062c3fb8cb88317506c3f192f1077a07ac3fb8bf71aaa062c63d401d803e009400e81ab25e21f8c4d781eb0fc6331c3cc86430f6e046437486390b7a078421387f7198217dc0cc97a483c31fdc657401d803e009410a81eb230e1f94383871d0e4a506c3c4801c83170e9cb9781e0803b046431c87f70b7a1ba41de87b7003a08cc4b587cb0e820a041cc83ab0476062c5fe43ab9ade303c13f87c2873334945f985e104fe15646724281990231d411d8c9684670ef429491c504664abc5fe97bd17e508ce64097bd18e9085600f8025035707aca0d8214831709fc1ee8233255d0096012839907560096012801f031606ac6ce8d3b15be337c3218713084e08ec6bb8d9f0d2a5dc44968933248a23bc4aa87bd24de176c23a86d71a261bac27d88f90e7a135c13e827f05d202fc5e9937d183108ee21387130f32190c29085f708f6040c487890d11da24c440584db09aa14044b485650ad61cbc27e86992ca22284277882f0502030a0d5c18b004a007c3748ad90f6e1014223823b0c861e6421387f7078a16342e481aa888f101411d842703d6111c3fb85d50bb618e431d8d110b3a0dac2e88517223e130439b916e84771fdc6cd41abaf7a06663e1961f121d062e3f68415004a1fb456c818b237e0c2c24084270fe206ac6b9418b803e00943f6830b0902109c2fe81eb0fe2295c2238199089232748aa85ef0baa49bc2ed818b0c7218ec37086d70476154c17344818fe236620d5c47b0206243c47689312911066622390c1036606640d781ab22da42347cd90412c66150c31e4449884e17f43ca83df2dea25fc4bd961f232a48f2223caf9089245fc223852b0cb218f2012c02507320eae3f68240873335741c0c7f71ab509063f88d58804b009400f41038bee1cea012c1eb004a0d240818241070234ec66f870d042a35dc0be847b0bee1cec487891324c2251c4118c192f2a2f4a1c0c415069207ac3f8830507be34dc1d596f50bfa35cc4bd919521765b3c5e783d3227a06bc0d581b31f1e40ec8ae8a9f0bae56f40e842418fda0dec3f6834903d610141c083bd060a1e7429085c902fa5ef42fb935323aa24f436183dd04fa1ddc3b88c1717a251946ca4103804a1e741a481eb0482040c69d8cdf18c2367c9818399042a35da1ccc52102fa17dc154873a820710543ce87f1060a0f7c69b8c5d07561204b7a85fd076a35cc5e7897f12f6040c8f588e3232a42ec6879355032e11dc37584fb03361272120c7ed06f600943f687f7069207ac62f86e904820e0610a83c484831e7429085c902fa1b0210ac5d510b2176c31d863912be154c0e84025873200941c08ca11a76337c3d397250482306413f82150cda35da10ac70d0f7a05f423d85f70e76243c489851f24c2365c411821517a50e0620a879503d60c2c2fe87f1193a1e9cb9283812712088412083f907a630542f782e90d5a40121b3c7f11939040e62e8c15076a040a185c7f11a6d00961cc81eb004a328469d8cdf18c2367c1b393030eea0c0c3c78d770a4205f42fb830a804b009420ac7f119b500963f8802486171b0c39d40258f2a07ac69b8c9d18ba17f41b383b502063054185878300490e661cc87ed06f60ef420281eb0fee1c3464f836727120f142c683d30b9205f4bde847b23aa2f44411890e87331fb40f58399082915a620285c92f7a203c4b984bfa1be1ba498e4417aa2a20aa20ac6e9078a172420297bd101e25cc98e90de880b1fdc69c43c58fee35d21ccd52506cf)) (q (ReplayFast.packedGroup 6 0x4cecb0b80370ec60c540ef85488137026c978801f0036026c9b78a5d0fca06343aa8761031646cc52e83a3031a07ac99d87db03d6506c288962d2e1208d44ef816907f1062ea0d81eb0572062c4af86be831718f4b168555050608d204dc01b003e08fc04d818b034a4d6c6ae8d3b18c217dc29087bb07c20be45e989db1a26367c3c7877503323284180837503da243444c841b03fa0c920f6cc6106ea0c043ba82f90bee11ec29087bb2f4a16bc0bd81a111160c9c1db88971b2e19043be41998f1e17dc23d8521277e05ec2d7890f121a24c44059771033236720d2c01b03164d6c0d241a7a5de2ada0d2c09b0482026c11f801b0316007c10683e10b8e14842d191bf061611ec305827903da220c48685af02f606940d081a7275a222c17f83b707761fc462e8bcf0402214c39b82a083db07ac23d87950a421eec3f881ed18ba3274487841b0b5e105c1dd427988f607ac29085a3237e1eec9df817b0b5e243c0f6890c841b08fc04d85a3237e006c0c5801f07c20c2cbd2890d121e11ec29087bb03d608340f6c80b11da1c5c3ca8125051a26ac3e28a570fe231745e786ed03da36643908199193a106c1dd86fd0dc611fc11e82e7017e13642f084f70c750836bd2890f11c608343054199861e0662106c7f111262f3a0f6c42710ad062e04d823f0036007c0c581ed1a7609e42de85c7041a344a13ccd5d08f61eecbd2890f11c6306438d8ae3061207ac99883c726764db41fb82790da21b84149829109f20ea45e989ff05fa147c01688930202365c9bb8d1283db07b42d185bd041a1fc400b420d861207ac99883c7267613e420283f683db5d6c2d191bf041a347c5fc830903d64cec9c58baf18fa1bb41f181ec841b14843ca830b0a3200941f181eb27160d9a0c5c09b047e006c00f818b1a76306438d8d5d0bee11ec2908c610f760eac2e38d13041a0be45e982d504f60bac43f82270a52365c2d78417876e05ec445420d9aba34ec2fb847b0a4246dc106817b0de50eae69d8c191aba3184bd2890f121a221410682f917a60eac19fc2d51a2508360f58d5d0a422b8c63087bb236e4cecb0b83c903121d6c17f876b0a9232841fa83f70f3a09c498295eb0726155420c8d968317026c0c5824083db09ec23d87bb03da1d243a6918b2ec907b623d87bb245614644878747235d062e11f809b0036007c0f6830b08f60cfcbad85a3237e1eec0f5818b004a0f8c2de91bf14ae1fc462e8bcf193a005c1df86ed04f60bac18788e9044e36641dd87a716a246641db8141041a143a19fc30b0b4646fc0f58417031507b611f809b0f7610cc223847b2f4a243c012888511c61fc462e8bcf077e224cbe381ed1a1e0cfc1dd444781360c2a219c795047e148404d801b0616146420bd617004a0f8c1b343e183d64daa04dc01b003e0f840f59331078e4e2c9b683f701360e2411a43e1847e1fb42b48380847f006c00f83e1189a08fa202c97505f90f8600d801f0fda31341e242818f2e0a0217ccc61077e2f4a16ac1ed0b6207f60fe91991b2d0ae6a8a91f100f65c22119cc5f0ef2367a0efc3c92c2e4c84219840305aa527c15c82f92c4a090c3434037ab7a4fc403d8234803710149728037080a006c00f8233233a33143dd858917364a8c97395871952334c1d880a708f2190441081df17c908ce00f801b080a0f840efc72701aa1efc0f5977704665c8411a848d12be04540b4863907ea17640ef43e1803e006c20280370b1207ac97f84870e964b9c3f887b9194e2e646128cc119a22f8423c870b2cf100de20292e5080a006c01b801e85c309f4858887f0a52471479f429988f221b41dc8102806f00dc0f592ff053216242f1874b0e664b9c31d86e509ee0b845d88d5b188607846a942e1af3205f429082e10f1e0f8437f85c708f2243c15488e3111a2e2a1f0cba3185e078468542e18f7a36545e88d110c8209f437f8479014e209c487429983d64bfc38587f10b120a642fc8cef175a4b9c43686411aa10a660f592ff0bc61d2c31d86390a1a595c2cf82e123e2131201bc4870bc64a8c97387332b0e1b3c38189430e960ec40f586390c7616742cf898d0532035417b803703a10a661f08d7518962edc6b6829918010f863f88cf7188e2ed46b58bfd07c213ca202c01b00ff01fc00f42a58dda0bac13d82a480ff1d2c2f192e325464b9c0f5807e86d732e46538405173101fe31c863b0b3a0dac2a996570a2e074403f95150c69101629089da88031d34bb4423b976a08ec5e543abaeaa48dc449439f82fa11e42e3966b02071d0408142159a222f446ca891b1ae9078634d89d28037006c97281e1042a105466f4215842a4b9400d4399956e42f2119c1ab04650dfe42d837e85c7367c34a8d9c85171f741be4215803e006c0f08214846b074451d81ce842b085439396b101aa46740f597792eee5c84b4d817b2f62061408a80a10906255c1718a452f720ba4145823f07ea0ec411a8ca11a2603045e942358c16171c3f88d59046a32721b8c7f11ae5085610a81eb110d08fe1d58d72842b467411f82150fe2306210ac27f042a08fc1d5817d0fe235746ce8d130e1e1bac29086430b8e0dc210ac215004b009460c4215847e09fc10a83ab0fe2357465085b907320e7a10ac23f042a0eac3f8817d1aba344c630878f0a421bfc98182a88757) (q (ReplayFast.packedGroup 6 0x1dfc0e592a3273e1ff43fa80950269072e997809a837b144c8a4419981a6028c0cc87fd1869066604d81990efe4e7c99792a311ee034c05187fd1a4a32bc6728ba506060ed41e0419981a6028c0ef80a301a6180c0e58d21013607b40fe87f30f1e14842e185a3196606f41da819883fb1fcc04a41ed8efe170c69c81ed195e0c0c1da894f04fa4e7c5d241ed8c064ba41e5922f1a6252743ea821d174a08042898a1521c1072e04d80d3014607b42e692a3039507b604d92a301361dfc06980a303fa4e7c301809b014607fc2ee85252e2e1fcc2898ce9174e07e40f641ff8fe234a20fec6031a4a339436285dd0a4a144c50a8ba52e2e07b60538f9c83bf30e43f98c34839733a43f98ce481a7007c069809b8146026c0f681cb0ff631020e5c1ed0396028c04d81df0fc630dc62c84270be2317408c85870d2a45aca14917883db028c04d81ed03be1ff46ac41ed8396028c04d81ed03be1f8c0ff847b034e243c47685f10ffa1c3427f81fc83ff1f8c04d87fd1ae62ef404d84ff0be2180c66d8d99076a109c2ed85131a1e45248b38d6307b64c9434694af156d07f626a84271b3107b6051809b157a077e05187fb0135072e0518a1f013506f665994f31a51069e2e197a4831711ecbd28a01121e1894a3c40a3a5ca028a0a2ccdb179e305464e89a11b31049634681a68147062c09280a30fea05120d2c3b903490516051814503960254613979903be312c0d292a3185d069613e80a70df2460a0a2cb890fe62e2a092c18b0396028c09281df0fea051404a92a3037905165d687f31761049605187f50316072c05181df028a0efc04a87fd1aea170c092414583be072c05187f5012a06945db8bd11736170c0a241df890e072e50f80a2837b0efc6788cbd1a8a0c0c13e81bc83572ed46b5838d19ed04966ba8cdd024a2f4209acd1118be35d466e8bd1026a0696bcc8742833305f415441418c063dfc04a81408317028c301872a828b14842f5817d0f1e0aa42d441418ffa337209ac30307810496181827d02fa0e7445e94f08147007c05180d3a342006a064c28b1111028e01b92e5013500de00f809b0036028c01b40a5814e11e441040a383d64e2c0f5969b078e0ea49988293052200b437086dd0db20c2499d935b1542028c3d5835681475a6c21d868b0d1213d42758761019e19dc203941707e20e248dd40378136006c00f80c90146029400f809b03d6006c06480a32c2e313401b812502822a8c1b880250fe235645e785210bf20bac62e80d30e6a19e4443860a81a71fc45e783bf01a604d20a0c1cb07f223848e840d3a2a244ac90d89df11c23e9c06980a70a0e182a092caa3061e07acb4d85bf0f8a1e9c0a08145024a02fcb0b81eb2d360c3c3d38141028a1a343f88135982a2f3c2f38d92824b07acb4d86a90d4e26342da80870c7a18ec21d8493093e29bc18840a3806e31340f580a301aa13241f296b12ef25ddc0c582f503da08d4174822123b2091c0bd863d0c72020c01584f70b7a47a42998d4b08ea59941b88665156e4b1c38588950e7a25544a9924523ee19cc19a8d56814700dc62681eb2d36028c8db83c903be06341fa863d0c7247b4aa182870a7102fe3f88c5c814700941b887f10e3206646ac8c9d179e17e41f1827b05d61f7c88b897f13be48b411a80bf05a500de01b80a3014b10340d240a3806e585c5e986ed05f22a8c6268d7718c207acb4d8c190e1e0bac05282e32346365c051837307f2277c47091d101a613dc283873d1a26254c440975481a718f431d853f25f25954596897c8147306417c8c6117a60b8c8d18d971b3e1dd405183f907ea277c470921b23a23df485481970352420c8f8902881470b8c13d870f1aba367c3c78383070a263431e863b0b0a14fc3da8965110a0dec15286fd01465bfa052d61717a60c3c0f5969b0b7e1e9c0a081450d1a468c6cb86a9131a18f431d87830a6a4c8a01bcd9f18c207ac6508375006e049426483e52d621c9cbbc818b03da5c84689857317a60b8c31e8a45014e59947be4037994231846cf87751aba31346bb85212596306401b82e3014a367201bcc1918c2367c65083751aba1e3c6268d770a424b2c0f5871f006e0be45e980d3026a0fe44ef88e1046a2c340c08ebf0d121cd421d95f91d6904d660c8bd305d60ac439f8bd3026a141cb2b8d13014e36ca09ac63d1d36579c39a8ea481a709ec376870f06021dd4363894b11060eb419f40c98136006c00f80c9189a1fb41e285c92c2e07acb4d84bf21be1fdc4b883c317a2221406981a5182e5d544438d1081a7585c5e8830f0e3e06ac3d38c1702825d542d881451a22365435486a70985032600f801b01361fb41c08c4d0fda0f1429085c903d61edc37484bf21be1fdc4b78779193e202c3ce83010d820e4c9b0817b1b2a366cbbb91b7039a073c0648c1717a25454a9887550ec60bac92c84e90da2277c47096991371032638f81eb039a222c0e781352642034c21180c92eb2159a0d2c1eb2d3606920f6c1eb2eee257cb9041dfa36e0f240c682fb07ea0fdc1948996834b049406a84c90e4e1ae417a91c3090a263427841998f2a0a020c5c1eb2d36049406a83e52d1608f40c680a1087629b20a2c7a715461a14ace818b086e08e40c481451365062e3d386852b3a10ec0ff4037ad361c7c325924b236e) (ReplayFast.packedGroup 6 0x1e94bd89573042d01e67cc807e80e74c4c7bf81c70442473c96f8110802b01fc04b80a302f247b49898077002a182495e81b907d2074481c944b0fba0b7460488a3101a09140c885f4802b028c03f809702f247b403b81d102860e2c13a827117ba1a8495180a300fe025c0e88143071609d41368077262605e48f6827128960b745ee84ad091e0fdc0428147056204d403c83c9015a0e3c37782a100e608dc167801503ae1eb4152407987b60a1403c89850916028421c851a82f301fc03b80a3039e01240bc863d01ea10840e681430b26028c0d183e909d21cdc15c417980ee028c03f842106fa065c148838f039a1eb40a581431f1a0ae206bc14b0f521af4189818080ef01dc31e86392c6612d4ade81ce80ef05e403f80772b7a06640e380d6833301dc048817909a201dcade807f02f2028c06b814b02864cb4051807f0296050c1c58275058101de03f80a3012e01dc15b81ce83035ec411d407780fe01dc04bc6bd03920c4c0d3407780fe4c4c03b92e31efd01de05182b100fe4c4c04b8191236e0f249f884b9095601da04bc0a3056201fc04b823882f3028ca8a91ed039902b6427829500e608dc31482cf054a3f4a039c0ad036a0b2c039411ba91a07ea060c7bf0a464cbc08d40b78bc60b42051c0c1016e07ac0518141812a047e3f88f628147028c06083ed016e473c9a6870324764a8cb57931703d60ba403f9313016b047c1c780b50fea06ac0a08701034a344208fc7fd0fe233346b38bc11a0a5e6417040b7816e0302064c1ed0fda0eec62e8025179e2adc8d140c1814601fc98980c9030203042ca91450c7a18e40bc810103be58cc2de85e11532588cbb596652d360fd408f896d05ee021c1d883a3074a06240c6826b03f600b418b8419081207b40cc8d9f21be36541d78bd083331fb43058199179e242462e41ed8fe21fdc5e990df1b2e306416b91a283331fb43ee839881830604064807f0146030400683f481834c4c7bf877f273e4a8c0bd852305d20f444f98613071e0fd40cc83b107961b543f88ccd191e03045e04181819201fc29180a326265454a4991f10106020403d82210af615f43b187a503023dfc31e86390bc2588c27181d0830b06141198d9f182e0e6c66e41858fda182c0128cdb073e35ca0c0d32f273e46c417e81852e42110a064c07f01464c4c21081810b2a258c31e863902f204040ef85e1158e2a642b7819703fa1ec444480c90696327a0c0d3131efe4a8c3bf939f2d5e068c2b7837d039a073c44480c9029606040fe800d06960a4464741e78fea1ff410a814083bf148c23184690af21d544fc41d38a4608849ab857a833b107c3c1855481470fcc1fc81eb00fe003416983f307f207a415192a300fe148c1e583b10146079c0f59313033220341e887cd1406077c02581c1038a17fc0f6884923760b7435481d3071e1a040ce41df80fe148c1e881990efe4a8c2bd81110afa292c3d2924904825cac0e9838f0d02087c0e1819c83a71ff416141118a4615ec09d83d081af148c110948a816f092c03f40a387f207a40f381eb00fe4c4c2ad95152f5204cc0138021020a044411782d30f7e4a8c3bf80b7273e46c405183f303a6035c00682c501aa15ec14192b304f248743e6808508ce5a4434f824715360bb434b81df156604fc42588c103f21f741f341f9808645648ad9153225e183c94681570419077e56287f103f1035ebd4951503a61efc3bf80a302660084013824901ae26cc0ef9319043a1aac13b41df8f7e54543e680d30a861d7c0ef857a8147192c3d280a285a701fc1fc824b83d63e620cbc19706dd0926124824b01022702161c7f105850ae65be8afc85531fdc3f8802519be328493b8d9c843f087c307905b1fc244c487e800b2225090629182410501035e0998597004215ec21a80d6833b16641cb860f206e067484242a5859a43b214ac2a5052a3052152c7f30ff23062150cbc10fd62efa14ac7ef182d0a4e26993d28523185c307836e851b0984568428b8f660e3a069c52301a50a1e33f92ec8507148c3a2854f2eea15ea140c2212689080e3c58797040509ee4b185e884f354542a19499262215ea120c24104421552120c53f113d08fe0b78f8c8393052c0e4423da04606a47b941fd83fa3d3211dc57b009e261a110c7550eb215f2101c793192d072e021830c80ef024c0e88239028e29a4a4e933b00ee5a6c0e58093293a0ea4110933b0e6200b40e39209087a080c39441a7ad36052c3d481a6847307440e781472da90886b4d81d12f9a54c41e4933b293a1d8c4c3420d8f66582a0ffc1cf028e5a6c0fd80a1130a101c2bb81fe840312dc25384e7240648720ffd69b05ba07ec0508989133a100c50c419783fe3cb40cb8ffc83ff06a40ca8f4483fb07f479081971fe107f60d481951e7107b609d94830d55069ebe681a683331ea40cc41df81ae0a5427341cb8f521af404981a7af62261c0a381928333052c9e4822e826b01bc036838a81a754542a1857c814705b4980409b82ce045a03fc09b014601fc04d92a301361ff406981cb1a821dfc677813511ee4e7c65c81a5175904d63fa8d5a81a7026c0698199026a077c3f1932f0e1a23dc2f892a30efe4e7c0fe87bd03da11ec0d3817d0b8a275c11d41fd86d633020f6cd6f19ee296c5da41df8ffa034a09ac09b01a6))))) (q (q (q (ReplayFast.packedGroup 6 0x478c72f4013801e000c8f189911e0e12443108b30800b0044039800f000600d42048e5b000a01440b891e31e22116403b848f09762dfc237952301f653142ad80871c7e09340098e230086054c97d86688027156c00780032a8e004c7878efb012256042698de680ef003c008805102e2478c7888e5b00e602b423780b500ee02c205ac46f286102c600780ad0022478c7888073016202d403e8bb8816b003c02886490d96193c326821b043204bc19d898e80ef00140078003081203ec35a94cd2b7a595c0438e3f098e379c14b824d00ee08449e9831b1de2082c73a40b1801e000c2048ef1023502b600791e300e602d40078bed1e21028e1c786490c9633f43488cfe80e7003ca6091e30142004403980a30006102400786cb237a1b4c3af87e90242192c2ca80ad0fda0492056c6d30ebe1fa409086db0ece003c2d98b811e25028e369875f0fd2048436d846f000616540c2849701460a9cade818e8147192432581891b910286369875f0fd204840078f0f0fba3b9a039c00f0c7500460bf800f8ebe1d9c0078071002201cc3178c05284101ce050800f0d9601cc9c080148143003c3af86d30fd2295a008c00f0022027ea6e804f009a012c3af87670c92192c6028ab91c4a2a2453e8a81150a1a44ab4944280e7545ca6e804f00960ad2008c5e3001e013c025875f0da61d9c60280110c5a38943f48a8902f22a32008c6d3001e012436d804f09ea1d9c3af8c050c061fa42ea8ce7269600dc4cd400f801e000c3af86d30c921b2c3278011273a1fa409091e32702087405081810ca61f2200ec10108de265a008c331001f027c007863107ea027c3658757001e1f44008801d01621b4c3af87e9024218b40b78271131a58742ea8a7a801f004404f801d016218b4318860307620ab41f480ad29fa003ca8a85e30baa0f4c1e3951502ca040405886d30ebe1fa4090864b00e658742858a9905ee5c943f6814480e7004c369875f0fd2048437b848914f5003e0588003006a192c00794ff29d21bdc92b80c91c4a4a946aa96e72799007604f80110da61d7c3f481210c5a18c43018003006a102436e86490d96192c3ab86ab00e6035c00e87d1057e0feca9b829f0d3a04443f68bcd028e2adc7868dc908ae058414e89dd251100762f1862d0da61d7c3f4864b0c921aac090801d0bae141cb0e8a7a803b192c32486ab0c5a18c403986d30ebe1fa400e94fd015a035c0908603000600d405f833b01461fb41dd860b156e2b4c205814a817f1b4c3af87e90242545406986f71c4a195200ec6dd0ed21b2c00e40738dba1b2c5b08073057654dc1fd407396c203ec25a83d32a2a01ca008c09f0c5a004204fc1730a86027c0b980bf02f506263f68ab6830b1fb430540bf8da64dd43af87e90c5e048405f94e503033c4c3ee8eee817f23643ee8dfe813f05cc2a186cb0eae06043e8875f0da61fa409087690c92193c0bd93c5068a027c18f87ed017d027e0b9875f0da61fa40c0817b0c92193c9e28769068a4dd407c862f0db609c44cb95eb0b36223c3af864b013e466cb1d82f31e8d027e3af87670ed21d5c24c809f29ca198c789418182e6150c36e876902f60ab45e197ab05660fa41a185e5116905ee8f1885082f31fac09041118c9204441dd417383d618f20a5d2671e19051e32586490d5606bc39b8dc8826b1fb43f88b76803b54dc19b95990039046e36e86490d960af477a88128223000c73486531db903260648ef31a31035e0028e4901ca36b2051c0a31d0a095c73240ad815a33ec72c40c9808e01046f040c190362ca205bc00308123bc432981b11b5d02d67878f030c2a396a00ed259003902b60b181611c95028e7428e92814339dc3ee8e6a813f23cca9f8e29033e37c204ec3b905c1025e038806b0a3902165e88d1119ba06946ba407fa9ae1ada03cc25d04ae436a03bc07d0102541200ac01503d2028c0b9807f010a01dc051801507d6473c0f592a3265e4d340a0801503d6028c0b9838b04ce0fbc16f826d00f258641f5807f2626047c05a872d03ce19d2016c81d031a00b2042c14b0f520e0c2919583130615f203cc01500ee4a8c3bf939f277901de03f9313002a07ac7bf4073ab7a27da00ac07f002a165400a8073001a01fa039c07f014600541fb817704e257ac0a587a90d7a07340e897cd01e6260c914852f0b0500560398179002a028c8f681c700fe18f42bd84e32ee501ce00a8073016e01fa039c0a300fe025c1588135002a18e431e8179262607440a1944b0716164c042827104da0fdc16e83b100e61f140c8818d079226a41d283a303f6028404f8517249a107403b81ed01921cdc62f8c1717a2468c6ca407780fe4c4c96583f70762028c0bc91ed00ee01e404e87ad019210a456d8d75182e02945e8409f895a12cc25281fe813b08f485140799eee409c0d490a680e701dc051807f012e0ac400a863d03a2050c1c5827104da05e41fb83db0c72051c04f83b128960b7404285bd02f64c4c29185d50bc2064c28b809d087e0af437282a90d02061200ac179002a071c05191ed00fe0a0403f8179002a071c2bd82210132012405191ed00e601e43e2819103120f244d483a507960e8c2f4852303a642e40ce8201023600b203cc0a300fe05e48f6801500e6026406b81c7044201e41eb87cd25460044060932f0222) (ReplayFast.packedGroup 6 0x12c3d1833c833b1fd43fe8adc833728944f482251509066632b91668327064c4df803f13761fc44e141978b2a031a0c9c7f71375064632f80b4831f0054587418d823204ba0c4c03f0306061a042c7fd0fea02120c3c03f0cdd061619980be8303066cae8417f9442049a0bdd45d27a505e61a7815327ad05ce18d80148297037437885b6828f11c44d84145836e4fdcb0441358c7e3ed2028c08b0082038c0178051251104c600a803e825f008431c4125804218da090c4cf030d031e02592c8813b4c4c00f4099813233c43f88cee813302740f5941b0232026204eccef0ffa33aa048c395002900fe3f19313012200fc9728b44807f02445ba8b530f1e00fc3de809d16ba14843fe8b6725ce2dbc3b986e70c82506c9788b1d01360c14144409dae821ff45b34091a626049434a8121018e00fc048809d072a45f49c1872301362c2c17581ef16864c642f187fd168102769728b18812304843768709024a00fc13e80c70c861ef40488b1b2ee224b447c847725462c5a048c4c7024a1a5409086ed0e12190c01f917d27061b2404d82eb25461ccc4a4891f0e7a007c4a8809d2e7a0242092c0c728362c7a090c0c7235a506c57340c7818e4bc404d40c7818e00fc18283dd02422bbc1eb939f07b2473c3b78b0f15f62dc44599365124224b418e92be8243089438a879b0f1a24b449a9195046222941a940c7807e4bc404d83dd02420894063412187ba09f417583a70f220ec48e78b70818f1e34923835881234a8c597403f91ee331c47b8b27007e2c548be86c90e66031a01fc8f7007e4e7c5748b270d2a048459195870bc61e0497383b116122c941ba8090824323dc504409da35a026c3fe8aef0dda02749518b36813b02744a6931316a9027623c827f0f76203c04e87e316e9026e5028ae501362c1208dc8331d5901de2ca807701634684301801a804b171c01240778bc61dfc3e786c9230e178c3bf87cf0d9e49bc38186e50fa64a8c973859523420f540f5807716f22bc45b98b2b03c22c4a03bc3d500ee1fc43dc8b5515de2cdc5b88b5f164e2c3c38586410a4211e413e83030ef651f203bc07716b21e3c5bc40a38fc64b742224099a6264bc431e92e528ee08d404c962d1492073204fc3cf236502763218715103d00862f18020804b028c396809c804318f4012941b25e24c4c97280b101ea58b4b848021013e0532058c235013f1784a3b4099813258b204dc7f7160d009604f809b004a17541b8409f813600942ea8d7681371fb401285d50789009603f85e10162168c04f863d09ee180c2de809b006e09ec291860b004a0c2c23c811b02fa105208dc7170bf6472c08d890f0f4a23b4999411b84061c2c2d5880f13021f7c3f88cdb07be3272012c603006e5dac3f88cdb02fa1c2c23c8cdb1b32028c3758643179e59acbbc8024813702c42d1809f0c0616f46898cdf006e09ec650809b1a7600540be86eb0e1a028c5e983d32b72306413f8947117222ec1d6880f0801026e30180371b3e05f4bb58d9d0e125cfc0518c192ef22f4a001c0030135045e00186708227000c514411180060aaa081c003022d035e001811281a7000c16d40d1800607d2066c0030b1d032600193f88183000c06840bf800614f205ec003295102ee0019410816f000c37140b580061db2058c63d0162005204fc5e10b4618f430185bd006e09ec04f87ed002a02c43fb801519ba344469c8c9f077a05f437a84790e1a0c1408180a32a4e2f4413f83d32b72305a058c309078e4d6c99b83f7292213e417e409f802a148c2de809f0fda148ca4287f719ba05f466e8d111b36327c1de86f508f21c2418280a32cfa2f44bbc8c16813f000c286850b106a027c1c383891319027e1e3809f07f6519c09886b2815b0ff421640ab9b32109c6ac40a382fa0a62050c91d0b21027e1e3883a805b5274016409186021e12039c0bd2d5e01f4039407f826a43da03bc78b0f2a2d52039d5bd017602f416e80230199004624a801080a30104055401388ce1a4a008c0e70a09003e07595c8801b1144217400584b227b2001c00f29820014008800d000603fcad78a952349000e007800d0142000c20486db0ece12ec2d985ca801b0034002800f0006102425d8633002100360508005001e000c3af86d30db61d9c324864b002218cc8f185b30fd2530400b8121030a124478387eb156d00160028073013d001600780030812004c5bf800523c6397c02894c5001a0304a72400d80061024028800f0026004425d8073001a548a002c07700e600143118bec80ef01dc311800480ef003c001840900262dfc039800500a253148f1800f246626447218b5b0b4a3c4a028c00f00a1004e0078073000a004c028800308121b6c3b387650c9201dc04880ad1b5a125c0518b330b8601fc0dd8e4f067616cc1aa8cf4815b003c03980050026014403b80910c4601cc00780030db61d9c3b286490146544c24b85c700fe06cc6dd833b016e16cc6af407780260014008807300ee0cbc0518b33015a395c3038e5c815b18840d88dc080ef003c02886cb0eae531491985cb273a1f5c05e800d05c9004e0028073001e014400980771cbe003c4c880030122372424b86231661024600794c52cae48cc9ce85ca80ef0044007805100e6004ca918005259a1454a60919f0b95004e00280730026)) (q (ReplayFast.packedGroup 6 0x190c2ab814f02d6191432088751192160435184111d8e3b2c22c85710c5a296476d40bb9b42094c13082591cfe3b6c733836306ca0642003c07900ca39340b580530c8a190429a8ed3002a003c7558007049a019c12e84111d2a232404f885d11623b2a003c56d001e01e400a85350ec21dac3ac80651c9a01746fd803100a6191432080bb08222324468884128760e847198007038e205406e8dda817711642268edb1d8e230c33f8368801f01e400a80651c9a01746fd816b0692191c32286430c820d747618e7f001e08ac43a887710722324417943b07421044719800900c2071cac78dda801f014c3228641049a019c12884111d2a232404f885d001e3b2a03cc0651c9a01746fd834900a6368432386450c86190418d8787271e0d740648e7f0a6a3b4c0d6812b106e20f443988cd0456019c208406580ba37ec0298da100f21e1c9c78307019a56bc1ae8361019207047658e7f017614d40e28e33008a01947628ed31bb604240d0845501c2554203cc05d1bf60d240298da10c8e190409f8edb010e3a540a988d100c63b142a285370182032473380791d560c8410397bf23dd054e02e81531bf504fe09f805d1bf60544762806311a2054e4208153038238ca0a9c0530212005409341518692368432386430a8a14dc0648eab04c2053e1158e7f06c60d9405a413f80ba37ec0298875107223240318ec50a7e3b4c0e08e330212590a08bc6450c86156c2b88ec708a610b2060c46b010e59144db826f005607cc04b87052b25019612882551d2a021c76d40638c8a190420884130d46112c2478ecb0c6658a202ec06300ba3aac0b58da104a60192031d51502d60d246d086470c86018c439822b00cb39fc1b2811680c7017418d8eab0692014c453405d9b42018a029cda100a639340ac816102be054c6fd8ecf1d56386402e806386b60d84060405d80a639340a98e1902b237ec08681611d9e019432286430c822a7ca56855b0a8e3b1caf48ec480a7019403186450c82014c0e08e1902a205546fd8eab029e21c446881c880a704fc02e80650c8a38cc0298eab02c6056c0aa8ecf1bf6386454f8ed7038a156c2b88ddb1d8e134c0bd40539c66055c6fd815d1d9e014c0e74057838a376a029c1511c32042409f805d00ae014c03186470c8a190418d81c51d86376c0478801100a20b4437956d2b1e081c1628e7f28d2399a0abc13f00ca36843228643039a23540ab8e19153e54542ad8787065a10b405e8ec682af015c029806500c6191c322864102ae042c76781cf0372219c43887ff11a2023c0468ddb1b7256f4247840f0375073e09f95e71db657ac138895a839b019403186450c8221a446481b92a2a38640e4c15708223b3c0ddc5471d8906e63238641037104fe03186470c8619041a4813f1d9e05740ab81631bf63864755835d1cfe08ac43a88692a2a06e618d83390379053e32386412f5225040e4413f837238640aa8eab02a237ec1a4814f1b4204fc73f835f022d04fe0aa8eab00ae014c031814f0c8e19143218641045621d443b887b10d220bc42581bb1bb603c40e18ed71c66042c400813f011202342b18db91d8e576c4c1829704da0c6473341bb90d2055475581511bf6018c32386410376023c0458e331b725ea48f281c9863606f61038e6683770174ac78ec283730d2402e80630c8e190c0e081c51c663b0c6ed808f037239fc11588332b1d06e60a78da106ba0d94755815b022e37ea0c3c5c1030d06d62ca812e80934c4c0f58048830700fc0c141af876206bc23b870d007e0f2c1eb83d503124c640d98a0708ee1c3437587f10f7a2bc45898b7304fa1904b6685a683672c9c577818f16e21ef413e83030a3e089c44d82e9256e0db20d7cb47035e187c01f8b48835f1fc45a54187830e2daa0d5c1b72c19069e3188020833f200caa74141a342050204dcbe101361ff45ef409b8c06067c00d809a833f067c5f181a717ca1e840d584dd17bd06ae3fe8be0834f1fc45f0419f8fee2f820cec7fd16f1066e30184c70bda06f20cccb39007e2cea0cbc15324f204f20c6c16b013d0126024818c824b0124092412f809204ba0c9c0490ca100860248020805b0124016401d8092007209ac04913f50466024974a8167012405940c780922072058c04910c9027e02488f4812f0124af6408780921ac203bc0490a1101c6024899680df0124272406d80922652035c0492375013e0248966809b0124293404b810e0126058879f00e20124027807709da064c0258a73002a067c978809f07b2288c4f38a39139a0bac1dc83a6809701b40c98097016201b402685f10232012a026c0b10f3e01c40368077032601ac026806f002a067c97884ff07b20bf44f4819b139e0bac87540b180da064c0d7819d007901c60c9806d00e2025e0d7803c809701dc0278049009613fc0cc813480e31ff43fd8ad480db065c04b806d1a56199a036c097032601b4035801500de01c4a47889d078e4844b808666812f064c00a83d5262e523c036819300d600540378071270e227203bc06d00d601bc03881ab016201dc28d80972e76523c0d3889c80ef02c40d581b300ee18b406341b3816218cc06340b18356064c00a80b128d6025a0d5c1ab035f07acb4d41ab80d601c428d92e50ccd069e0c9804f00920054b1b933080ef01dc31c419f809a) (q (ReplayFast.packedGroup 6 0xec755800500362a7c6fd802d00ba3b3c0c6895f049a09ac7198e672afa4fb4064405d802e00ec002801b153e37ec01681d50c5201740c385850c7101762c28eab095a008441f828b1db5006e00b803b1d5611a40278ecf0c52006a027c10102d606340368a99049a09ac76d8e7f0152399a01dc2710075006e00b846900a2156c00d805708be013c76d405780a6162a027c3731bf6013c00b8da10c8e19042288ec700ae4fbc733405787fe138433095930946044200dc585002e11a4028804f0ab6014c48288fd120221bc48c88d310be030476d801b00c2079200dcdfb009e075400b86450c86006c216805f01c63b1c0648db907fe293473340518ab604040298165023201b40258a991d563b6c126826b1cfe399c0548ecf0f66117c05080c0809f005c0808469005a37ec0b2811900da3aac2a38edb1d9e03042a6963c805b06a40ca81ad1b7238ccb198ed2802f3b2c0278e4d01d6015c767845b0c4e005c2ad805324f5006e7678e4d00a6162c480885f1159005e0278e4d1d96015c767862701d6001402986470c8a2a7c6fd8031005a376c0208017020a04547198195011e017200bc02d1bb601040028a9f1bf600c40278e4d1d96015c767862708b603ac00b8eab00a6014442f81dd002a20ec00d405180a63684b1f88191db609641298e6701a639fa016c005153e37ec0278e4d1d96015c767862708b603ac00b8eab1d8601940a6808300a23b1c09283ff264a028c01680d5114501960188005004e045450e8e331cfe06540228253128901763ff885b03b9015e0278e4d002e3aac765800500a6191c322816b08d6015c76d8273161a01ac6ed80f9008236e4017808b00ba257c0a68a9f020a37ec0d1819e80bb19142ad85711dae3b1c548945b2ba5015e0b580eb000a014c323864504c2117402b8e6704d6012c4dc80f91bb636e4020802f288e022c02e87ff020a053202bc261000a00cc02e895f153e38cc6fd80c927da173a027c0171d560014321864100ae3b3c2358087009e019476d828d04d639fc73380a9153e07146fd8ec31bb60c841669408815300cc3218641022e01740ec88da80af03f40b380171d563b2c029845b01522a640258e7f049a09cc13580451db6399c0608033127e01a407080568153191423684611db63b1c060893711a6594c76b401782d2005c0588edb0e6a3b2a028cecf1d96189c07581c71dae38cc2ae819513c5005e765805301b203f407980f91c9a376c6dc808b01763b3c22d8017015237ec0d48050817702ec05fc5471bf502ee0458053035215fc76b40a980ce03e46dc80f31bb6022c07e8e4d01b23b2c31380171bf6048476b40178c4e00146d086450c862a7c2ad80070f0e0cb405e8ec7085a516cac64007802a278a002c053000e3b3c0028e7f015205a476180171d8a02ec6fd80bf049a09541288edb1d2a01ac03680fd01e603e47658e4d1bb636e431381a9059a0a3a05fc0bb1bf600c400b8ec50152001473f8045000e3b3c1a480530c8e190c115887b017e09b40668e9500763b2c22d881701d6038402b8e4c807711a4080803a819b02a405f826d0692191c32180051cfe08ac439885b017637ec01880171d8a01140038ecf00a659647658469133200ec72680fb1f9a36e205fc3490c8e190c0028e7f045621d443480171d8a02a40b480071d9e19047338319052e02fc22d845f1d963b6c03682751d2a047414d8db8817f0d243238643000a39fc1158641015202ec43e893f10f637ec01880171d8a05a402280071d9e014c40b80d901623b6c3d686a48177005c76280a906c20d6c6d080be802f02a47618169000a39fc0038ecf0692191c32286430c82115c00b825504a23b6c74a8411119e231c43d88d3045a0b346ed8b0d08ce02ea054c0051cfe001c76783490c8e190c7558253045621d446480a900263b12054c3491d56001473f82530c8e190c1158875000e3b3c43e893f01823b6c0548dfb10d203249ff8e668193191c3208321040d02a60038ecf1d560d243238643000a39fc129822b10fa24fc0608edb1b4204340b280171d8a04cc23680a9030a09bc3309508802f0d243238643000a39fc11588751192001c76780138c8a190435d4005800e3b3c6d086450c8619041ae836306ca3aac00280bf1d8a115c20888cf118e246446980c11db6005c32f80b50a46004a00bc35d000a059408680a9026500161ae8eab06ca0d8c0038ecf069237ec9c78017115224e40028ec501823b6cbc083791ccd030632186410f66098422f86a4800b001c1ae836306ca4e3c00b88d51bf63aac7678da10c8a190c320840908ae104446788d110de21040028e67068e2ab43c190b90027004c05dcec7085a157476b40179bf63aac7678da10c8a190441c88691192001473383470f0602d400b86bb1d89005e2928eab1d9e107c29d86611da652ec76d87b3002d01e6322864108210196132804e80bb15c4763804700a6045c22995f6801f03ac0748ecb1d2a099404f400780ba37ec1a48da10c8e190c0328e4d000e151429f853701923b4c755938f035a02ec49583211cce003c11581511cfe5e0476d400f835a21cc42d81491dad001e762800f1d8a001c03c80651c9a01746fd8eab017603043aa875b0f06150476981ad06d20d241a38abb1ccd03067628007017601741a48da10c8e) (ReplayFast.packedGroup 6 0x6c6dc8093004e550c01080eb1d95009e049858513e250bc026949b2b35008604985851c9a014caa180211d96189c013401b800a3934464885d00a6006c76980050b0a00840298e4d01c6232447f885d0c52009e2c581dd0ab600f200dc0e30c3a06c40ee40179086000c70c852d1dad0016467887b00220012009c8d1119e000c70c804300a6190c32084651306093403480e101da376c74a8b0d153201c41358edb1cfe3aac0ec8e668023000c70c864308ae115422c844d1d9e3b2c76d8ec702ea03fc0a381351a0239fc755824f1ccd00164688841000638640028dfb2c1a05cc2574005918e210c01a80031c32010c02986470c8a05b40028105021e1ffc719808f1bb603c409c81371dae3b0c2b1834d06a2157c7638eab1cfe3b3c1338982800b00d40b688cf10de04cc0028ecf0a863b4c0098e33002e36e4463927d11a2000c70c804300a6070c76b8ddb1d86036c756801100d20b2c765824d013e3a5200bc31b0c8e190407b96112e660a5c1048e670422083c4c180b280270c6c4638843119e21bc0018e190086014c32386450c82042c3ff808f011a376c6dc9531052e082409b8ec31cce0d3419c8eaa800b000c70c8005000f157c76b4005919223fc029858b0c1e3b5a001c0531b42191c3228641000a000c76280071dae004c6fd810d153e156c00b8ec7295a15dc2ba8ecf08ae104446788c910de23fc2c5860d1d96118ca4c89990636044c12681bc802f00140098dfb153e156c0018ec50c86190409688d511921602009c007038238cc0018ec5006a191c3228109038a376c020808f0ffe231c00980631d9d001e76b80070c2e3932003c005004e38cc00d8dfb153e001c2ad80171d8d006e0138e33038e376c0018ec500363b3c22b8e4d00a601e4464885d11fe16dc2c5802d0ab6049400f402780063b1400d8ecf08ae39340138dfb00f2508ca1d402780063b1400d8ecf08ae001432286430c822a7c2ad80072bd23b1a003c005153e393400380e901d63a54765846300a1001e0028a9f0aea15dc2ad80031d8a006c76784571c9a014c6d086470c82001c18d8787022602f4733832d1d56096443181e2803705ac002801b147638cc7268a9f1bf606540a68105004e00a40018ec5006a014c01c8ec708821194263814b1bb657e406780d51d96012c22a80eb049a4a2402288551cfd00e6029864102fd006e72680031d8a191432186410ab615c476b8ec7089a02b446a88c5119220bc48b840f091e005c719801b1bb63b0c01c87dd0c0100e676384c70996154c765401b81ba0a4a00bc0031d8a113432180ad118a393402981c7294e376a001c0171d2a006c76580ed00a600e400181c1038e39346ed8ec31dae42b416587af2c91000e76b8e3300363b2c01c8ecf08b6005c74a800500a63684306803b1d8e11841ff8047038a3b0c6ed82cb099e5924062882f091e240409d87830e72162c76d855b088a19ec001404780763b1c00d8ecb00723b3c3068017000a393409283ff08c23b2c22d8e9501da014c76180c703c6217c480858b0ab64c94b9580a3114500ee00d8ecb00723b3c306845b00a61914b29855d296500e601c8e33007602fa01cc01b1d96005c74a80050c8a04544af81c71dae52b4761855b1bb63b1c16595d328b600e201dc109007639340ca80171d2a006c76580ed1dae1854ab7403b80363b2c00b8e95000a191c3228643038207147198ec31dae376c31582cb0082023c7639649295a20b4082810d100200c46fd401b802e3a54002846900363b3c01d8e4d133207041268e33038a3b0c6ed82cb01be023c061882f118a21ac43b80651cfe099c13182691d56399c76d80c9022e2a7c6fd403b8076185c76b403b80363b3c05f803b1d8e005c74a80e900363b3c016805303ba217441c885b11a605ac00286450c8655bca1d81051c6605340e3855b1dae376c26984308077005c74a80e900363b3c0b58469000a52b42b8853f020a04342d08ed31bf6180cab8401b88d2017400d8031005e37ec6dc816501f6012a00dc03b1db6117c00b8e9504be017400d8e4d01d211a402980471d8e0ffc76b8611009e156c0a1804b01f603d46dc8ddb0246240c02b404f800a014c54f95f91bf6376c0168041251100ee00d8e4d002e3a540028da10076013c73f806b1d8e0204023825d04ae3aac733816903e220a41e680d1020502066d08643006200cc0df80811bf6399c33e802b030a5912023c04701d2001402986450c8622bc403886111a610b42ad8a9f1bf6020e0168a46810300cc0178e67149a36e2035c3ff09c21974035404f84a2013a01dc0171d2a006c72680e9000a014c6d0806708a23b1c1ff84e10cba3b5c308806b1cfe00ec032406bab4619fc0fb92d1016d0196323864300c9017600b8e950036393403e8081049a017476d8147009e39fa032c229058e3b0a02ec24d01d2014c3238641009e39fc13382631d56399c060893911ae21a442f820702e6076a027c0e900a6191c3218ed71d8618441638229007721e40f1401b88d2266407f81c11c6609340b380171d2a191c32181c51d86376c06f82cb2ada20bc43b88d7045239fc13388491d56030476d40178c8e190c00b8469020200ec755801b1c9a059c4cc806d1532093476d8e7f009e3b3c060893710e608ac1a58ec2809f013cad7401b802e)))) (q (q (ReplayFast.packedGroup 6 0x386402986470c86190407f816d2f52012c18d8ed7049a18140098e67040e219c4388873120e162c22f8edb026a2124755824f1cfd004e1268021000e000c70c804300a609bc136826b1db63aac74a80e50419003e01080070006386402186470c8a042c0468801108a01d2005c0051d8a152c7698021000e000423480031c32010c32386450c8212c435a8e330216002c726816d13d601bcadd93bd1cce093404482972d95002e30e818100c2032a004c4512966002a003c001000a3b140018e19006200cc017805900b601546fd8e671b7227ac72685471d9e152c769861d000e072a000c00f1bf600040048ed28003000476780050a7e3b12004c0031c32041c0048e4d1d9603ac3109570801f00047678005037500260028ec500023b3c2358ecb0006386402180530c8e19140ba80091c66042c0078db9005e02343ff88370032376c078804b00264fcc6fd40198006386408580188027191432380031c320024719810b001e36e40178043011a200443a8ecb01ce001476280011d9e11ac029807d049a2054009845d1db5003e0008ecf000a3b1405f80051d8a0004767853f1da611ac04b80f7000638640048e3302163b2c02180530c8e191401881a1024e067c4208089122a003c2ad8ed70c0e158c2e98ec7091e04ec05c84bd0425003e0018e19034228aa004c0011d9e0014762846b000638642a38dfb001e36e404b96110012156c23e80151455003e0008ecf000a3b1429f8ed3000638642a38dfb020e3b2c02981450386376a004c0011d9e001476285471bf600c42358ecb000638640218053012e070cb9984a9049a376c07080091d8e113cafb801a80134c948c4871f09e1000676580051d8a003c6fd854b00123934765800f1bf605b422d80031c32014c7698619004e00040858e332f520c6c01480070b1500a622d80051d8a000c70c804300a623f447f890311a649cc0058ec708c200a40378a4b1b72036407e80f1092a22bc74a8ddb05de242a014c90510de241c0018e190086014c3238641049a01a410380ed1cce09ac74a40279d963b4c30c845b0006386494b80218006001c70c401981c2001476280031c32010c02986470c8a20040088845098e133409c8ec70ab64c92007c00f1dad004632386451859003e0018e19020e116c2af860d252d00260048eca8017191432185610859002631380eb08b6000c70c80531dae157c93d40058c8a190400280090d763b3a004c0050c8a1904208800b1d9611bc0078e4d02ea03fc025824d001237ec22c844d00223b6c7638875026a34044348eab0192399a007c00b1d96000c70c80091bf6041c00286450c82003c301862d1da655c40308410801f00246fd800b1d9600b423780031c32003c75581771459003e0048dfb00163b2c016800500063864322864108221604a698a2b08b23b1c1a4834f0ab63b6c9028e7e8017001432286410d45002600286450c8200242f98eda801300143228641082211cc0b886470c82019c0308455089a3b2c763806d1d2a0024726801101fe21d40258d0110d2399c103820506360a5c14d80ef1b71002623980091bb6278407a8eab002621cc1bf8ed6801305c40368e9508e6000c70c800900ee26c4755800b1cfd0026323864301f636e40048e7f0592046c114400981f636e404580031c32014c33f8009098e4a7c9a48ed724fa0dfc75540098cfe592c57c802b0ab6568c1438349058a19ac09e4005919e231c464887b24fa21740028e4d0012112c033806108ae115422c844d1d9e3b2c76d8ec7001e3a540418dfb002603d407d8ddb1b723ab4ae682c50592131c73f964b00560a1a009c0031c32191c321817100ee26c47558af51cfd003e00484591db6115476584571d9e001472688d11082000c70c805300da05c40138dfa8013001472688c71086233c43780031c32002476780191bf605c400980d901d203ac00780211d2a3b2c73f8e33003a05e47554013803237ec01a88d100123b3c0018e190086014c6d0806900263a5412e825104be095c7558e7f1db6399c492865f06720ac41af80d68027000c70c804300a6234401a8069049a002476780191bf605c446388d3013e3b2c0098ddb01e6260c76395b51dad004e0048ecf003237ec0b880051c9a232c41288c711a600d400d8ec7002603e46dc808b2bae150c0d88ed2803719143218038803300d446880091d9e231c42188d30006386402180530c8e191432181070ffe0224aad8349005201a400d80171bb63a540458db901f20064755801d00e23b2c2328ec70073133421540198006386400c8ec28053001472688d11082000c70c805301d63b2c013c02d2809006e0018e192ab60d24021805300d2005c74a8ec301e6000c70c955b0692041c3f383511d5639fc16c892528d23b6c12d8e66802f368412e825104be095c7558e7f1db6399caf381f10cbe0f34195804d016900260028e4d11a221040018e1900a600246fd8107025205cc1d040098c86000c70c88c711a6009c763803511a2001472680171c66210c93e88cf123221bc0218053003601ec0b78eab01823b6c010806904b2094c12e8e671cfe3a540f88287058a0b647618ddb0fce002406140278ac204b2010c6470c82017c07480e31d2a36e4b0782af052e0814733401b918e001472680171c66232447f885d0812) (q (ReplayFast.packedGroup 5 0x5f40488b910fc22eb44a6891324c2251c9788b848013140c5cc8cc1014e5e7c46f85290fea253466e87e1197100061ea800500220e3c3bf939f0002021404880131732330497880090135004e1c7808500264b945da838f0a06066c5d24013871e140c05381a519020c8c5fe92e500e61c42002c011071e1dfc9cf8cf7194e2e7c0be85c3077209f4002809118de24f445d880f29e252fc04c92dd19c900463a580152b0e0ec497385e30e9646843bf939f007e2cdc0d78b79233a1c2c5af8479036500362f1800c801f003c58987f1031d003e01f8b110fee063a006c7810029002e2f6818a80131eec0524007af122de2002c085071d000e0c3811f03390006006800b1d9e00840018e19001237ec08380070002001476280430c8e191403a88451002003c04495bb1b71003e00580031c3200246fd8001107206ac0d38ed2801b000c70c80091bf6041c0058ecf004201d442280051d8a00042348643001e131c0068ec70022537c6dc400f8c8a191c0018e19001237ec08380070086200441c80051d8a000423489e51b7206ac0458ed31bb612b4b10400b801e00246fd800100323934016800b1b72038c0098ec700063864029860303ba3b5c42d8563015d003e0008017001e271c6ed4019802e003c6ed80051d8a0004234863305e1005e0098ec7000638640048dfb0c8a190c2638ed70ac610c446e884d12b1003e3228647000638640048dfb020e001c021800b1b72022c4008845105a1ffc0098ec70002014c00789592ab63ab42128349058a137c12682231cfe090ca3480231cce005c12c8e95003a3aaa007c0031c3200246fd8107000e010c005800f1b71004e0058db9000638640048dfb020e001c0028ec50086191c32283ff002257142ad80131bb6022c93540138032001476283ff001636e40008ed7002257142ad853f1da603d4a03848f002500660058db90002004407183911c99004e0048dfb036e000c70c805312b21abc42288f124e63934af281c31c6500460018e19001237ec08380070002010c26384e31bb6003e06d808b0021002e0028ec5000211a42588a3500160014762853f1da6000407d84b1001237ec0018e190c66393476b85632be63b1c06e940709c6376a005c0091bf600040018e19001618cc726802d1455002e000800529c23b12004c0051d8a151c76780210002001476280031c32014c6d086470c8619042a58ed3001636e40078e4d0c3a038c0d8800913c6065c0ee8ec700ce117c1a4885b10ba1abc1ff8edb00d621cc434848f2b2639fc733824f040e3aac18d823e801f0014762854b1da6002c6dc800f1c66008400084690006) (ReplayFast.packedGroup 3 0x1fc400187fd006e2dea003c049000b1ff43f88003013a3dfa001c0090022001437d8733000500163bf8095001200445958001001a003c002939f15e100165b9800706060ecc50980050936214c3c2810906ee0dd40938837117e0f9a006c74b03120026006801300224cbc6b3877f012a3334004939f004a2f02009c7fd000100260048011800204c49c086c90e961f843fe801e80131f1c9518199002a1d2c95183410001001618185a704fa0eccb944001a54600040088183071d00069978141002a00441c780050efe4e7c9c086c90dca000400483b914a600143bf939f000200441c793810d921b9400483b9176a))) (q (ReplayFast.packedGroup 2 0xc000800d1b321ef4005800504fe003c6ac804925ca0e3c69b85f109fe196c0558d0f0bb600246b9400fa6260012006c7e30009002e002800300021c243878d992f2e3052004c7990016186c4754007802a2dda002c00300023dfc0f58003000201fc50f8f7f006e1a3c0974003800a07ac0da87f7000e) (q (ReplayFast.packedGroup 1 0x260018001001234dc97280048013000c0028001001a336c3f1855b015636640058049177a0e3c6b984ff001100360018001000a00349788c14801b) (ReplayFast.packedGroup 0 0x2800100921702000c005000600040068cdb001235643d08193000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36193 : (runProg 6 (evenMask 217) (s36193,get4 s36193 0) p36193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h56 h64 h78 h79 h95 h96 h106 h111 h120 h124
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36193 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R Z7065 u111 111),(R u1 Z5 1)⟩,⟨Z882,Z4266,Z882,Z882⟩,⟨(R u65 Z1692 65),Z5291,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2426 u15 15),Z6142,(R Z2426 u15 15),(R Z2426 u15 15)⟩⟩,⟨⟨(R u68 Z171 68),Z3528,Z7341,(R u68 Z171 68)⟩,⟨(R u53 Z1043 53),Z4600,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1905 117),(R Z5485 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2657,Z6410,Z2657,Z2657⟩⟩,⟨⟨(R u68 Z379 68),Z3727,(R (R Z7602 u95 95) u111 111),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),(R Z4778 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2040 56),(R Z5690 u124 124),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u117 Z2787 117),Z6654,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z620 u15 15),Z3885,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1421 96),Z5066,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2240 u111 111),(R Z5844 u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2979 121),Z6842,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,Z7112,(R u65 Z28 65)⟩,⟨Z917,Z4314,Z917,Z917⟩,⟨Z1761,Z5326,Z1761,Z1761⟩,⟨Z2469,Z6214,Z2469,Z2469⟩⟩,⟨⟨Z225,Z3577,Z7428,Z225⟩,⟨Z1097,(R Z4664 u124 124),Z1097,Z1097⟩,⟨Z1950,Z5508,Z1950,Z1950⟩,⟨(R u56 Z2683 56),Z6478,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z440,Z3776,Z7671,Z440⟩,⟨Z1302,(R Z4812 u78 78),Z1302,Z1302⟩,⟨(R u57 Z2095 57),Z5724,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),Z6735,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z659,(R Z4018 u78 78),Z659,Z659⟩,⟨Z1478,Z5136,Z1478,Z1478⟩,⟨(R Z2293 u124 124),Z5914,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3037 121),Z6872,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3420,(R Z7155 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z961,Z4390,Z961,Z961⟩,⟨Z1813,Z5388,Z1813,Z1813⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6282 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z291,Z3611,(R Z7471 u111 111),Z291⟩,⟨Z1127,(R Z4698 u124 124),Z1127,Z1127⟩,⟨Z1974,(R Z5563 u124 124),Z1974,Z1974⟩,⟨(R u53 Z2731 53),Z6526,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3800,Z7748,(R u79 Z525 79)⟩,⟨Z1337,(R Z4852 u78 78),Z1337,Z1337⟩,⟨(R u106 Z2174 106),(R Z5793 u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2916 57),(R Z6770 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4046 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1518,Z5177,Z1518,Z1518⟩,⟨Z2351,Z6006,Z2351,Z2351⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6940,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3472,(R Z7280 u111 111),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),Z4506,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),Z5417,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2602,Z6350,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z341 4),Z3674,(R Z7554 u111 111),(R u4 Z341 4)⟩,⟨Z1178,Z4730,Z1178,Z1178⟩,⟨Z2009,Z5655,Z2009,Z2009⟩,⟨(R u117 Z2751 117),(R Z6574 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3854,Z7801,(R u4 Z564 4)⟩,⟨Z1377,(R Z4881 u78 78),Z1377,Z1377⟩,⟨Z2198,Z5818,Z2198,Z2198⟩,⟨(R u121 Z2937 121),Z6794,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4190,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1568,(R Z5232 u124 124),Z1568,Z1568⟩,⟨(R u106 Z2385 106),Z6074,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7004 u95 95),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3331,Z7071,(R u1 Z12 1)⟩,⟨Z889,Z4286,Z889,Z889⟩,⟨Z1712,Z5297,Z1712,Z1712⟩,⟨(R u64 Z2457 64),(R Z6158 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z175,Z3534,(R Z7368 u95 95),Z175⟩,⟨(R u117 Z1059 117),(R Z4612 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),Z5489,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2662,Z6426,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z392 1),Z3733,Z7621,(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z4785 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2060,(R Z5695 u124 124),Z2060,Z2060⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6674,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u79 Z637 79),(R Z3982 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1432 96),(R Z5085 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2263 u42 42),(R Z5851 u124 124),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2999,(R Z6850 u95 95),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,Z7126,(R u65 Z32 65)⟩,⟨Z940,(R Z4357 u124 124),Z940,Z940⟩,⟨Z1787,Z5352,Z1787,Z1787⟩,⟨(R u64 Z2473 64),Z6234,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z249,Z3582,Z7442,Z249⟩,⟨Z1102,Z4672,Z1102,Z1102⟩,⟨Z1957,Z5531,Z1957,Z1957⟩,⟨Z2696,Z6487,Z2696,Z2696⟩⟩,⟨⟨(R Z464 u42 42),Z3783,Z7683,(R Z464 u42 42)⟩,⟨Z1313,(R Z4824 u78 78),Z1313,Z1313⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5731,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2857 u120 120),(R Z6739 u95 95),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z663,(R Z4026 u78 78),Z663,Z663⟩,⟨(R Z1496 u95 95),Z5157,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2318,Z5965,Z2318,Z2318⟩,⟨(R u121 Z3041 121),Z6888,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3427,Z7168,(R u68 (R u65 Z115 65) 68)⟩,⟨Z968,(R Z4409 u124 124),Z968,Z968⟩,⟨Z1817,Z5395,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6302,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z306 u15 15),Z3633,Z7477,(R Z306 u15 15)⟩,⟨Z1135,Z4705,Z1135,Z1135⟩,⟨Z1981,(R Z5569 u124 124),Z1981,Z1981⟩,⟨(R u117 Z2737 117),Z6542,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z535,Z3806,(R Z7756 u111 111),Z535⟩,⟨Z1341,(R Z4857 u78 78),Z1341,Z1341⟩,⟨(R u106 Z2178 106),Z5797,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2921 57),(R Z6776 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4134,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u96 Z1528 96),Z5182,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2358,Z6022,Z2358,Z2358⟩,⟨(R u64 Z3174 64),Z6967,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3489,Z7295,(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),Z4528,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),Z5429,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2610,Z6362,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z351 4),Z3682,Z7571,(R u4 Z351 4)⟩,⟨Z1182,(R Z4754 u78 78),Z1182,Z1182⟩,⟨Z2022,Z5662,Z2022,Z2022⟩,⟨(R u56 (R u53 Z2755 53) 56),(R (R Z6589 u95 95) u111 111),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u68 Z580 68),Z3868,Z7821,(R u68 Z580 68)⟩,⟨(R Z1389 u95 95),(R (R Z4886 u78 78) u124 124),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2214,Z5823,Z2214,Z2214⟩,⟨(R u121 Z2943 121),Z6816,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4220,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1643 96),Z5251,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2398 u78 78),(R Z6090 u111 111),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R (R Z3263 u95 95) u111 111),Z7020,(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,Z7077,(R u1 Z18 1)⟩,⟨Z901,Z4296,Z901,Z901⟩,⟨(R Z1736 u42 42),Z5305,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2461,Z6178,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z202 65),Z3542,Z7386,(R u65 Z202 65)⟩,⟨(R u117 Z1067 117),Z4626,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,Z5494,Z1935,Z1935⟩,⟨Z2668,Z6442,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z421 65),Z3739,(R Z7653 u95 95),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z4797 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,(R Z5706 u124 124),Z2071,Z2071⟩,⟨(R u53 Z2817 53),Z6694,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z641 79),(R Z3988 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1450,(R Z5099 u124 124),Z1450,Z1450⟩,⟨Z2267,Z5856,Z2267,Z2267⟩,⟨(R u57 Z3003 57),(R Z6854 u95 95),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3386,(R Z7134 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z945,Z4368,Z945,Z945⟩,⟨Z1791,Z5366,Z1791,Z1791⟩,⟨Z2495,Z6250,Z2495,Z2495⟩⟩,⟨⟨Z254,Z3587,Z7449,Z254⟩,⟨Z1115,(R Z4681 u124 124),Z1115,Z1115⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R Z2716 u124 124),Z6502,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u106 Z482 106),Z3789,(R Z7700 u95 95),(R u106 Z482 106)⟩,⟨Z1320,(R Z4842 u78 78),Z1320,Z1320⟩,⟨(R u121 Z2126 121),(R Z5740 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u56 Z2872 56),(R Z6745 u111 111),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z667,(R Z4031 u78 78),Z667,Z667⟩,⟨Z1500,Z5164,Z1500,Z1500⟩,⟨Z2330,Z5978,Z2330,Z2330⟩,⟨(R u64 Z3071 64),Z6899,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3443,Z7236,(R u4 Z144 4)⟩,⟨(R u4 Z976 4),Z4470,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z5402,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2560,(R Z6314 u95 95),Z2560,Z2560⟩⟩,⟨⟨(R u79 Z321 79),Z3641,Z7484,(R u79 Z321 79)⟩,⟨Z1152,(R Z4722 u124 124),Z1152,Z1152⟩,⟨Z1990,(R Z5574 u124 124),Z1990,Z1990⟩,⟨(R u117 Z2741 117),Z6550,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3826,(R Z7766 u111 111),(R u4 Z548 4)⟩,⟨Z1358,(R Z4870 u78 78),Z1358,Z1358⟩,⟨(R u106 Z2184 106),(R Z5804 u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2928 57),Z6782,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4158,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨Z1535,(R Z5191 u124 124),Z1535,Z1535⟩,⟨Z2368,Z6042,Z2368,Z2368⟩,⟨(R Z3206 u128 128),Z6976,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3496,Z7301,(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),Z4534,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),Z5453,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2634,Z6378,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z365 68),Z3689,Z7576,(R u68 Z365 68)⟩,⟨(R Z1203 u32 32),(R Z4767 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2027 u111 111),Z5679,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2759 53),Z6614,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3877,(R Z7834 u111 111),(R u68 Z587 68)⟩,⟨(R Z1393 u95 95),(R (R Z4891 u78 78) u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2224,Z5830,Z2224,Z2224⟩,⟨(R u57 Z2947 57),Z6823,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4241 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5263,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2406,Z6110,Z2406,Z2406⟩,⟨(R u64 (R u56 Z3269 56) 64),Z7055,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R Z7098 u95 95),(R u65 Z23 65)⟩,⟨Z913,(R Z4304 u124 124),Z913,Z913⟩,⟨(R u106 Z1746 106),Z5312,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2465,Z6193,Z2465,Z2465⟩⟩,⟨⟨(R u65 Z212 65),Z3566,Z7409,(R u65 Z212 65)⟩,⟨Z1087,Z4642,Z1087,Z1087⟩,⟨Z1946,Z5501,Z1946,Z1946⟩,⟨(R u56 Z2673 56),Z6466,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u65 Z428 65),Z3756,(R Z7658 u95 95),(R u65 Z428 65)⟩,⟨Z1282,(R Z4802 u78 78),Z1282,Z1282⟩,⟨(R Z2080 u120 120),Z5719,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2821 53),Z6719,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z655,(R Z4005 u78 78),Z655,Z655⟩,⟨Z1470,(R Z5112 u124 124),Z1470,Z1470⟩,⟨(R u106 Z2272 106),(R Z5866 u124 124),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3013 57),Z6863,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3413,(R Z7141 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨Z952,Z4380,Z952,Z952⟩,⟨Z1802,Z5372,Z1802,Z1802⟩,⟨(R (R Z2503 u111 111) u128 128),Z6266,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z277,Z3594,(R Z7457 u95 95),Z277⟩,⟨Z1123,Z4689,Z1123,Z1123⟩,⟨Z1968,(R Z5556 u124 124),Z1968,Z1968⟩,⟨(R u53 Z2724 53),Z6514,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3794,Z7728,(R Z515 u15 15)⟩,⟨Z1328,(R Z4847 u78 78),Z1328,Z1328⟩,⟨(R u106 Z2166 106),(R Z5751 u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u56 Z2878 56),Z6766,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z671,(R (R Z4039 u78 78) u124 124),Z671,Z671⟩,⟨Z1508,Z5172,Z1508,Z1508⟩,⟨Z2346,Z5989,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6932,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3456,(R Z7259 u95 95),(R u4 Z150 4)⟩,⟨(R u4 Z984 4),Z4493,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),Z5410,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2583,Z6330,Z2583,Z2583⟩⟩,⟨⟨Z334,Z3647,Z7510,Z334⟩,⟨Z1161,(R Z4726 u124 124),Z1161,Z1161⟩,⟨Z2001,Z5580,Z2001,Z2001⟩,⟨(R u117 Z2745 117),(R Z6558 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3833,(R Z7782 u95 95),(R u4 Z557 4)⟩,⟨Z1369,(R Z4875 u78 78),Z1369,Z1369⟩,⟨(R u106 Z2188 106),(R Z5814 u124 124),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2933 121),Z6788,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z773,(R Z4178 u124 124),Z773,Z773⟩,⟨Z1544,Z5215,Z1544,Z1544⟩,⟨Z2377,Z6058,Z2377,Z2377⟩,⟨Z3211,Z6986,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3503,Z7305,(R u68 Z167 68)⟩,⟨Z1023,Z4546,Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z5473,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2646,Z6394,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z372 68),Z3721,Z7595,(R u68 Z372 68)⟩,⟨(R u96 Z1219 96),(R Z4773 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2032,Z5685,Z2032,Z2032⟩,⟨(R u53 Z2763 53),Z6634,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z595,Z3881,(R Z7846 u111 111),Z595⟩,⟨(R Z1415 u32 32),(R (R Z4902 u78 78) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2236 u111 111),Z5838,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2953 57),Z6833,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4250,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5283,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2413,Z6126,Z2413,Z2413⟩,⟨(R u64 Z3276 64),(R Z7059 u95 95),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3323,Z7066,(R u1 Z7 1)⟩,⟨Z885,Z4272,Z885,Z885⟩,⟨(R u65 Z1698 65),Z5293,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6146,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z172 68),Z3530,Z7351,(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),Z4601,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),Z5486,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2658,(R Z6414 u95 95),Z2658,Z2658⟩⟩,⟨⟨Z384,Z3729,Z7612,Z384⟩,⟨(R u57 Z1242 57),(R Z4779 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2044 56),Z5691,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u117 Z2788 117),Z6658,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z621 u15 15),Z3886,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1425 96),Z5067,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2241 u111 111),Z5845,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6844,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z7113,(R u65 Z29 65)⟩,⟨Z922,Z4328,Z922,Z922⟩,⟨Z1765,Z5333,Z1765,Z1765⟩,⟨(R u64 Z2470 64),Z6218,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z228,Z3578,Z7429,Z228⟩,⟨Z1098,Z4666,Z1098,Z1098⟩,⟨Z1951,Z5521,Z1951,Z1951⟩,⟨(R u56 Z2684 56),(R Z6482 u111 111),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z452,Z3778,Z7674,Z452⟩,⟨Z1305,(R Z4819 u78 78),Z1305,Z1305⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5725,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2846 117),Z6736,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z660,(R Z4022 u78 78),Z660,Z660⟩,⟨Z1479,Z5137,Z1479,Z1479⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨(R u121 Z3038 121),(R Z6878 u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3422,(R Z7160 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z964,Z4397,Z964,Z964⟩,⟨Z1814,Z5389,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6286,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z302 u15 15),Z3613,Z7474,(R Z302 u15 15)⟩,⟨Z1128,(R Z4699 u124 124),Z1128,Z1128⟩,⟨Z1975,Z5564,Z1975,Z1975⟩,⟨(R u53 Z2732 53),(R Z6533 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3801,Z7752,(R u79 Z526 79)⟩,⟨Z1338,(R Z4853 u78 78),Z1338,Z1338⟩,⟨(R u106 Z2175 106),Z5794,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2917 57),Z6773,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4048 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1519,Z5178,Z1519,Z1519⟩,⟨Z2352,Z6010,Z2352,Z2352⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6944,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3473,Z7281,(R u4 Z155 4)⟩,⟨(R u68 Z999 68),Z4510,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z5422,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2607,Z6354,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z345 4),Z3675,Z7555,(R u4 Z345 4)⟩,⟨(R Z1179 u95 95),Z4732,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2010,Z5656,Z2010,Z2010⟩,⟨(R u117 Z2752 117),(R Z6578 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3861,(R Z7805 u111 111),(R u4 Z566 4)⟩,⟨Z1381,(R Z4882 u78 78),Z1381,Z1381⟩,⟨Z2207,(R Z5820 u124 124),Z2207,Z2207⟩,⟨(R u121 Z2938 121),Z6796,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4198,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1571,Z5233,Z1571,Z1571⟩,⟨(R u106 Z2386 106),Z6078,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7005 u95 95),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3333,Z7072,(R u1 Z13 1)⟩,⟨Z890,Z4289,Z890,Z890⟩,⟨Z1724,Z5298,Z1724,Z1724⟩,⟨Z2458,Z6162,Z2458,Z2458⟩⟩,⟨⟨(R u1 Z176 1),Z3538,Z7373,(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),Z4614,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),(R Z5491 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,Z6430,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),Z3735,Z7637,(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z4788 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2061,Z5697,Z2061,Z2061⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z6678 u111 111),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u79 Z638 79),(R Z3984 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1444 u124 124),Z5087,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2264 u42 42),Z5852,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3000 57),(R Z6851 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,(R Z7128 u95 95),(R u65 Z33 65)⟩,⟨Z941,(R Z4358 u124 124),Z941,Z941⟩,⟨Z1788,Z5356,Z1788,Z1788⟩,⟨(R u64 Z2474 64),Z6238,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z250,Z3583,(R Z7444 u95 95),Z250⟩,⟨Z1103,Z4673,Z1103,Z1103⟩,⟨Z1959,Z5533,Z1959,Z1959⟩,⟨(R (R Z2713 u120 120) u124 124),Z6493,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R Z466 u42 42),Z3784,(R Z7685 u111 111),(R Z466 u42 42)⟩,⟨Z1316,(R Z4825 u78 78),Z1316,Z1316⟩,⟨(R u121 Z2121 121),(R Z5735 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u56 Z2867 56) 64),Z6742,(R u64 (R u56 Z2867 56) 64),(R u64 (R u56 Z2867 56) 64)⟩⟩,⟨⟨Z664,(R Z4027 u78 78),Z664,Z664⟩,⟨(R Z1497 u95 95),Z5158,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2319,Z5966,Z2319,Z2319⟩,⟨(R Z3050 u124 124),Z6889,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3428,Z7221,(R u68 (R u65 Z116 65) 68)⟩,⟨Z969,(R Z4410 u124 124),Z969,Z969⟩,⟨Z1818,Z5396,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6306,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z307 u15 15),Z3635,Z7479,(R Z307 u15 15)⟩,⟨Z1137,Z4706,Z1137,Z1137⟩,⟨Z1982,Z5570,Z1982,Z1982⟩,⟨(R u117 Z2738 117),Z6545,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3808,Z7757,(R u79 Z538 79)⟩,⟨Z1346,(R Z4858 u78 78),Z1346,Z1346⟩,⟨(R u106 Z2180 106),(R Z5799 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2922 57),Z6777,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4142,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u96 Z1530 96),(R Z5184 u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2362,Z6030,Z2362,Z2362⟩,⟨Z3183,Z6969,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3491,Z7296,(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),Z4529,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z5430,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2611,(R Z6366 u95 95),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z352 4),Z3683,Z7572,(R u4 Z352 4)⟩,⟨(R u56 Z1186 56),(R Z4757 u78 78),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2024 u111 111),Z5673,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R Z6590 u95 95) u111 111),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u68 Z581 68),Z3873,(R Z7824 u111 111),(R u68 Z581 68)⟩,⟨(R Z1390 u95 95),(R Z4887 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2215,(R Z5825 u124 124),Z2215,Z2215⟩,⟨(R u121 Z2944 121),Z6818,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4222,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 Z1644 96),Z5257,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2402,Z6094,Z2402,Z2402⟩,⟨(R u64 Z3265 64),Z7025,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,Z7078,(R u65 Z20 65)⟩,⟨Z903,(R Z4301 u124 124),Z903,Z903⟩,⟨(R Z1737 u42 42),Z5306,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u64 Z2462 64),Z6182,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3543,(R Z7392 u111 111),(R u65 Z206 65)⟩,⟨(R u117 Z1069 117),Z4629,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,(R Z5496 u124 124),Z1937,Z1937⟩,⟨Z2670,Z6450,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z422 65),Z3741,(R Z7655 u95 95),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z4798 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2077 u120 120),Z5707,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u53 Z2818 53),(R Z6702 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z650 u78 78),(R Z3993 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1458,Z5101,Z1458,Z1458⟩,⟨(R Z2268 u42 42),(R Z5860 u124 124),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3010 57),Z6857,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3388,Z7135,(R u4 (R u1 Z38 1) 4)⟩,⟨Z947,Z4374,Z947,Z947⟩,⟨Z1794,Z5368,Z1794,Z1794⟩,⟨Z2498,Z6253,Z2498,Z2498⟩⟩,⟨⟨Z264,Z3589,(R Z7450 u111 111),Z264⟩,⟨Z1116,(R Z4682 u124 124),Z1116,Z1116⟩,⟨Z1964,Z5541,Z1964,Z1964⟩,⟨(R (R Z2717 u120 120) u124 124),Z6506,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R Z487 u78 78),Z3791,(R (R Z7702 u95 95) u111 111),(R Z487 u78 78)⟩,⟨Z1322,(R Z4843 u78 78),Z1322,Z1322⟩,⟨(R u121 Z2128 121),Z5745,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u56 Z2875 56),Z6746,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z668,(R Z4032 u78 78),Z668,Z668⟩,⟨Z1505,Z5165,Z1505,Z1505⟩,⟨(R Z2342 u111 111),Z5981,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3072,Z6910,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3446,Z7242,(R u4 Z145 4)⟩,⟨(R u4 Z978 4),Z4478,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z5403,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2576,Z6318,Z2576,Z2576⟩⟩,⟨⟨(R u79 Z322 79),Z3642,Z7499,(R u79 Z322 79)⟩,⟨Z1153,(R Z4723 u124 124),Z1153,Z1153⟩,⟨Z1995,Z5576,Z1995,Z1995⟩,⟨(R u117 Z2742 117),Z6553,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3827,(R Z7770 u95 95),(R u4 Z551 4)⟩,⟨Z1363,(R Z4871 u78 78),Z1363,Z1363⟩,⟨(R u106 Z2185 106),Z5806,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2929 57),Z6783,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4166,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u96 Z1537 96),Z5192,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2370 u42 42),Z6046,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3207 u128 128),Z6977,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3498,Z7302,(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),Z4536,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),Z5457,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2635,Z6382,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z366 68),Z3691,Z7582,(R u68 Z366 68)⟩,⟨(R u96 Z1210 96),(R Z4768 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2028 u111 111),Z5680,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2760 53),(R Z6618 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3878,Z7838,(R u68 Z589 68)⟩,⟨Z1394,(R Z4893 u78 78),Z1394,Z1394⟩,⟨Z2225,(R Z5835 u124 124),Z2225,Z2225⟩,⟨(R u57 Z2948 57),Z6824,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4242 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5265 u124 124),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2407,Z6114,Z2407,Z2407⟩,⟨(R u64 Z3270 64),Z7056,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,Z7105,(R u65 Z24 65)⟩,⟨Z914,Z4306,Z914,Z914⟩,⟨(R u106 Z1749 106),Z5313,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u64 Z2466 64),Z6194,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3568,Z7411,(R u65 Z213 65)⟩,⟨Z1088,Z4646,Z1088,Z1088⟩,⟨Z1947,Z5502,Z1947,Z1947⟩,⟨(R u56 Z2677 56),Z6469,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u65 Z430 65),Z3757,Z7661,(R u65 Z430 65)⟩,⟨Z1288,(R Z4804 u78 78),Z1288,Z1288⟩,⟨(R Z2081 u120 120),Z5720,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2822 53),(R Z6722 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z656,(R Z4008 u78 78),Z656,Z656⟩,⟨Z1471,Z5114,Z1471,Z1471⟩,⟨Z2273,(R Z5867 u124 124),Z2273,Z2273⟩,⟨(R u57 Z3014 57),(R Z6866 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3415,(R (R Z7142 u95 95) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z954,Z4385,Z954,Z954⟩,⟨Z1803,Z5382,Z1803,Z1803⟩,⟨(R (R Z2504 u111 111) u128 128),Z6270,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R Z279 u78 78),Z3595,(R (R Z7458 u95 95) u111 111),(R Z279 u78 78)⟩,⟨Z1124,Z4690,Z1124,Z1124⟩,⟨Z1971,Z5557,Z1971,Z1971⟩,⟨(R u53 Z2725 53),Z6518,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z517,Z3795,(R Z7737 u95 95),Z517⟩,⟨Z1331,(R Z4848 u78 78),Z1331,Z1331⟩,⟨(R u106 Z2167 106),Z5752,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u64 (R u56 Z2879 56) 64),Z6767,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨Z672,(R (R Z4040 u78 78) u124 124),Z672,Z672⟩,⟨Z1509,Z5173,Z1509,Z1509⟩,⟨(R Z2347 u111 111),Z5990,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6933,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3469,(R Z7260 u95 95),(R u4 Z151 4)⟩,⟨(R u4 Z986 4),Z4494,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z5411,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2585,Z6334,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z335 4),Z3649,Z7512,(R u4 Z335 4)⟩,⟨Z1162,(R Z4727 u124 124),Z1162,Z1162⟩,⟨Z2003,(R Z5584 u124 124),Z2003,Z2003⟩,⟨(R u117 Z2747 117),Z6561,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3837,(R Z7785 u95 95),(R u4 Z560 4)⟩,⟨Z1370,(R Z4876 u78 78),Z1370,Z1370⟩,⟨Z2189,(R Z5815 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z6789,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4182,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1551 u78 78),Z5217,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u106 Z2379 106),Z6061,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u64 Z3218 64),Z6990,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3505,Z7330,(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),Z4592,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),(R Z5478 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2647,Z6402,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z373 68),Z3722,(R Z7599 u95 95),(R u68 Z373 68)⟩,⟨(R u96 Z1222 96),(R Z4775 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u56 Z2033 56),Z5686,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2784 117),Z6638,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z599,Z3882,Z599,Z599⟩,⟨(R Z1417 u32 32),(R Z4903 u78 78),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2237 u111 111),(R Z5840 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2955 57),(R Z6836 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z859,Z4252,Z859,Z859⟩,⟨(R (R u96 Z1658 96) u128 128),Z5284,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2415,Z6129,Z2415,Z2415⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7062,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,Z7069,(R u1 Z8 1)⟩,⟨Z887,Z4277,Z887,Z887⟩,⟨(R u65 Z1700 65),(R Z5295 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2455,Z6150,Z2455,Z2455⟩⟩,⟨⟨(R u68 Z173 68),Z3531,(R Z7365 u95 95),(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),Z4604,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),Z5487,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2660,Z6418,Z2660,Z2660⟩⟩,⟨⟨Z387,Z3730,Z7616,Z387⟩,⟨(R u57 Z1248 57),(R (R Z4781 u78 78) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z5692,Z2052,Z2052⟩,⟨(R u117 Z2789 117),(R Z6662 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z622 u15 15),Z3930,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u96 Z1426 96),(R Z5070 u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2242,Z5846,Z2242,Z2242⟩,⟨(R u121 Z2981 121),(R Z6845 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z7114,(R u65 Z30 65)⟩,⟨Z935,Z4336,Z935,Z935⟩,⟨Z1770,(R Z5337 u124 124),Z1770,Z1770⟩,⟨(R u64 Z2471 64),(R Z6222 u111 111),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z243,Z3579,Z7430,Z243⟩,⟨Z1100,Z4668,Z1100,Z1100⟩,⟨Z1952,Z5525,Z1952,Z1952⟩,⟨Z2690,Z6485,Z2690,Z2690⟩⟩,⟨⟨Z461,Z3780,(R Z7675 u111 111),Z461⟩,⟨Z1310,(R Z4820 u78 78),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5729 u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2847 117),Z6737,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z661,(R Z4023 u78 78),Z661,Z661⟩,⟨Z1481,(R Z5145 u124 124),Z1481,Z1481⟩,⟨Z2299,Z5958,Z2299,Z2299⟩,⟨(R u121 Z3039 121),Z6879,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3424,Z7161,(R u4 (R u1 Z91 1) 4)⟩,⟨Z966,Z4398,Z966,Z966⟩,⟨Z1815,Z5390,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6294,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),Z3620,Z7475,(R Z303 u15 15)⟩,⟨Z1129,Z4701,Z1129,Z1129⟩,⟨Z1976,Z5565,Z1976,Z1976⟩,⟨(R u53 Z2735 53),Z6537,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3803,Z7754,(R u79 Z531 79)⟩,⟨Z1339,(R Z4854 u78 78),Z1339,Z1339⟩,⟨(R u106 Z2176 106),Z5795,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2918 57),Z6774,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4122,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1520,(R Z5180 u124 124),Z1520,Z1520⟩,⟨Z2356,Z6014,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6953,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3475,Z7288,(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),Z4520,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z5424,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2608,Z6358,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z346 4),Z3677,(R Z7564 u111 111),(R u4 Z346 4)⟩,⟨(R Z1180 u95 95),(R Z4751 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2013,(R Z5660 u124 124),Z2013,Z2013⟩,⟨Z2753,(R Z6582 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z574 68),Z3862,Z7806,(R u68 Z574 68)⟩,⟨Z1387,(R Z4883 u78 78),Z1387,Z1387⟩,⟨Z2210,Z5821,Z2210,Z2210⟩,⟨(R u121 Z2939 121),(R Z6803 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4206,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5234,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2388,Z6082,Z2388,Z2388⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R Z7006 u95 95) u111 111),(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3335,(R Z7073 u95 95),(R u1 Z14 1)⟩,⟨Z894,Z4290,Z894,Z894⟩,⟨(R Z1734 u42 42),Z5302,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2459,Z6170,Z2459,Z2459⟩⟩,⟨⟨(R u1 Z180 1),Z3539,(R Z7380 u111 111),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),Z4616,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1917 117),Z5492,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2666,Z6434,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z415 65),Z3737,Z7641,(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z4792 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2065,(R Z5699 u124 124),Z2065,Z2065⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6682,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u79 Z639 79),(R Z3985 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1447,Z5088,Z1447,Z1447⟩,⟨(R Z2265 u42 42),(R Z5854 u124 124),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3001 57),(R Z6852 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,Z7131,(R u65 Z34 65)⟩,⟨Z943,Z4362,Z943,Z943⟩,⟨Z1789,(R Z5360 u124 124),Z1789,Z1789⟩,⟨Z2491,Z6242,Z2491,Z2491⟩⟩,⟨⟨Z251,Z3585,Z7447,Z251⟩,⟨Z1113,Z4674,Z1113,Z1113⟩,⟨Z1961,Z5535,Z1961,Z1961⟩,⟨(R (R Z2714 u120 120) u124 124),Z6494,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z470 106),Z3786,(R Z7698 u95 95),(R u106 Z470 106)⟩,⟨Z1317,(R Z4838 u78 78),Z1317,Z1317⟩,⟨(R u121 Z2123 121),Z5736,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u56 Z2868 56) 64),Z6743,(R u64 (R u56 Z2868 56) 64),(R u64 (R u56 Z2868 56) 64)⟩⟩,⟨⟨Z665,(R Z4028 u78 78),Z665,Z665⟩,⟨Z1498,(R Z5162 u124 124),Z1498,Z1498⟩,⟨Z2320,Z5970,Z2320,Z2320⟩,⟨(R u64 Z3069 64),(R Z6892 u95 95),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3430,Z7227,(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,Z4414,Z970,Z970⟩,⟨(R u4 Z1822 4),(R Z5400 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6309,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z310,Z3637,(R Z7480 u111 111),Z310⟩,⟨Z1146,Z4708,Z1146,Z1146⟩,⟨Z1984,Z5571,Z1984,Z1984⟩,⟨(R u117 Z2739 117),Z6546,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z543,Z3809,(R Z7763 u111 111),Z543⟩,⟨Z1347,(R Z4868 u78 78),Z1347,Z1347⟩,⟨(R u106 Z2182 106),Z5800,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2926 57),Z6780,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4148,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1531,Z5186,Z1531,Z1531⟩,⟨Z2363,Z6034,Z2363,Z2363⟩,⟨Z3204,(R Z6973 u95 95),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3493,Z7297,(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),Z4530,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),Z5449,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2613,Z6370,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z353 4),Z3684,Z7573,(R u4 Z353 4)⟩,⟨(R u56 Z1189 56),(R Z4763 u78 78),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2025 u111 111),Z5675,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6593 u95 95),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u68 Z583 68),Z3875,(R Z7827 u111 111),(R u68 Z583 68)⟩,⟨Z1391,(R Z4888 u78 78),Z1391,Z1391⟩,⟨Z2219,Z5827,Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R Z6820 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4230,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1646 96),Z5260,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2403,Z6102,Z2403,Z2403⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z7028 u111 111),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R Z7079 u111 111),(R u65 Z21 65)⟩,⟨Z908,(R Z4302 u124 124),Z908,Z908⟩,⟨(R u106 Z1743 106),(R Z5310 u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2463,Z6186,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z207 65),Z3546,Z7393,(R u65 Z207 65)⟩,⟨Z1070,(R Z4637 u124 124),Z1070,Z1070⟩,⟨Z1939,Z5498,Z1939,Z1939⟩,⟨(R u56 Z2671 56),Z6453,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z424 65),Z3749,(R Z7656 u95 95),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z4799 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,Z5717,Z2078,Z2078⟩,⟨(R u53 Z2819 53),Z6716,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z653,(R Z3994 u78 78),Z653,Z653⟩,⟨Z1459,Z5108,Z1459,Z1459⟩,⟨(R u106 Z2269 106),(R Z5861 u124 124),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3011 57),Z6859,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3390,(R Z7139 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨Z948,Z4377,Z948,Z948⟩,⟨Z1796,(R Z5370 u124 124),Z1796,Z1796⟩,⟨(R (R Z2501 u111 111) u128 128),Z6254,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R Z275 u78 78),Z3591,Z7451,(R Z275 u78 78)⟩,⟨Z1119,(R Z4683 u124 124),Z1119,Z1119⟩,⟨Z1965,Z5551,Z1965,Z1965⟩,⟨(R (R Z2718 u120 120) u124 124),Z6509,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z493,Z3792,(R Z7720 u111 111),Z493⟩,⟨Z1325,(R Z4844 u78 78),Z1325,Z1325⟩,⟨(R u106 Z2163 106),Z5746,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u64 (R u56 Z2876 56) 64),Z6758,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨Z669,(R (R Z4037 u78 78) u124 124),Z669,Z669⟩,⟨Z1506,(R Z5169 u124 124),Z1506,Z1506⟩,⟨(R Z2344 u111 111),Z5982,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3076,(R Z6914 u111 111),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3451,Z7246,(R u4 Z148 4)⟩,⟨(R u4 Z980 4),Z4482,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R Z5405 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2581,Z6322,Z2581,Z2581⟩⟩,⟨⟨(R u79 Z327 79),Z3644,Z7501,(R u79 Z327 79)⟩,⟨Z1155,(R Z4724 u124 124),Z1155,Z1155⟩,⟨Z1998,(R Z5578 u124 124),Z1998,Z1998⟩,⟨(R u117 Z2743 117),Z6554,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3828,(R (R Z7779 u95 95) u111 111),(R u4 Z554 4)⟩,⟨Z1364,(R (R Z4873 u78 78) u124 124),Z1364,Z1364⟩,⟨(R u106 Z2186 106),(R Z5808 u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2930 121),(R Z6784 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z758,Z4169,Z758,Z758⟩,⟨(R u96 Z1539 96),(R Z5205 u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2375 106),Z6050,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3208 u128 128),Z6978,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3500,Z7303,(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R Z4541 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R Z5461 u124 124),Z1871,Z1871⟩,⟨Z2639,Z6386,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z367 68),Z3696,Z7586,(R u68 Z367 68)⟩,⟨(R u96 Z1213 96),(R Z4770 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2029 u111 111),Z5681,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2761 53),Z6622,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3879,(R Z7840 u111 111),(R u68 Z590 68)⟩,⟨Z1398,(R (R Z4895 u78 78) u124 124),Z1398,Z1398⟩,⟨Z2230,(R Z5836 u124 124),Z2230,Z2230⟩,⟨(R u57 Z2950 57),Z6825,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4245,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5266,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2409,Z6118,Z2409,Z2409⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7057,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,Z7107,(R u65 Z25 65)⟩,⟨Z915,Z4309,Z915,Z915⟩,⟨Z1750,Z5320,Z1750,Z1750⟩,⟨Z2467,Z6206,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z218 65),Z3570,Z7421,(R u65 Z218 65)⟩,⟨Z1090,Z4653,Z1090,Z1090⟩,⟨Z1948,(R Z5506 u124 124),Z1948,Z1948⟩,⟨(R u56 Z2678 56),Z6470,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u65 Z431 65),Z3763,Z7665,(R u65 Z431 65)⟩,⟨Z1299,(R Z4808 u78 78),Z1299,Z1299⟩,⟨(R Z2082 u120 120),(R Z5722 u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2843 117),Z6732,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z657,(R Z4014 u78 78),Z657,Z657⟩,⟨Z1472,Z5131,Z1472,Z1472⟩,⟨(R u106 Z2279 106),Z5868,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3015 57),Z6870,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3417,(R Z7143 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,Z4386,Z956,Z956⟩,⟨Z1805,Z5383,Z1805,Z1805⟩,⟨(R (R Z2505 u111 111) u128 128),Z6274,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3596,(R Z7459 u95 95),(R Z280 u78 78)⟩,⟨Z1125,Z4692,Z1125,Z1125⟩,⟨Z1972,Z5558,Z1972,Z1972⟩,⟨(R u53 Z2728 53),(R Z6522 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3797,(R (R Z7738 u95 95) u111 111),(R Z518 u15 15)⟩,⟨Z1335,(R Z4850 u78 78),Z1335,Z1335⟩,⟨(R u106 Z2171 106),Z5789,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u56 Z2882 56),Z6768,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z676,(R Z4042 u78 78),Z676,Z676⟩,⟨Z1510,(R Z5175 u124 124),Z1510,Z1510⟩,⟨Z2348,(R Z5994 u95 95),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6934,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3470,(R (R Z7262 u95 95) u111 111),(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R Z4501 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R Z5415 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2598,(R Z6338 u111 111),Z2598,Z2598⟩⟩,⟨⟨(R u4 Z339 4),Z3651,Z7520,(R u4 Z339 4)⟩,⟨(R Z1176 u95 95),(R Z4728 u124 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2004,(R Z5585 u124 124),Z2004,Z2004⟩,⟨(R u117 Z2748 117),Z6562,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3839,(R (R Z7791 u95 95) u111 111),(R u4 Z561 4)⟩,⟨Z1375,(R Z4878 u78 78),Z1375,Z1375⟩,⟨Z2194,Z5816,Z2194,Z2194⟩,⟨(R u121 Z2935 121),(R Z6790 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4183,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1564,(R Z5219 u124 124),Z1564,Z1564⟩,⟨(R u106 Z2380 106),Z6062,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 Z3221 64),Z6995,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3506,Z7332,(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),Z4596,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),Z5479,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2648,Z6406,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z377 68),Z3725,(R Z7600 u95 95),(R u68 Z377 68)⟩,⟨(R Z1231 u120 120),(R Z4776 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u56 Z2036 56),Z5687,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2785 117),(R Z6642 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z609,Z3883,Z609,Z609⟩,⟨(R Z1419 u32 32),Z5058,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2238 u111 111),Z5841,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2977 121),Z6837,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z864,Z4257,Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z5289 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2418,Z6130,Z2418,Z2418⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7063,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,Z7070,(R u1 Z9 1)⟩,⟨Z888,Z4282,Z888,Z888⟩,⟨Z1706,Z5296,Z1706,Z1706⟩,⟨Z2456,Z6154,Z2456,Z2456⟩⟩,⟨⟨(R u68 Z174 68),Z3533,(R (R Z7367 u95 95) u111 111),(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R Z4609 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),Z5488,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2661,Z6422,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z389 1),Z3732,(R Z7620 u111 111),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R Z4782 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2058,Z5693,Z2058,Z2058⟩,⟨Z2806,Z6666,Z2806,Z2806⟩⟩,⟨⟨(R Z623 u15 15),Z3954,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u96 Z1431 96),Z5072,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2248,(R Z5850 u124 124),Z2248,Z2248⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6846,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3376,Z7116,(R u65 Z31 65)⟩,⟨Z938,Z4346,Z938,Z938⟩,⟨Z1782,Z5339,Z1782,Z1782⟩,⟨Z2472,Z6226,Z2472,Z2472⟩⟩,⟨⟨Z248,Z3581,Z7432,Z248⟩,⟨Z1101,Z4670,Z1101,Z1101⟩,⟨Z1955,(R Z5529 u124 124),Z1955,Z1955⟩,⟨Z2695,Z6486,Z2695,Z2695⟩⟩,⟨⟨(R Z462 u42 42),Z3782,Z7676,(R Z462 u42 42)⟩,⟨Z1311,(R (R Z4823 u78 78) u124 124),Z1311,Z1311⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5730,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2848 117),Z6738,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z662,(R Z4025 u78 78),Z662,Z662⟩,⟨(R Z1495 u95 95),Z5147,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2316,Z5962,Z2316,Z2316⟩,⟨(R u121 Z3040 121),(R Z6881 u111 111),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3425,(R Z7167 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z967,Z4402,Z967,Z967⟩,⟨Z1816,(R Z5394 u124 124),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6298,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z304,Z3632,(R Z7476 u111 111),Z304⟩,⟨Z1134,Z4702,Z1134,Z1134⟩,⟨Z1977,Z5567,Z1977,Z1977⟩,⟨(R u53 Z2736 53),Z6541,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3805,Z7755,(R u79 Z532 79)⟩,⟨Z1340,(R (R Z4856 u78 78) u124 124),Z1340,Z1340⟩,⟨(R u106 Z2177 106),Z5796,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2920 57),Z6775,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4126,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1527 96),Z5181,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2357,(R Z6018 u111 111),Z2357,Z2357⟩,⟨Z3158,Z6957,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3488,Z7294,(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),Z4524,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R Z5428 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2609,Z6361,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z347 4),Z3679,Z7567,(R u4 Z347 4)⟩,⟨(R Z1181 u95 95),(R Z4753 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2016,Z5661,Z2016,Z2016⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z6586 u95 95),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u68 Z577 68),Z3866,(R Z7820 u111 111),(R u68 Z577 68)⟩,⟨(R Z1388 u95 95),(R Z4884 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2213,Z5822,Z2213,Z2213⟩,⟨(R u121 Z2942 121),(R Z6809 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4212,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5247,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u106 Z2391 106),Z6086,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),(R Z7007 u95 95),(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,Z7076,(R u1 Z15 1)⟩,⟨Z895,Z4293,Z895,Z895⟩,⟨Z1735,(R Z5304 u124 124),Z1735,Z1735⟩,⟨(R u64 Z2460 64),Z6174,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3540,(R Z7385 u111 111),(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),Z4620,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,Z5493,Z1924,Z1924⟩,⟨(R u56 Z2667 56),(R Z6438 u111 111),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u65 Z418 65),Z3738,Z7650,(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R (R Z4796 u78 78) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,(R Z5705 u124 124),Z2067,Z2067⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z6690 u111 111),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u79 Z640 79),(R Z3986 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1448,Z5096,Z1448,Z1448⟩,⟨(R Z2266 u42 42),Z5855,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3002 57),(R (R Z6853 u95 95) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3385,Z7133,(R u4 (R u1 Z36 1) 4)⟩,⟨Z944,Z4366,Z944,Z944⟩,⟨Z1790,Z5362,Z1790,Z1790⟩,⟨Z2493,Z6246,Z2493,Z2493⟩⟩,⟨⟨Z253,Z3586,Z7448,Z253⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨Z1962,(R Z5539 u124 124),Z1962,Z1962⟩,⟨(R Z2715 u120 120),(R Z6498 u95 95),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u106 Z476 106),Z3787,(R Z7699 u95 95),(R u106 Z476 106)⟩,⟨Z1319,(R Z4841 u78 78),Z1319,Z1319⟩,⟨(R u121 Z2125 121),Z5737,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u56 Z2871 56),Z6744,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z666,(R Z4029 u78 78),Z666,Z666⟩,⟨(R Z1499 u95 95),Z5163,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2321,Z5974,Z2321,Z2321⟩,⟨(R u64 Z3070 64),Z6895,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3441,Z7232,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),Z4418,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z5401,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6310,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u79 Z316 79),Z3639,(R Z7483 u111 111),(R u79 Z316 79)⟩,⟨Z1151,(R Z4721 u124 124),Z1151,Z1151⟩,⟨Z1986,Z5572,Z1986,Z1986⟩,⟨(R u117 Z2740 117),Z6549,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z546,Z3823,Z7764,Z546⟩,⟨Z1349,(R Z4869 u78 78),Z1349,Z1349⟩,⟨(R u106 Z2183 106),Z5801,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2927 57),Z6781,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4156,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨Z1533,(R Z5190 u124 124),Z1533,Z1533⟩,⟨Z2364,Z6038,Z2364,Z2364⟩,⟨(R Z3205 u128 128),Z6975,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3495,(R Z7298 u95 95),(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),Z4533,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R Z5451 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2623,Z6374,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z361 68),Z3686,Z7574,(R u68 Z361 68)⟩,⟨(R u56 Z1195 56),(R (R Z4765 u78 78) u124 124),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2026,(R Z5677 u124 124),Z2026,Z2026⟩,⟨(R u53 Z2758 53),(R Z6594 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3876,Z7828,(R u68 Z586 68)⟩,⟨(R Z1392 u95 95),(R Z4889 u78 78),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2223,(R Z5829 u124 124),Z2223,Z2223⟩,⟨Z2946,Z6821,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z814 1),Z4236,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1649 96),Z5261,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2404,Z6106,Z2404,Z2404⟩,⟨(R u64 Z3267 64),Z7053,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7080,(R u65 Z22 65)⟩,⟨Z911,(R Z4303 u124 124),Z911,Z911⟩,⟨Z1744,(R Z5311 u124 124),Z1744,Z1744⟩,⟨(R u64 Z2464 64),Z6190,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3563,(R Z7402 u95 95),(R u65 Z208 65)⟩,⟨Z1076,(R Z4638 u124 124),Z1076,Z1076⟩,⟨Z1942,(R Z5500 u124 124),Z1942,Z1942⟩,⟨(R u56 Z2672 56),Z6454,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z427 65),Z3753,(R (R Z7657 u95 95) u111 111),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z4801 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),Z5718,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2820 53),Z6718,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z654,(R Z4002 u78 78),Z654,Z654⟩,⟨Z1469,Z5109,Z1469,Z1469⟩,⟨(R u106 Z2270 106),Z5862,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3012 57),Z6861,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3412,(R Z7140 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,Z4378,Z950,Z950⟩,⟨Z1797,Z5371,Z1797,Z1797⟩,⟨(R Z2502 u111 111),(R Z6258 u95 95),(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R Z276 u78 78),Z3593,(R Z7455 u95 95),(R Z276 u78 78)⟩,⟨Z1122,Z4686,Z1122,Z1122⟩,⟨Z1967,Z5552,Z1967,Z1967⟩,⟨(R u53 Z2722 53),Z6510,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3793,Z7721,(R Z514 u15 15)⟩,⟨Z1326,(R (R Z4846 u78 78) u124 124),Z1326,Z1326⟩,⟨(R u106 Z2164 106),(R Z5750 u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6764,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨Z670,(R (R Z4038 u78 78) u124 124),Z670,Z670⟩,⟨Z1507,Z5171,Z1507,Z1507⟩,⟨(R Z2345 u111 111),Z5986,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6930,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3455,Z7251,(R u4 Z149 4)⟩,⟨(R u4 Z982 4),Z4490,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R Z5409 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2582,Z6326,Z2582,Z2582⟩⟩,⟨⟨Z330,Z3645,Z7506,Z330⟩,⟨Z1158,(R Z4725 u124 124),Z1158,Z1158⟩,⟨Z2000,Z5579,Z2000,Z2000⟩,⟨(R u117 Z2744 117),(R Z6557 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3830,(R Z7780 u95 95),(R u4 Z555 4)⟩,⟨Z1367,(R Z4874 u78 78),Z1367,Z1367⟩,⟨(R u106 Z2187 106),Z5809,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2932 121),Z6787,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z771,(R Z4177 u124 124),Z771,Z771⟩,⟨(R u96 Z1541 96),Z5207,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2376,Z6054,Z2376,Z2376⟩,⟨Z3209,Z6980,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3501,(R Z7304 u111 111),(R u68 Z166 68)⟩,⟨Z1018,(R Z4542 u124 124),Z1018,Z1018⟩,⟨(R u53 Z1874 53),Z5462,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2645,(R Z6390 u111 111),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z371 68),Z3719,(R Z7588 u95 95),(R u68 Z371 68)⟩,⟨(R u96 Z1216 96),(R Z4772 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2030,(R Z5684 u124 124),Z2030,Z2030⟩,⟨(R u53 Z2762 53),Z6630,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3880,(R Z7843 u111 111),(R u68 Z592 68)⟩,⟨Z1410,(R (R Z4901 u78 78) u124 124),Z1410,Z1410⟩,⟨Z2235,Z5837,Z2235,Z2235⟩,⟨(R u57 Z2951 57),Z6827,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4246,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5282 u124 124),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2412,Z6122,Z2412,Z2412⟩,⟨(R u64 (R u56 Z3275 56) 64),Z7058,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R Z7109 u95 95),(R u65 Z27 65)⟩,⟨Z916,Z4310,Z916,Z916⟩,⟨(R u106 Z1755 106),(R Z5324 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u64 Z2468 64),Z6210,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3575,(R Z7425 u95 95),(R u65 Z219 65)⟩,⟨Z1093,(R Z4662 u124 124),Z1093,Z1093⟩,⟨Z1949,(R Z5507 u124 124),Z1949,Z1949⟩,⟨(R u56 Z2679 56),Z6474,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨Z436,Z3775,Z7669,Z436⟩,⟨Z1300,(R (R Z4810 u78 78) u124 124),Z1300,Z1300⟩,⟨Z2083,Z5723,Z2083,Z2083⟩,⟨(R u117 Z2844 117),Z6733,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z658,(R Z4016 u78 78),Z658,Z658⟩,⟨Z1473,(R Z5135 u124 124),Z1473,Z1473⟩,⟨(R u106 Z2281 106),(R Z5872 u124 124),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z3036 121),(R Z6871 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨Z88,Z3418,Z7148,Z88⟩,⟨Z958,Z4388,Z958,Z958⟩,⟨Z1808,(R Z5387 u124 124),Z1808,Z1808⟩,⟨(R Z2506 u128 128),Z6278,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z281,Z3606,Z7466,Z281⟩,⟨Z1126,(R Z4697 u124 124),Z1126,Z1126⟩,⟨Z1973,Z5559,Z1973,Z1973⟩,⟨(R u53 Z2729 53),Z6525,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z519 u15 15),Z3799,Z7746,(R Z519 u15 15)⟩,⟨Z1336,(R Z4851 u78 78),Z1336,Z1336⟩,⟨(R u106 Z2173 106),Z5790,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2914 57),Z6769,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z677,(R Z4044 u78 78),Z677,Z677⟩,⟨Z1517,Z5176,Z1517,Z1517⟩,⟨Z2350,Z6002,Z2350,Z2350⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6938,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3471,(R Z7275 u111 111),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R Z4502 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R Z5416 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2601,Z6342,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z340 4),Z3671,(R Z7522 u95 95),(R u4 Z340 4)⟩,⟨(R Z1177 u95 95),Z4729,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2007,Z5586,Z2007,Z2007⟩,⟨(R u117 Z2749 117),(R Z6570 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3840,(R Z7792 u95 95),(R u4 Z563 4)⟩,⟨Z1376,(R (R Z4880 u78 78) u124 124),Z1376,Z1376⟩,⟨Z2196,Z5817,Z2196,Z2196⟩,⟨(R u121 Z2936 121),Z6791,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4186,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1566,Z5228,Z1566,Z1566⟩,⟨Z2382,(R Z6066 u95 95),Z2382,Z2382⟩,⟨Z3237,Z6999,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3527,Z7337,(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),Z4597,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),Z5480,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2649,Z6409,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z378 68),Z3726,(R Z7601 u95 95),(R u68 Z378 68)⟩,⟨Z1235,(R Z4777 u78 78),Z1235,Z1235⟩,⟨(R u56 Z2038 56),Z5688,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2786 117),Z6646,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z619,Z3884,Z619,Z619⟩,⟨(R Z1420 u32 32),Z5059,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2239,Z5842,Z2239,Z2239⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6839 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z877,Z4258,Z877,Z877⟩,⟨(R u65 Z1689 65),Z5290,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u15 15),(R Z6134 u95 95),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3317,Z7064,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36193 ok36193)
