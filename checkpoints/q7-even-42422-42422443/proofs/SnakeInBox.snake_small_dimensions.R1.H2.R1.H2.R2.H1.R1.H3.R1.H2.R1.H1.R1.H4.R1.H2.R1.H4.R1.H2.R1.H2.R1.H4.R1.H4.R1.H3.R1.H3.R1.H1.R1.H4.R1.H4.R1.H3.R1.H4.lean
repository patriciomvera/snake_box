import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s21432 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035923578652721198) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 1022407286104293408) (lf 1450033) (lf 1450033)) (node (lf 1958059) (lf 1153029269363392572) (lf 1958059) (lf 1958059)) (lf 8926461980)) (node (node (lf 80999653353768227677749252) (lf 102263037804602) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 17248526497) (lf 1044959922616074328) (lf 17248526497) (lf 17248526497)) (lf 2023651) (lf 8926265430)) (node (node (lf 10404224881745549475850) (lf 8053882958) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 100344827885064449117683724) (lf 7969741115451901263886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 3293455) (lf 8053489692)) (node (node (lf 15503515811) (lf 1022399588180606988) (lf 15503515811) (lf 15503515811)) (node (lf 53332555702301) (lf 1153042461221421082) (lf 53332555702301) (lf 53332555702301)) (lf 3375457) (lf 94564442865708))) (node (node (node (lf 7158066364012550996100) (lf 112155958018100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1532083) (lf 1022425978070679588) (lf 1532083) (lf 1532083)) (node (lf 16175177933) (lf 1153035866970128452) (lf 16175177933) (lf 16175177933)) (lf 1135001673023848492)) (node (node (lf 11745222795) (lf 102263038083130) (lf 11745222795) (lf 11745222795)) (node (lf 13758963909) (lf 6051225687487578062860) (lf 13758963909) (lf 13758963909)) (lf 7986798679) (lf 131950321729636)) (node (node (lf 51129237069837) (lf 8456503382) (lf 51129237069837) (lf 51129237069837)) (node (lf 44535523106831) (lf 7674539170375017906196) (lf 44535523106831) (lf 44535523106831)) (lf 3211553) (lf 112156897542172)) (node (node (lf 11611234443) (lf 1022399588314824718) (lf 11611234443) (lf 11611234443)) (node (lf 843875) (lf 936836688792502304) (lf 843875) (lf 843875)) (lf 3408241) (lf 94563771990060))) (node (node (node (lf 1237127) (lf 126450683084852) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665770) (lf 1022424879364341808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16175194287) (lf 8926117940)) (node (node (lf 14026940559) (lf 1035940071327137868) (lf 14026940559) (lf 14026940559)) (node (lf 7047028807) (lf 6493992581253686394892) (lf 7047028807) (lf 7047028807)) (lf 141304224653501) (lf 9060728952)) (node (node (lf 10403111055) (lf 138546787418208) (lf 10403111055) (lf 10403111055)) (node (lf 114912656949392) (lf 1153018271562596372) (lf 114912656949392) (lf 114912656949392)) (lf 3522869) (lf 126450683002908)) (node (node (lf 90673421238059478307602444) (lf 1022405086275698708) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9076870068535266394278) (lf 1153042461624074272) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441021) (lf 94566456492076))) (node (node (node (lf 1006739467) (lf 8486421110491804434490) (lf 1006739467) (lf 1006739467)) (node (lf 68723570860061) (lf 1022425980218163268) (lf 68723570860061) (lf 68723570860061)) (lf 132506789224625) (lf 112159112298572)) (node (node (lf 801725406134829203) (lf 112158642733132) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15638143177) (lf 1044912086343729164) (lf 15638143177) (lf 15638143177)) (lf 3383707) (lf 918829986595848220)) (node (node (lf 11208532131) (lf 1135039055815114852) (lf 11208532131) (lf 11208532131)) (node (lf 12618104419557713788950) (lf 1153049058022850582) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3342663) (lf 1080990361923141660)) (node (node (lf 34637904994343) (lf 1022424877619511318) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638249672) (lf 1153024869840420902) (lf 15638249672) (lf 15638249672)) (lf 94566925828124) (lf 1135002771930906670)))) (node (node (node (node (lf 155659) (lf 95665968119854) (lf 155659) (lf 155659)) (node (lf 11216124826914795126800) (lf 124805307678752) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1071986468854513834) (lf 1153035866433257532) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 8926511132)) (node (node (lf 112711552835723) (lf 102262635233338) (lf 112711552835723) (lf 112711552835723)) (node (lf 17248428193) (lf 140753059471464) (lf 17248428193) (lf 17248428193)) (lf 8389599349) (lf 138547391594582)) (node (node (lf 1269899) (lf 126451891093582) (lf 1269899) (lf 1269899)) (node (lf 114912724082829) (lf 1153018271159943182) (lf 114912724082829) (lf 114912724082829)) (lf 3227925) (lf 102259816349724)) (node (node (lf 3288670247) (lf 1022408384273760268) (lf 3288670247) (lf 3288670247)) (node (lf 2072797) (lf 1153011675298037792) (lf 2072797) (lf 2072797)) (lf 3514795) (lf 94566456131628))) (node (node (node (lf 303109) (lf 112158642372660) (lf 303109) (lf 303109)) (node (lf 12550824083) (lf 1022438072698765348) (lf 12550824083) (lf 12550824083)) (node (lf 15906480301) (lf 1153040265822011472) (lf 15906480301) (lf 15906480301)) (lf 918829990421299246)) (node (node (lf 2214731791) (lf 112156897558604) (lf 2214731791) (lf 2214731791)) (node (lf 98530627489893313900199942) (lf 7674539165976971395084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1693419988264583272) (lf 9060728932)) (node (node (lf 51129505521685) (lf 1080990361923141718) (lf 51129505521685) (lf 51129505521685)) (node (lf 53331750412365) (lf 6936696429023057936404) (lf 53331750412365) (lf 53331750412365)) (lf 3195173) (lf 1135019264605519900)) (node (node (lf 12550758539) (lf 1022408384407977998) (lf 12550758539) (lf 12550758539)) (node (lf 57731139018789) (lf 140748226281504) (lf 57731139018789) (lf 57731139018789)) (lf 3252619) (lf 94566053691436))) (node (node (node (lf 204817) (lf 8456503348) (lf 204817) (lf 204817)) (node (lf 94905178124557991190806554) (lf 1022438073504071728) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 13577312605488510992464) (lf 131950321729588)) (node (node (lf 11879587985) (lf 112158642536524) (lf 11879587985) (lf 11879587985)) (node (lf 5973352521) (lf 7969732107153134878732) (lf 5973352521) (lf 5973352521)) (lf 1153060608667254972) (lf 94561490010140)) (node (node (lf 87971266216078) (lf 1135033558256894048) (lf 87971266216078) (lf 87971266216078)) (node (lf 14832836805) (lf 990873288056487956) (lf 14832836805) (lf 14832836805)) (lf 3473723) (lf 8456421404)) (node (node (lf 97318390243469) (lf 1022420479438716948) (lf 97318390243469) (lf 97318390243469)) (node (lf 62129454243941) (lf 7674692301558441803812) (lf 62129454243941) (lf 62129454243941)) (lf 3359103) (lf 1135001672419672108))) (node (node (node (lf 10403029131) (lf 102260353384506) (lf 10403029131) (lf 10403029131)) (node (lf 68723570745373) (lf 1044959921273897028) (lf 68723570745373) (lf 68723570745373)) (lf 8892402629997261095088) (lf 112159112495180)) (node (node (lf 10182728842672787832836) (lf 126450683002958) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1679563) (lf 8117504218126684389388) (lf 1679563) (lf 1679563)) (lf 3260681) (lf 95664222879772)) (node (node (lf 12013887651) (lf 138546921832548) (lf 12013887651) (lf 12013887651)) (node (lf 53332287348761) (lf 7674566195271317061658) (lf 53332287348761) (lf 53332287348761)) (lf 3490125) (lf 131949449314332)) (node (node (lf 34637770711055) (lf 1022438071759241238) (lf 34637770711055) (lf 34637770711055)) (node (lf 893003) (lf 990888681219276848) (lf 893003) (lf 893003)) (lf 102263507337244) (lf 918829986730311726)))) (node (node (node (node (lf 1204357) (lf 918836583665713204) (lf 1204357) (lf 1204357)) (node (lf 132503030849709) (lf 1022435873407041568) (lf 132503030849709) (lf 132503030849709)) (node (lf 7584194605) (lf 1153042463503122492) (lf 7584194605) (lf 7584194605)) (lf 837764097616855084)) (node (node (lf 918828891447050372) (lf 102263037919290) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 13356277955) (lf 6051198665889813790732) (lf 13356277955) (lf 13356277955)) (lf 8389566517) (lf 8926298208)) (node (node (lf 18143888236565) (lf 131949851967566) (lf 18143888236565) (lf 18143888236565)) (node (lf 130306155323533) (lf 7969930266636251168782) (lf 130306155323533) (lf 130306155323533)) (lf 3227927) (lf 1035930175722176540)) (node (node (lf 7046832169) (lf 1022425976460066828) (lf 7046832169) (lf 7046832169)) (node (lf 53332555800609) (lf 7969786161343779700768) (lf 53332555800609) (lf 53332555800609)) (lf 3359079) (lf 8855274919476792344620))) (node (node (node (lf 1351813) (lf 131948912164916) (lf 1351813) (lf 1351813)) (node (lf 93091568025196665124454420) (lf 1022420480646676518) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7584211023) (lf 1153049062452035672) (lf 7584211023) (lf 7584211023)) (lf 95666572099630)) (node (node (lf 3288473613) (lf 1135019264605536332) (lf 3288473613) (lf 3288473613)) (node (lf 109964519030918) (lf 6493974566855176880140) (lf 109964519030918) (lf 109964519030918)) (lf 1040507) (lf 131949851967493)) (node (node (lf 33537050976269) (lf 1135039055815114838) (lf 33537050976269) (lf 33537050976269)) (node (lf 53331750395921) (lf 7969714097152671875092) (lf 53331750395921) (lf 53331750395921)) (lf 3440941) (lf 6711525404)) (node (node (lf 33538393350181) (lf 1022425976594284558) (lf 33538393350181) (lf 33538393350181)) (node (lf 107598678076771388835266596) (lf 7674737335355692335136) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3449251) (lf 94564711579692))) (node (node (node (lf 79791760605869320014184452) (lf 126452293746740) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 846779546229620890) (lf 1022425979681292348) (lf 846779546229620890) (lf 846779546229620890)) (lf 141303419363537) (lf 918836587491065914)) (node (node (lf 1204243) (lf 112158642569292) (lf 1204243) (lf 1204243)) (node (lf 14027399367) (lf 8117360102938608271372) (lf 14027399367) (lf 14027399367)) (lf 1720444884832141374) (lf 94563771711516)) (node (node (lf 10625756950164750401552) (lf 131949851967584) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14832672917) (lf 8560280123490093989908) (lf 14832672917) (lf 14832672917)) (lf 3547567) (lf 8053850140)) (node (node (lf 6936768500368374268044) (lf 1022435872601735188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66527500754985) (lf 140748494716964) (lf 66527500754985) (lf 66527500754985)) (lf 3473791) (lf 1035922480751755308))) (node (node (node (lf 11476787339) (lf 1080966172667134010) (lf 11476787339) (lf 11476787339)) (node (lf 16980091053) (lf 1022438074980466758) (lf 16980091053) (lf 16980091053)) (lf 974965) (lf 8926265422)) (node (node (lf 1237139) (lf 8456421454) (lf 1237139) (lf 1237139)) (node (lf 1679437) (lf 1153049057351761932) (lf 1679437) (lf 1679437)) (lf 3195149) (lf 95665967710236)) (node (node (lf 88253503491431971867082756) (lf 126452293894246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12691900407449987383320) (lf 1153018271965249562) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260753) (lf 8456699932)) (node (node (lf 131403519221927) (lf 1022407285701640218) (lf 131403519221927) (lf 131403519221927)) (node (lf 614443) (lf 7969930285327948841008) (lf 614443) (lf 614443)) (lf 9060401180) (lf 1080959575597367342)))) (node (node (node (node (lf 1204363) (lf 1080966172666970164) (lf 1204363) (lf 1204363)) (node (lf 16174686381) (lf 1022408385884373028) (lf 16174686381) (lf 16174686381)) (node (lf 8389501005) (lf 140751447654462) (lf 8389501005) (lf 8389501005)) (lf 94566926286892)) (node (node (lf 9961593089371192508422) (lf 1035930177333149754) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 55530505183301) (lf 7674512144379207122956) (lf 55530505183301) (lf 55530505183301)) (lf 8121147495) (lf 138547391594592)) (node (node (lf 15944730714125) (lf 126450683084886) (lf 15944730714125) (lf 15944730714125)) (node (lf 8707800064226900869260) (lf 5903651739295679725588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3162395) (lf 102263037575196)) (node (node (lf 3959808043) (lf 1022438071088152588) (lf 3959808043) (lf 3959808043)) (node (lf 1585320401323098144) (lf 7969840204539308245024) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3391851) (lf 918828888426643500))) (node (node (node (lf 188423) (lf 8053768244) (lf 188423) (lf 188423)) (node (lf 2023575) (lf 1022435873809694758) (lf 2023575) (lf 2023575)) (lf 8523735119) (lf 1135002772535476270)) (node (node (lf 5436219409) (lf 112158239801420) (lf 5436219409) (lf 5436219409)) (node (lf 1646665) (lf 7969714092754625363980) (lf 1646665) (lf 1646665)) (lf 14020088513050675347516) (lf 138547525812344)) (node (node (lf 10805797015) (lf 138546921832534) (lf 10805797015) (lf 10805797015)) (node (lf 101553901350691461164236816) (lf 6493992585651732906004) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3309873) (lf 138546787237916)) (node (node (lf 90671650296583557193433100) (lf 1044959917650018318) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 108203214782563847118798886) (lf 8560226086891635212320) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3219847) (lf 94564711661612))) (node (node (node (lf 1646725) (lf 8456699956) (lf 1646725) (lf 1646725)) (node (lf 33539064504349) (lf 1044959920737026108) (lf 33539064504349) (lf 33539064504349)) (lf 141303419347121) (lf 1135009369605242938)) (node (node (lf 10134659219) (lf 1080976068808933452) (lf 10134659219) (lf 10134659219)) (node (lf 14564270277) (lf 8560136003903971360780) (lf 14564270277) (lf 14564270277)) (lf 3195139) (lf 1080958476085461020)) (node (node (lf 10625756950164750401552) (lf 1080990361923141732) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 134154915709076) (lf 1153018271696814102) (lf 134154915709076) (lf 134154915709076)) (lf 3342661) (lf 131948912345116)) (node (node (lf 8707709974640019669132) (lf 1022401787874983958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66528037642281) (lf 1153049058962374692) (lf 66528037642281) (lf 66528037642281)) (lf 9060335621) (lf 94566456688684))) (node (node (node (lf 7453250302387237781643) (lf 102261024538682) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548465) (lf 1044959922079203408) (lf 1548465) (lf 1548465)) (lf 974899) (lf 9060679758)) (node (node (lf 2214797333) (lf 8053850190) (lf 2214797333) (lf 2214797333)) (node (lf 51132727140365) (lf 7674566188674247294990) (lf 51132727140365) (lf 51132727140365)) (lf 3162383) (lf 5771788316)) (node (node (lf 1368103) (lf 1135039055949430896) (lf 1368103) (lf 1368103)) (node (lf 1663131) (lf 8117504225823265783834) (lf 1663131) (lf 1663131)) (lf 3227993) (lf 8855220876281263800364)) (node (node (lf 8781442908838841073806) (lf 1022431474957811738) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1941707) (lf 1153040263674527792) (lf 1941707) (lf 1941707)) (lf 6711115783) (lf 95665565384750))))) (node (node (node (node (node (lf 548869) (lf 1080959575597514798) (lf 548869) (lf 548869)) (node (lf 26941189365801) (lf 1022408385615937568) (lf 26941189365801) (lf 26941189365801)) (node (lf 1859787) (lf 1153030368875036732) (lf 1859787) (lf 1859787)) (lf 8053293063)) (node (node (lf 81000833945388945089052676) (lf 102261293056058) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450145) (lf 140752723837016) (lf 1450145) (lf 1450145)) (lf 1859763) (lf 8926298198)) (node (node (lf 1270030489893355530) (lf 138546787418190) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 100344827939109294114947084) (lf 8117315068041846112270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3326223) (lf 138546787024924)) (node (node (lf 15503581351) (lf 1022401787203895308) (lf 15503581351) (lf 15503581351)) (node (lf 68725987057693) (lf 6493992592248802672672) (lf 68725987057693) (lf 68725987057693)) (lf 3408225) (lf 94564711301164))) (node (node (node (lf 1089541) (lf 112156629106740) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 936838889090973732) (lf 1466531) (lf 1466531)) (node (lf 16175177901) (lf 1153042464039993412) (lf 16175177901) (lf 16175177901)) (lf 94566926499884)) (node (node (lf 783705509597364358) (lf 1135009369135480890) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 918844288368394372) (lf 6493947545257412608012) (lf 918844288368394372) (lf 918844288368394372)) (lf 2023655) (lf 8926462052)) (node (node (lf 51131384569883) (lf 8053882966) (lf 51131384569883) (lf 51131384569883)) (node (lf 12322920481182758551622) (lf 8117261028144852451348) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 3244321) (lf 1035940071326973980)) (node (node (lf 11745452195) (lf 1022401787338113038) (lf 11745452195) (lf 11745452195)) (node (lf 1892579) (lf 972865486348337184) (lf 1892579) (lf 1892579)) (lf 3441009) (lf 94564443078700))) (node (node (node (lf 1368199) (lf 131948912312372) (lf 1368199) (lf 1368199)) (node (lf 94905178124558541550665754) (lf 1022425978875985968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040911023) (lf 9060335668)) (node (node (lf 10805715085) (lf 1080976068271931468) (lf 10805715085) (lf 10805715085)) (node (lf 5436416069) (lf 6936714439023520940044) (lf 5436416069) (lf 5436416069)) (lf 141304224522429) (lf 138547391611004)) (node (node (lf 1269911) (lf 8456536160) (lf 1269911) (lf 1269911)) (node (lf 131955422757008) (lf 8117414150532183326740) (lf 131955422757008) (lf 131955422757008)) (lf 3359035) (lf 131948912230428)) (node (node (lf 95119232770189) (lf 1022407285298987028) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781695141208057757862) (lf 1153012775078117412) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473789) (lf 1035922479141126188))) (node (node (node (lf 1812045835) (lf 8855355991966666555450) (lf 1812045835) (lf 1812045835)) (node (lf 33538661785629) (lf 1022431477776384068) (lf 33538661785629) (lf 33538661785629)) (lf 141303419117745) (lf 112159112331340)) (node (node (lf 1220629) (lf 1135019264740130892) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 140746884104204) (lf 1663051) (lf 1663051)) (lf 3178761) (lf 95662746484764)) (node (node (lf 11476967587) (lf 131949851967588) (lf 11476967587) (lf 11476967587)) (node (lf 1777753) (lf 6493974574551758274586) (lf 1777753) (lf 1777753)) (lf 3375437) (lf 126451891093532)) (node (node (lf 26941189316623) (lf 1022425977131155478) (lf 26941189316623) (lf 26941189316623)) (node (lf 131957033582792) (lf 990883183661137958) (lf 131957033582792) (lf 131957033582792)) (lf 95666437472284) (lf 7527109347266800336942)))) (node (node (node (node (lf 548875) (lf 1135002771931463726) (lf 548875) (lf 548875)) (node (lf 11216124826914795094032) (lf 1022424878290599968) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7584194661) (lf 8117540273311982485564) (lf 7584194661) (lf 7584194661)) (lf 9060728860)) (node (node (lf 112711552868493) (lf 1135009369001033786) (lf 112711552868493) (lf 112711552868493)) (node (lf 140750106263712) (lf 1152999579327774732) (lf 140750106263712) (lf 140750106263712)) (lf 8121131109) (lf 138547525812310)) (node (node (lf 1532059) (lf 1135033558256894030) (lf 1532059) (lf 1532059)) (node (lf 121510062301381) (lf 8117414147233648443406) (lf 121510062301381) (lf 121510062301381)) (lf 3277077) (lf 102260353220636)) (node (node (lf 7046766631) (lf 1022413881831981068) (lf 7046766631) (lf 7046766631)) (node (lf 16980353229) (lf 6494001599448057430048) (lf 16980353229) (lf 16980353229)) (lf 3391845) (lf 7527109346167288709164))) (node (node (node (lf 565253) (lf 5772001332) (lf 565253) (lf 565253)) (node (lf 33538661720085) (lf 1044959919126413348) (lf 33538661720085) (lf 33538661720085)) (node (lf 1957999) (lf 1153042464845299792) (lf 1957999) (lf 1957999)) (lf 95666437734446)) (node (node (lf 3288473615) (lf 1035940071326990412) (lf 3288473615) (lf 3288473615)) (node (lf 98531217785703672605851654) (lf 8117261023746805940236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1693419988264583256) (lf 1135033558861054054)) (node (node (lf 33537319477261) (lf 126451891093590) (lf 33537319477261) (lf 33537319477261)) (node (lf 62127843434573) (lf 720657308400746516) (lf 62127843434573) (lf 62127843434573)) (lf 3211559) (lf 112158642372636)) (node (node (lf 6862972516324592599178) (lf 1022413881966198798) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64328208785445) (lf 7305793446681575456800) (lf 64328208785445) (lf 64328208785445)) (lf 3375481) (lf 1135001672419491884))) (node (node (node (lf 335889) (lf 138546787418164) (lf 335889) (lf 335889)) (node (lf 103366643826858) (lf 1044959919931719728) (lf 103366643826858) (lf 103366643826858)) (lf 13577312605488510992432) (lf 8926462004)) (node (node (lf 14027071633) (lf 1035940071327170636) (lf 14027071633) (lf 14027071633)) (node (lf 7047094345) (lf 8117306059743079727116) (lf 7047094345) (lf 7047094345)) (lf 1139544861982818492) (lf 837764092583575580)) (node (node (lf 1318945) (lf 126452293746784) (lf 1318945) (lf 1318945)) (node (lf 14832836757) (lf 140747420975124) (lf 14832836757) (lf 14832836757)) (lf 3522875) (lf 6711672860)) (node (node (lf 103915728511117) (lf 1022424877485293588) (lf 103915728511117) (lf 103915728511117)) (node (lf 66527500755045) (lf 7969840206738331500580) (lf 66527500755045) (lf 66527500755045)) (lf 3383707) (lf 94566456524844))) (node (node (node (lf 11476770955) (lf 102261024473146) (lf 11476770955) (lf 11476770955)) (node (lf 12685107373) (lf 140752723673156) (lf 12685107373) (lf 12685107373)) (lf 9445818464107209818288) (lf 1135019265209892940)) (node (node (lf 10000416900) (lf 131948912230478) (lf 10000416900) (lf 10000416900)) (node (lf 13758980235) (lf 1153035863212032012) (lf 13758980235) (lf 13758980235)) (lf 3293449) (lf 1080959575597105180)) (node (node (lf 1351717) (lf 9298240003512342544486) (lf 1351717) (lf 1351717)) (node (lf 66526963769417) (lf 8117288053041151606810) (lf 66526963769417) (lf 66526963769417)) (lf 3457359) (lf 1135039055815114780)) (node (node (lf 97318524510375) (lf 1044959918186889238) (lf 97318524510375) (lf 97318524510375)) (node (lf 892971) (lf 140749300023344) (lf 892971) (lf 892971)) (lf 5234720773) (lf 918829987938271278)))) (node (node (node (node (lf 1138823) (lf 102260353220660) (lf 1138823) (lf 1138823)) (node (lf 11879702673) (lf 1022438072430329888) (lf 11879702673) (lf 11879702673)) (node (lf 8389501029) (lf 1153049060572987452) (lf 8389501029) (lf 8389501029)) (lf 918828890909671468)) (node (node (lf 918828891648401540) (lf 8855473085556978401338) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 13624729795) (lf 6493920523659648335884) (lf 13624729795) (lf 13624729795)) (lf 7852564533) (lf 9060515936)) (node (node (lf 18143888236557) (lf 138546787582030) (lf 18143888236557) (lf 18143888236557)) (node (lf 121509793800333) (lf 8117504219226196017166) (lf 121509793800333) (lf 121509793800333)) (lf 3277079) (lf 1080966172666970140)) (node (node (lf 1400875) (lf 936825694951440396) (lf 1400875) (lf 1400875)) (node (lf 53332555735073) (lf 8117360113933724549152) (lf 53332555735073) (lf 53332555735073)) (lf 3424615) (lf 837764096744439852))) (node (node (node (lf 1613957) (lf 8053702708) (lf 1613957) (lf 1613957)) (node (lf 1466519) (lf 1022424878693253158) (lf 1466519) (lf 1466519)) (lf 7584210991) (lf 95666437914670)) (node (node (lf 5435957261) (lf 112158642389068) (lf 5435957261) (lf 5435957261)) (node (lf 1035937878814244998) (lf 6936696424625011425292) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1007675) (lf 131950321844336)) (node (node (lf 51129237020685) (lf 131949851967574) (lf 51129237020685) (lf 51129237020685)) (node (lf 101553310987325458780586000) (lf 8117288049742616723476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3457325) (lf 126450682937372)) (node (node (lf 26941055082509) (lf 1022431474152505358) (lf 26941055082509) (lf 26941055082509)) (node (lf 1892455) (lf 8117459193125526880288) (lf 1892455) (lf 1892455)) (lf 3473785) (lf 94566053756972))) (node (node (node (lf 1187975) (lf 131949449314356) (lf 1187975) (lf 1187975)) (node (lf 102816283967642) (lf 1022431477239513148) (lf 102816283967642) (lf 102816283967642)) (lf 132507191877809) (lf 102263507501114)) (node (node (lf 1543675923) (lf 8855473095452583051340) (lf 1543675923) (lf 1543675923)) (node (lf 14564270279) (lf 1153018271025725452) (lf 14564270279) (lf 14564270279)) (lf 1720444884832075838) (lf 94564442800156)) (node (node (lf 1297089471455658008) (lf 138546787582048) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 134155184308420) (lf 1153042460818767892) (lf 134155184308420) (lf 134155184308420)) (lf 3195205) (lf 138546787385372)) (node (node (lf 8707709976289488486564) (lf 1022438071625023508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66528037642341) (lf 1153029267752779812) (lf 66528037642341) (lf 66528037642341)) (lf 3506559) (lf 1080958476622889004))) (node (node (node (lf 13624270987) (lf 102262635085882) (lf 13624270987) (lf 13624270987)) (node (lf 138551150198956) (lf 1044959921408114758) (lf 138551150198956) (lf 138551150198956)) (lf 958547) (lf 6711525381)) (node (node (lf 1677910037) (lf 6711672910) (lf 1677910037) (lf 1677910037)) (node (lf 42336231399437) (lf 5903624714399380570126) (lf 42336231399437) (lf 42336231399437)) (lf 3244301) (lf 102258474123292)) (node (node (lf 11074289796) (lf 1135033558391292006) (lf 11074289796) (lf 11074289796)) (node (lf 1777864) (lf 8117414153830718210074) (lf 1777864) (lf 1777864)) (lf 3342673) (lf 138546921832476)) (node (node (lf 131403519221903) (lf 1022420479841370138) (lf 131403519221903) (lf 131403519221903)) (node (lf 109412288176133264657432618) (lf 8117504237917893689392) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 6442680327) (lf 95665565319214)))) (node (node (node (node (lf 1335435) (lf 1135009369000722484) (lf 1335435) (lf 1335435)) (node (lf 16174686353) (lf 1022413883442593828) (lf 16174686353) (lf 16174686353)) (node (lf 8389500973) (lf 990910671452045374) (lf 8389500973) (lf 8389500973)) (lf 1080958477495304236)) (node (node (lf 81605370723237347941498886) (lf 1080966173204283450) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11953832472922519257092) (lf 8117234002149041668108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8121147479) (lf 8926511200)) (node (node (lf 33537051025429) (lf 131948912312406) (lf 33537051025429) (lf 33537051025429)) (node (lf 8707854109071898132620) (lf 6493947549655459119124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3195163) (lf 112155421147164)) (node (node (lf 11745468587) (lf 1044959917515800588) (lf 11745468587) (lf 11745468587)) (node (lf 1585320401323032608) (lf 8117414157129253093408) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3457387) (lf 8855355984270085161004))) (node (node (node (lf 319495) (lf 138546787303476) (lf 319495) (lf 319495)) (node (lf 135251876954262) (lf 1022438072832983078) (lf 135251876954262) (lf 135251876954262)) (lf 8523735087) (lf 95666438127662)) (node (node (lf 9731956877) (lf 1135019264605601868) (lf 9731956877) (lf 9731956877)) (node (lf 4899528773) (lf 8117288045344570212364) (lf 4899528773) (lf 4899528773)) (lf 14020088513050675216444) (lf 8456699909)) (node (node (lf 1319067) (lf 126450683117664) (lf 1319067) (lf 1319067)) (node (lf 132505178579145) (lf 7969732111551181389844) (lf 132505178579145) (lf 132505178579145)) (lf 3326257) (lf 8456355868)) (node (node (lf 90673421238059478307651620) (lf 140752723230734) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 108203214782563297027211302) (lf 1153035864554209312) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375485) (lf 1080958476085887020))) (node (node (node (lf 1646737) (lf 138546921832500) (lf 1646737) (lf 1646737)) (node (lf 68723570860085) (lf 140752723607612) (lf 68723570860085) (lf 68723570860085)) (lf 132507057660081) (lf 102263507894330)) (node (node (lf 10403094675) (lf 9298239989218691383372) (lf 10403094675) (lf 10403094675)) (node (lf 15638012101) (lf 1153024868095590412) (lf 15638012101) (lf 15638012101)) (lf 3416479) (lf 94566053412892)) (node (node (lf 1319057) (lf 1135033558256894052) (lf 1319057) (lf 1319057)) (node (lf 134155184144532) (lf 8117414151631694954518) (lf 134155184144532) (lf 134155184144532)) (lf 3162439) (lf 8053882908)) (node (node (lf 8707709976289488437388) (lf 1022405086409916438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506789404873) (lf 7969786164642314584102) (lf 132506789404873) (lf 132506789404873)) (lf 9060515845) (lf 1135001672554086444))) (node (node (node (lf 1155085) (lf 1035930175722405946) (lf 1155085) (lf 1155085)) (node (lf 1548449) (lf 140751447810128) (lf 1548449) (lf 1548449)) (lf 2023669) (lf 138547391594574)) (node (node (lf 5972893717) (lf 138546787385422) (lf 5972893717) (lf 5972893717)) (node (lf 51132458639373) (lf 7969714093854136991758) (lf 51132458639373) (lf 51132458639373)) (lf 3211535) (lf 6442876956)) (node (node (lf 10846892702916925472774) (lf 138546921832568) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14765605018) (lf 1153035864151556122) (lf 14765605018) (lf 14765605018)) (lf 3277145) (lf 837764092583641132)) (node (node (lf 1071953480082866318) (lf 1022435873004388378) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1941675) (lf 1153042462697816112) (lf 1941675) (lf 1941675)) (lf 9060515868) (lf 1135002771931185198))))) (node (node (node (node (node (lf 90119) (lf 95665565466670) (lf 90119) (lf 90119)) (node (lf 62125695688749) (lf 1022413883174158368) (lf 62125695688749) (lf 62125695688749)) (node (lf 1859755) (lf 7969930291925018607676) (lf 1859755) (lf 1859755)) (lf 9060679708)) (node (node (lf 81000834017446539126980612) (lf 1035930175722487866) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2105521) (lf 1044959922884509788) (lf 2105521) (lf 2105521)) (lf 135256306630834) (lf 131950321729622)) (node (node (lf 12550627475) (lf 8456536142) (lf 12550627475) (lf 12550627475)) (node (lf 100344827939107644646129676) (lf 7969786151448175050766) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3178773) (lf 8456142876)) (node (node (lf 1035923583015338118) (lf 1022405085738827788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 68725718491165) (lf 738678303980027936) (lf 68725718491165) (lf 68725718491165)) (lf 3473761) (lf 1080958476085526572))) (node (node (node (lf 106501) (lf 1080976068271767604) (lf 106501) (lf 106501)) (node (lf 1466515) (lf 1022431475628900388) (lf 1466515) (lf 1466515)) (node (lf 16980484301) (lf 1153049061109858372) (lf 16980484301) (lf 16980484301)) (lf 95666437521454)) (node (node (lf 1187857) (lf 112155958034508) (lf 1187857) (lf 1187857)) (node (lf 1630279) (lf 6936669403027247153164) (lf 1630279) (lf 1630279)) (lf 66528306077785) (lf 138547391594596)) (node (node (lf 18143888187405) (lf 138546787418198) (lf 18143888187405) (lf 18143888187405)) (node (lf 12322920481182758551566) (lf 1153006176934510612) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3277089) (lf 1080976068271767580)) (node (node (lf 12550791339) (lf 1022405085873045518) (lf 12550791339) (lf 12550791339)) (node (lf 1859779) (lf 990879885126254624) (lf 1859779) (lf 1859779)) (lf 3457393) (lf 94564711514156))) (node (node (node (lf 1630343) (lf 8053850164) (lf 1630343) (lf 1630343)) (node (lf 94905178124558541550600218) (lf 1022431476434206768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1974385) (lf 8926298164)) (node (node (lf 11879456909) (lf 112158239883340) (lf 11879456909) (lf 11879456909)) (node (lf 5973286981) (lf 7231862344203410636812) (lf 5973286981) (lf 5973286981)) (lf 1153060609204256988) (lf 138547525828732)) (node (node (lf 1269903) (lf 1080990361923141728) (lf 1269903) (lf 1269903)) (node (lf 131955422724240) (lf 8560136008302017871892) (lf 131955422724240) (lf 131955422724240)) (lf 3391803) (lf 8053768220)) (node (node (lf 103915460059277) (lf 1022408384810631188) (lf 103915460059277) (lf 103915460059277)) (node (lf 9076870067985174806694) (lf 6936768495413189017636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506557) (lf 1080958476085919788))) (node (node (node (lf 1812062219) (lf 918836586618650682) (lf 1812062219) (lf 1812062219)) (node (lf 68723570810925) (lf 1022435875822960708) (lf 68723570810925) (lf 68723570810925)) (lf 9445818464107210014928) (lf 1035940073407561804)) (node (node (lf 29139004497941) (lf 6443155534) (lf 29139004497941) (lf 29139004497941)) (node (lf 5302231115) (lf 1153029266142167052) (lf 5302231115) (lf 5302231115)) (lf 3211529) (lf 95663283355676)) (node (node (lf 12013838499) (lf 138546787582052) (lf 12013838499) (lf 12013838499)) (node (lf 53332287348809) (lf 6936696432321592819738) (lf 53332287348809) (lf 53332287348809)) (lf 3391821) (lf 1135033558256893980)) (node (node (lf 34637904994319) (lf 1022431474689376278) (lf 34637904994319) (lf 34637904994319)) (node (lf 16108036296) (lf 1153024870511509552) (lf 16108036296) (lf 16108036296)) (lf 8925904924) (lf 837765194645454894)))) (node (node (node (node (lf 548883) (lf 95665968316462) (lf 548883) (lf 548883)) (node (lf 11216124826914660876304) (lf 1022425977802244128) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8389533805) (lf 1153040264479834172) (lf 8389533805) (lf 8389533805)) (lf 783720902088310828)) (node (node (lf 774698310208405636) (lf 102263037886522) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1597507) (lf 5682263784414951669772) (lf 1597507) (lf 1597507)) (lf 8121131061) (lf 9060728918)) (node (node (lf 12550627475) (lf 131949449314382) (lf 12550627475) (lf 12550627475)) (node (lf 114912724033677) (lf 1153024868229808142) (lf 114912724033677) (lf 114912724033677)) (lf 3162391) (lf 102261024309276)) (node (node (lf 3288670245) (lf 1022420478901846028) (lf 3288670245) (lf 3288670245)) (node (lf 16980353229) (lf 792721499508572192) (lf 16980353229) (lf 16980353229)) (lf 3424613) (lf 837764095133827116))) (node (node (node (lf 1155205) (lf 6443089972) (lf 1155205) (lf 1155205)) (node (lf 11363716799950764785700) (lf 140752723410980) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 7584211047) (lf 1153049061915164752) (lf 7584211047) (lf 7584211047)) (lf 95666572017710)) (node (node (lf 5435957263) (lf 1080976068271784012) (lf 5435957263) (lf 5435957263)) (node (lf 98531217821732469624815622) (lf 1153006176397639692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13872496543863466164312) (lf 126452763705446)) (node (node (lf 51129505521677) (lf 1135033558256894038) (lf 51129505521677) (lf 51129505521677)) (node (lf 62128917192783) (lf 7305631310497920057364) (lf 62128917192783) (lf 62128917192783)) (lf 3227943) (lf 5772001308)) (node (node (lf 1417261) (lf 1022420479036063758) (lf 1417261) (lf 1417261)) (node (lf 107598678076773038304280644) (lf 7674728328156437577760) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408249) (lf 94566456344620))) (node (node (node (lf 598033) (lf 8456536116) (lf 598033) (lf 598033)) (node (lf 103366643826842) (lf 140752723509296) (lf 103366643826842) (lf 103366643826842)) (lf 13577312605488510795824) (lf 138547391594548)) (node (node (lf 14027202705) (lf 1080976068271964236) (lf 14027202705) (lf 14027202705)) (node (lf 7047159881) (lf 1153011673955860492) (lf 7047159881) (lf 7047159881)) (lf 1720444884832141422) (lf 918828887084204060)) (node (node (lf 53328528777233) (lf 131949449314400) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564237461) (lf 8117504222524730900500) (lf 14564237461) (lf 14564237461)) (lf 3277119) (lf 126450683084828)) (node (node (lf 130304007577741) (lf 1022425976996937748) (lf 130304007577741) (lf 130304007577741)) (node (lf 57731273498665) (lf 1153024869706203172) (lf 57731273498665) (lf 57731273498665)) (lf 3408255) (lf 8855473077860397006892))) (node (node (node (lf 13624254603) (lf 102261292908602) (lf 13624254603) (lf 13624254603)) (node (lf 16980091067) (lf 1022431477910601798) (lf 16980091067) (lf 16980091067)) (lf 9445818464106941382832) (lf 112159112544332)) (node (node (lf 1252013892092182534) (lf 8053768270) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1663171) (lf 8560280119092047478796) (lf 1663171) (lf 1663171)) (lf 3326217) (lf 95665565057052)) (node (node (lf 55528894308389) (lf 1080990362862747750) (lf 55528894308389) (lf 55528894308389)) (node (lf 66526963769369) (lf 1153009475872096282) (lf 66526963769369) (lf 66526963769369)) (lf 3211601) (lf 131949851967516)) (node (node (lf 97318524510351) (lf 140752723296278) (lf 97318524510351) (lf 97318524510351)) (node (lf 909387) (lf 1153029268558086192) (lf 909387) (lf 909387)) (lf 5234720775) (lf 95663283617838)))) (node (node (node (node (lf 1204359) (lf 102261024309300) (lf 1204359) (lf 1204359)) (node (lf 16174686383) (lf 1044959918857977888) (lf 16174686383) (lf 16174686383)) (node (lf 7315693645) (lf 972891874627551294) (lf 7315693645) (lf 7315693645)) (lf 94566926106668)) (node (node (lf 1171471) (lf 1035930176930496570) (lf 1171471) (lf 1171471)) (node (lf 1017924579749298371) (lf 6936642381429482881036) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 2072821) (lf 126452763508832)) (node (node (lf 33537319477275) (lf 8456699982) (lf 33537319477275) (lf 33537319477275)) (node (lf 8707854109071898132676) (lf 8117540248023215046670) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3293463) (lf 102262634922012)) (node (node (lf 3154485291) (lf 1022431474018287628) (lf 3154485291) (lf 3154485291)) (node (lf 53332287299617) (lf 1153018272367902752) (lf 53332287299617) (lf 53332287299617)) (lf 3457383) (lf 9297996777246626889772))) (node (node (node (lf 1105927) (lf 138546787237940) (lf 1105927) (lf 1105927)) (node (lf 1368215) (lf 1022425978204897318) (lf 1368215) (lf 1368215)) (lf 8523735143) (lf 1035923580867362862)) (node (node (lf 3288604689) (lf 112156629188684) (lf 3288604689) (lf 3288604689)) (node (lf 126457260597382) (lf 720652910354235404) (lf 126457260597382) (lf 126457260597382)) (lf 2072701) (lf 131949851967495)) (node (node (lf 51131384569877) (lf 138546787582038) (lf 51131384569877) (lf 51131384569877)) (node (lf 101553901283135817486237712) (lf 8560009907512451268628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3522861) (lf 131948912164892)) (node (node (lf 33538393350157) (lf 1022435872199081998) (lf 33538393350157) (lf 33538393350157)) (node (lf 57731273252903) (lf 7969930276531855818784) (lf 57731273252903) (lf 57731273252903)) (lf 3506553) (lf 1135001672419557420))) (node (node (node (lf 1646727) (lf 131949851967540) (lf 1646727) (lf 1646727)) (node (lf 1548349) (lf 1022435875286089788) (lf 1548349) (lf 1548349)) (lf 141303419347177) (lf 102263507681338)) (node (node (lf 1812111379) (lf 1035940072535146572) (lf 1812111379) (lf 1812111379)) (node (lf 15638012103) (lf 7674692288364302270476) (lf 15638012103) (lf 15638012103)) (lf 17249050865) (lf 94564711235612)) (node (node (lf 1297089471455658000) (lf 8456700000) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 120960776175764) (lf 1153049057888632852) (lf 120960776175764) (lf 120960776175764)) (lf 3227973) (lf 8456503324)) (node (node (lf 8707655931444491223180) (lf 1044959918052671508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66527500738601) (lf 1153035864822644772) (lf 66527500738601) (lf 66527500738601)) (lf 3539327) (lf 1080958477025542188))) (node (node (node (lf 11476885643) (lf 1135009369000886330) (lf 11476885643) (lf 11476885643)) (node (lf 69823216705583) (lf 1022435876628267088) (lf 69823216705583) (lf 69823216705583)) (lf 958515) (lf 126452763508814)) (node (node (lf 2214797335) (lf 126450683084878) (lf 2214797335) (lf 2214797335)) (node (lf 51132727140421) (lf 6125039686479826386958) (lf 51132727140421) (lf 51132727140421)) (lf 3260685) (lf 112155286732828)) (node (node (lf 94569074278532) (lf 1135039055815180400) (lf 94569074278532) (lf 94569074278532)) (node (lf 1810635) (lf 1153024869035114522) (lf 1810635) (lf 1810635)) (lf 3424599) (lf 783720899605282860)) (node (node (lf 792729753094504590) (lf 1022424877887946778) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1958125) (lf 1153035865627951152) (lf 1958125) (lf 1958125)) (lf 9060483100) (lf 1135002771931119662)))) (node (node (node (node (lf 1335443) (lf 102263037575220) (lf 1335443) (lf 1335443)) (node (lf 1080961229026328720) (lf 1022420480512458788) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 7315497005) (lf 1044956066809086014) (lf 7315497005) (lf 7315497005)) (lf 1080958476085460999)) (node (node (lf 9961593105863934074886) (lf 1080966173606936634) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11953940559313576148996) (lf 1153002877862707212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8523800679) (lf 126452763508836)) (node (node (lf 51129237069845) (lf 8053850198) (lf 51129237069845) (lf 51129237069845)) (node (lf 8707854107422429315212) (lf 6936669407425293664276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3244315) (lf 112155958018076)) (node (node (lf 11611234467) (lf 140752723214348) (lf 11611234467) (lf 11611234467)) (node (lf 1585320401054597152) (lf 8560136014899087638560) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3285391) (lf 918828890037256236))) (node (node (node (lf 581639) (lf 8456421428) (lf 581639) (lf 581639)) (node (lf 1531963) (lf 1044959919260631078) (lf 1531963) (lf 1531963)) (lf 7449731119) (lf 102263507337268)) (node (node (lf 10805715087) (lf 112158642454604) (lf 10805715087) (lf 10805715087)) (node (lf 5436416071) (lf 8560009903114404757516) (lf 5436416071) (lf 5436416071)) (lf 14020088513050138345532) (lf 8926511224)) (node (node (lf 1319063) (lf 131948912345184) (lf 1319063) (lf 1319063)) (node (lf 132505178579089) (lf 1153011674492731412) (lf 132505178579089) (lf 132505178579089)) (lf 3424565) (lf 6443155484)) (node (node (lf 90673421238059478307651596) (lf 1022399588717477908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128108608413863) (lf 1153040262600785952) (lf 128108608413863) (lf 128108608413863)) (lf 3391869) (lf 94566053838892))) (node (node (node (lf 109960827551876) (lf 918836583800078394) (lf 109960827551876) (lf 109960827551876)) (node (lf 33539064438813) (lf 124807723647038) (lf 33539064438813) (lf 33539064438813)) (lf 141303419314385) (lf 112159112151116)) (node (node (lf 12013707411) (lf 1080976069211586636) (lf 12013707411) (lf 12013707411)) (node (lf 14564335817) (lf 972854491232059404) (lf 14564335817) (lf 14564335817)) (lf 3482023) (lf 1135001672419213340)) (node (node (lf 1335331) (lf 126452293746788) (lf 1335331) (lf 1335331)) (node (lf 65426915254343) (lf 1153024868766679062) (lf 65426915254343) (lf 65426915254343)) (lf 3227975) (lf 138546787418140)) (node (node (lf 1433647) (lf 1022407285433204758) (lf 1433647) (lf 1433647)) (node (lf 16108036326) (lf 8117360117232259432486) (lf 16108036326) (lf 16108036326)) (lf 126452897726469) (lf 95663954493486))) (node (node (node (lf 42333143965709) (lf 102262635151418) (lf 42333143965709) (lf 42333143965709)) (node (lf 2105533) (lf 140752723771472) (lf 2105533) (lf 2105533)) (lf 2007267) (lf 138547525812302)) (node (node (lf 5972959257) (lf 8456503374) (lf 5972959257) (lf 5972959257)) (node (lf 100344827939109294114947140) (lf 8117288046444081840142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3244303) (lf 6711312412)) (node (node (lf 10847144907794660253702) (lf 1022395190134030348) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1810525) (lf 8117540254620284813338) (lf 1810525) (lf 1810525)) (lf 3342681) (lf 918828887084269612)) (node (node (lf 1071953480082833550) (lf 1022438072027676698) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1958115) (lf 990895278289043516) (lf 1958115) (lf 1958115)) (lf 126450682527751) (lf 95665968037934))))) (node (node (node (node (node (lf 548871) (lf 1135002771931267118) (lf 548871) (lf 548871)) (node (lf 11215841098488869093392) (lf 1022420480244023328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1663147) (lf 8117504244514963456060) (lf 1663147) (lf 1663147)) (lf 138547391594524)) (node (node (lf 81000834017453136398098436) (lf 1080966172667281466) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 2105505) (lf 140752723869788) (lf 2105505) (lf 2105505)) (lf 2007157) (lf 8926462038)) (node (node (lf 1269907) (lf 1080990361923141710) (lf 1269907) (lf 1269907)) (node (lf 100344827939109294114897932) (lf 8117360104038119899150) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3195157) (lf 918836583665713180)) (node (node (lf 2751782949) (lf 1022407284762116108) (lf 2751782949) (lf 2751782949)) (node (lf 1810637) (lf 7969732118148251156512) (lf 1810637) (lf 1810637)) (lf 3490145) (lf 1135001672419278892))) (node (node (node (lf 172037) (lf 112158239719476) (lf 172037) (lf 172037)) (node (lf 12550824099) (lf 1022435873675477028) (lf 12550824099) (lf 12550824099)) (node (lf 16980484269) (lf 1153049061244076102) (lf 16980484269) (lf 16980484269)) (lf 837765197128482862)) (node (node (lf 1140973581) (lf 112156629123148) (lf 1140973581) (lf 1140973581)) (node (lf 56630687948871) (lf 693631312589963276) (lf 56630687948871) (lf 56630687948871)) (lf 13872496543863466164312) (lf 8926511204)) (node (node (lf 33537319477269) (lf 8456536150) (lf 33537319477269) (lf 33537319477269)) (node (lf 1712209) (lf 6493974571253223391252) (lf 1712209) (lf 1712209)) (lf 3326241) (lf 112158239719452)) (node (node (lf 12550758563) (lf 1022407284896333838) (lf 12550758563) (lf 12550758563)) (node (lf 1859747) (lf 1044923081460006944) (lf 1859747) (lf 1859747)) (lf 3482023) (lf 1080958476085739564))) (node (node (node (lf 139269) (lf 138546787385396) (lf 139269) (lf 139269)) (node (lf 94905178115550791936065562) (lf 1022435874480783408) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 62129454063665) (lf 126452897726516)) (node (node (lf 14026940557) (lf 1135019264605683788) (lf 14026940557) (lf 14026940557)) (node (lf 7047028805) (lf 7674584201973245181964) (lf 7047028805) (lf 7047028805)) (lf 1153060609204256956) (lf 783720896249823260)) (node (node (lf 1237135) (lf 126451891093600) (lf 1237135) (lf 1237135)) (node (lf 1080978823225868432) (lf 1153024868632461332) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3440955) (lf 138546787303452)) (node (node (lf 103915728511141) (lf 1022413882368851988) (lf 103915728511141) (lf 103915728511141)) (node (lf 1908841) (lf 1153018272636338212) (lf 1908841) (lf 1908841)) (lf 3539325) (lf 94566053871660))) (node (node (node (lf 9597722763) (lf 9298077849736501100602) (lf 9597722763) (lf 9597722763)) (node (lf 68723570810909) (lf 1022438074846249028) (lf 68723570810909) (lf 68723570810909)) (lf 9445818464107210014896) (lf 1080976069681348684)) (node (node (lf 83417800140907063963435012) (lf 6711590990) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13758980291) (lf 7674737324360576057356) (lf 13758980291) (lf 13758980291)) (lf 3227913) (lf 95663954444316)) (node (node (lf 11476983971) (lf 8456700004) (lf 11476983971) (lf 11476983971)) (node (lf 66526963769431) (lf 720660606935629850) (lf 66526963769431) (lf 66526963769431)) (lf 3457357) (lf 126452293746716)) (node (node (lf 34637770743823) (lf 1022435872735952918) (lf 34637770743823) (lf 34637770743823)) (node (lf 909421) (lf 972874282441359408) (lf 909421) (lf 909421)) (lf 9060122652) (lf 9297996778346138517550)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135002772065714222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 1022431475360464928) (lf 11879702701) (lf 11879702701)) (node (lf 7584194637) (lf 8560280145480326545468) (lf 7584194637) (lf 7584194637)) (lf 94566925893676)) (node (node (lf 918813498284261508) (lf 1035930175722520634) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4765294659) (lf 5903624713299868942348) (lf 4765294659) (lf 4765294659)) (lf 8389566565) (lf 6711672837)) (node (node (lf 12550627467) (lf 1135039055815114830) (lf 12550627467) (lf 12550627467)) (node (lf 121510062301325) (lf 990869989521604622) (lf 121510062301325) (lf 121510062301325)) (lf 3211543) (lf 102261292744732)) (node (node (lf 7046766629) (lf 1022424876948422668) (lf 7046766629) (lf 7046766629)) (node (lf 53332555800657) (lf 7674638256163890004000) (lf 53332555800657) (lf 53332555800657)) (lf 3457381) (lf 837764095402262572))) (node (node (node (lf 1220741) (lf 6711525428) (lf 1220741) (lf 1220741)) (node (lf 11363716799950764785684) (lf 1022413883576811558) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8523751535) (lf 1153042465382170712) (lf 8523751535) (lf 8523751535)) (lf 95666437881902)) (node (node (lf 2214731789) (lf 112158239735884) (lf 2214731789) (lf 2214731789)) (node (lf 98531217821735768226848774) (lf 6051252709085342334988) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1024123) (lf 1135039056419192944)) (node (node (lf 51131384602653) (lf 131949449314390) (lf 51131384602653) (lf 51131384602653)) (node (lf 62128917192781) (lf 7674566191972782178324) (lf 62128917192781) (lf 62128917192781)) (lf 3375405) (lf 6443089948)) (node (node (lf 26941055131661) (lf 1022424877082640398) (lf 26941055131661) (lf 26941055131661)) (node (lf 107598678076773038304280612) (lf 8117450185926272122912) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424633) (lf 94564443144236))) (node (node (node (lf 598041) (lf 1080990361923141684) (lf 598041) (lf 598041)) (node (lf 103366643761306) (lf 1022424880169648188) (lf 103366643761306) (lf 103366643761306)) (lf 141303419363561) (lf 8926511156)) (node (node (lf 7674638256168252850316) (lf 112158239916108) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 13490512069) (lf 7674638245168773726220) (lf 13490512069) (lf 13490512069)) (lf 14093884496544902529086) (lf 94563234840604)) (node (node (lf 1297054836503805968) (lf 1135039055815114848) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 16443449493) (lf 1153035863748902932) (lf 16443449493) (lf 16443449493)) (lf 3350935) (lf 131948912312348)) (node (node (lf 103915460010125) (lf 1022431474555158548) (lf 103915460010125) (lf 103915460010125)) (node (lf 66528037642343) (lf 972867685371592740) (lf 66528037642343) (lf 66528037642343)) (lf 3441023) (lf 1035922480349102124))) (node (node (node (lf 10403045515) (lf 1035930175722340410) (lf 10403045515) (lf 10403045515)) (node (lf 139100906021037) (lf 1022435875957178438) (lf 139100906021037) (lf 139100906021037)) (lf 9445818463007429755056) (lf 9060401230)) (node (node (lf 10256777027746147745798) (lf 138546787303502) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1663115) (lf 1153042460281896972) (lf 1663115) (lf 1663115)) (lf 3178765) (lf 1135002771930857500)) (node (node (lf 55528894341157) (lf 1135033558257041510) (lf 55528894341157) (lf 55528894341157)) (node (lf 12691792317210438467608) (lf 1153011674895384602) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3244369) (lf 138546787581980)) (node (node (lf 97318524477583) (lf 1022405086678351898) (lf 97318524477583) (lf 97318524477583)) (node (lf 909355) (lf 1153030368069730352) (lf 909355) (lf 909355)) (lf 9060335644) (lf 95663954706478)))) (node (node (node (node (lf 1597575) (lf 102261292744756) (lf 1597575) (lf 1597575)) (node (lf 11879686289) (lf 140752723378208) (lf 11879686289) (lf 11879686289)) (node (lf 7315693613) (lf 990906273405468734) (lf 7315693613) (lf 7315693613)) (lf 94566926172204)) (node (node (lf 9961448974183116652550) (lf 9298194943326812946490) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1613893) (lf 666609714825691148) (lf 1613893) (lf 1613893)) (lf 8523817079) (lf 131950321729632)) (node (node (lf 51129505521691) (lf 138546921832526) (lf 51129505521691) (lf 51129505521691)) (node (lf 8117504253868195217548) (lf 5903633724897170210836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3326231) (lf 1135009369000722460)) (node (node (lf 3959791659) (lf 1022435872064864268) (lf 3959791659) (lf 3959791659)) (node (lf 1585320401323098192) (lf 7674692299359418548256) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359083) (lf 837764097147093036))) (node (node (node (lf 122887) (lf 8456355892) (lf 122887) (lf 122887)) (node (lf 2023591) (lf 1022431475763118118) (lf 2023591) (lf 2023591)) (lf 7449927759) (lf 1080959577006932014)) (node (node (lf 5436088337) (lf 1080976068271849548) (lf 5436088337) (lf 5436088337)) (node (lf 126457193447558) (lf 7674566187574735667212) (lf 126457193447558) (lf 126457193447558)) (lf 14020088513050675347548) (lf 138547391594616)) (node (node (lf 51131384569869) (lf 8456699990) (lf 51131384569869) (lf 51131384569869)) (node (lf 101553901350691461298454544) (lf 1153009475469443092) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3260721) (lf 8053702684)) (node (node (lf 33538124849165) (lf 1022438071222370318) (lf 33538124849165) (lf 33538124849165)) (node (lf 108203214782563847118798918) (lf 8117504229121800667168) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3187075) (lf 94566456410156))) (node (node (node (lf 1187973) (lf 138546787582004) (lf 1187973) (lf 1187973)) (node (lf 33539064504365) (lf 1022438074309378108) (lf 33539064504365) (lf 33539064504365)) (lf 141303419347153) (lf 1080966174076698682)) (node (node (lf 1812127763) (lf 9298194953222417596492) (lf 1812127763) (lf 1812127763)) (node (lf 14027399365) (lf 8117414146134136815628) (lf 14027399365) (lf 14027399365)) (lf 17249042672) (lf 1035922479140667420)) (node (node (lf 1297089471455625232) (lf 138546921832544) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 134155184308372) (lf 1153011674626949142) (lf 134155184308372) (lf 134155184308372)) (lf 3260741) (lf 126450683117596)) (node (node (lf 8707709976289488486540) (lf 140752723279892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66528037642313) (lf 1153042461892509732) (lf 66528037642313) (lf 66528037642313)) (lf 95666437472263) (lf 1135001672419835948))) (node (node (node (lf 13624369291) (lf 102263037739066) (lf 13624369291) (lf 13624369291)) (node (lf 174830805049390) (lf 1022438075651555408) (lf 174830805049390) (lf 174830805049390)) (lf 974947) (lf 8926462030)) (node (node (lf 5972893719) (lf 131948912312398) (lf 5972893719) (lf 5972893719)) (node (lf 44535388872717) (lf 6493974567954688507918) (lf 44535388872717) (lf 44535388872717)) (lf 3326221) (lf 5234917404)) (node (node (lf 11544076420) (lf 131949852033136) (lf 11544076420) (lf 11544076420)) (node (lf 1810587) (lf 140747823628314) (lf 1810587) (lf 1810587)) (lf 3178841) (lf 783720899873718316)) (node (node (lf 1071953480082866342) (lf 1022425977399590938) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1941731) (lf 8117540266714912718896) (lf 1941731) (lf 1941731)) (lf 6711115781) (lf 95663954772014)))) (node (node (node (node (lf 1597603) (lf 112155421147188) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 1022424878559035428) (lf 3959857203) (lf 3959857203)) (node (lf 16980517101) (lf 140752253059134) (lf 16980517101) (lf 16980517101)) (lf 94566926450732)) (node (node (lf 11745239183) (lf 1135009369001230394) (lf 11745239183) (lf 11745239183)) (node (lf 13758931139) (lf 5903651734897633214476) (lf 13758931139) (lf 13758931139)) (lf 8523800663) (lf 126452897726564)) (node (node (lf 33537051025421) (lf 138546787385430) (lf 33537051025421) (lf 33537051025421)) (node (lf 8707854109071898083468) (lf 693635710636474388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3178785) (lf 112156629106716)) (node (node (lf 12550774955) (lf 1022398488803180558) (lf 12550774955) (lf 12550774955)) (node (lf 827491) (lf 1153024869437767712) (lf 827491) (lf 827491)) (lf 3375473) (lf 9298077842039919706156))) (node (node (node (lf 1171591) (lf 6711672884) (lf 1171591) (lf 1171591)) (node (lf 34638710399003) (lf 1022420481317765168) (lf 34638710399003) (lf 34638710399003)) (lf 16175194343) (lf 112159112134708)) (node (node (lf 11879456911) (lf 112156897706060) (lf 11879456911) (lf 11879456911)) (node (lf 5973286983) (lf 1153009474932572172) (lf 5973286983) (lf 5973286983)) (lf 114852565098911132447113276) (lf 8456699911)) (node (node (lf 1319055) (lf 8053882976) (lf 1319055) (lf 1319055)) (node (lf 131955422757064) (lf 8117360107336654782484) (lf 131955422757064) (lf 131955422757064)) (lf 3473717) (lf 6711590940)) (node (node (lf 90673421238057828838834188) (lf 1022401787740766228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076870068535266394310) (lf 8560280130087163756576) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3416479) (lf 1135001672419639340))) (node (node (node (lf 1138699) (lf 918836585008037946) (lf 1138699) (lf 1138699)) (node (lf 68723570860077) (lf 127558583386174) (lf 68723570860077) (lf 68723570860077)) (lf 141303419314353) (lf 112159112216652)) (node (node (lf 10403111059) (lf 1135019264605880396) (lf 10403111059) (lf 10403111059)) (node (lf 15638077641) (lf 990868890009976844) (lf 15638077641) (lf 15638077641)) (lf 3514795) (lf 94566456066076)) (node (node (lf 2617548835) (lf 131949449314404) (lf 2617548835) (lf 2617548835)) (node (lf 48934106488855) (lf 8117504223624242528278) (lf 48934106488855) (lf 48934106488855)) (lf 3260743) (lf 8456536092)) (node (node (lf 34637904994347) (lf 1022420479572934678) (lf 34637904994347) (lf 34637904994347)) (node (lf 131957033582792) (lf 1153018272770555942) (lf 131957033582792) (lf 131957033582792)) (lf 131950455947269) (lf 95665565106222))) (node (node (node (lf 42334217805837) (lf 1135009369000951866) (lf 42334217805837) (lf 42334217805837)) (node (lf 17248526513) (lf 1022438076188426328) (lf 17248526513) (lf 17248526513)) (lf 2007219) (lf 8926511182)) (node (node (lf 1269787) (lf 131948912345166) (lf 1269787) (lf 1269787)) (node (lf 100344237589254090412032012) (lf 1153011674090078222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3260687) (lf 131948911951900)) (node (node (lf 11745419427) (lf 1022398488668962828) (lf 11745419427) (lf 11745419427)) (node (lf 68725987057741) (lf 8560280126788628873242) (lf 68725987057741) (lf 68725987057741)) (lf 3318163) (lf 94563771777068)) (node (node (lf 1071952929991475342) (lf 1044959918455324698) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1958091) (lf 140750105329724) (lf 1958091) (lf 1958091)) (lf 126452897726492) (lf 95664223289390))))))
set_option maxRecDepth 524288 in
private def p21432 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142272c4eb00a1138e272805089b3138c028400f89b2003a269c4b109a509062598240849312cc12442438966090a123c4b3048d12de25784b6897f12bc25f44bd895e12f21d7c39f075d34661d28d189913066c644408d818a023263bc04518ed348e21c8c9096bf00bc5af418580860612159c04505650ac602282b0856b011415a42b7808a0ada048c02d0121023e016808e852b0e9414a40eb805e03aa051c03f0145024e016809287870e8c1e143c187460f021dfc3a3077d05de018817682e700c40b94175806205d2151c0330545313e2578c4e9a13108c6844ca580863292690c1b503622b32039c0730811347e24280e100f134765cf8c09072a303203cc405080601e464a4d1b886a0ee20ddc41702de06ea5a4c2e506520c9256fcadf169204945d24d1985a60b6414a4d0d822204945554af3965e2bcc1908b2c8b7b2ad459581331749152e2a585511a19138625784e08b07160c2de4ce7805a00c412a8d1719ce18f413286109a2f08640ed45c9895e172268ac48f082612e625784b89a2708640cf81d48a7f14fc299c5a70a65344608c89ee96c72d8c5938119156112ee25784ba988b06646224c79966e2afc08c8b6c8b9312e463c85c88ad7169c2b54d0f8a862acc08c8b648a8704440928aa489c313842a14d0d8baa32a2685c22d0b1f163c2d3853e9a1300b4018821103360752683c1250c0d34160b78a1c99eb061c51e408780a233d40434d03888208542334d018b4e163a273c5a909ce014267fc57302a2153c2934cdb866e336c0284cfd8b1a16c42e045b78aee14362db850c99f70544676cced0a21141e2dc850699f3096c3c64cf78f12096c3cb4cf599d61392679c52302b1140629c857f0a0131c606980ee89e3053c63884f099e30104021823a8af316a42bc4cef8a3e13e62db84f899db16a42914ceb8b7213c2674c0c900b9339e12f825b0c1d3396065805c99c71a44349805c99c30dc4274c05109d215ea66dccdb09cd337e16480fd072a0dc419c8cdd8af2336e2d4856e8d531a9c354805c99b3030402e421b84360172644c21118ff11040fd4597871231fa2bac5b10ae90fce1f984491912165a66bcc2107522f5266ac0cd00b9334e2a8854a8b2b169c2ca45c98b92150c267c4b1099e11e41204cd18a8a16ea667c44b040207da2b2c5650b0716fc2c14c838742320a666c49d086a1332665c40306f533260d28c92998f0a9c1db4cc588fe089c1a9829f0041330e0d2826d1899330620f84d5098d32fe1c0841d00fe31b265ec2db00b932ee174838706f5325e65a825106f6089c1148c968a3316dc28c4cb98a4a32de2748050996b101c1bd4cb3877a0f82658c42f099932be220846a8b37166c1f944db89b616f2656c32b0899138627085bb0971161e23f835689a710e426944df89be161a655c49506ad329e20d8ca7099932a6258849d086a133a1ddc3a10775329e64284bc9937107c64d4ca587460e9c0c24c9b84da326a651c4e10b2e0fca650c4bf193f0fcc2dd85cb0b2d327610a828a9937135464cc495098d325e17782ed00410bae0cf8c4c85cf0bac1738020849b042c12645938b26173a64ac3a5074e0082649c22104a5324624f84cc8acf169c2b34c8f88220cac172807f060532362de85bf0b41322e61c859e9913172c2cf4c878962133a63dc1a518f5321663c85c88b2716c42c945998b320fca641c2a70775320610c81d2899b12c42664c7f892a131263ec22118f7042c1294c798b9616ea274c59d09d131de14882b298eb00c40b08172811b00b40e5808c98e7141c638c5b90a4131be057814e81bb03742424bb9805e089407543c589460f125d8c2cd05922ee25d6c02f00b90a4e022829297572eac15e82bb17592eae5d882c3175531ae50682bd141d0a4e14982b098d306440c78b8298cf010c02e4c57833610a4629c2e9081130de02282d500b92d7e06d80ea87c70b7c22e83e292b300b404645298b7214a22adc5b70ab524a616f805c909f042c6304581820e042401045458b96150a26ec96d0ec230dc26e810b112603fc258837718ae17242e684e109b616ec2a2895912d6109461a825504e21f344278197043e091a26ec90708721d84469833f07020ca4172814306ee315c5af85c90ba224a427084dd0b0215ac1cb835f06450d0e62a8396867f0cfc02d8342986f314c61b84e10b92315a629c38118a60ba44694c37896230dc44985bb12b225ac6348c670f9a158c63584b10b7625644b5838906f531b619482e5060531ae17182e911a6241c20e807f06520c0a634c4b10b76256424a896a98cf109c620c271188125661c18261097a104c4ac4c37896231843e68c570b9213842dd8c6512d60e0c61b4c6584da30f2631c329073531860cf826b049d311e20e8c4698bf12c413a843b0332134c625824487630e7c24984170761317613884c698b70934127847f07f6132a62cc5110b5213f262bc4b11252241c24f84390999315661c858098a70df41bd4c5185d20dea627c4910836099425c4c4d8442092a625c5cd189316fc2a24c4780fe06fa622c21f0481310e11081a504950ec60b783b098830e242654c3f86520e5a61ec10b1877088412645998b7e166261cc5cb0b9130de20d84bd04d21d8261ac49509950f161d1844303060f1215bc293056d30ce17282a70645) (ReplayFast.packedGroup 6 0xb5c1514e0f805e383a70ec3a30b3b1d6c3b483c90ec5152e13a854b0b39386e5428a15022e04a44ff8b5f13a9386670c8999024a274a70cc129025a25fa70bc74d07921d3a708ca85022e3842272c4e5040d385606383409c2704240838c949c2327fc5428129025a27544cd8e0f81b638360348c949c170b7c2308e09819a0d12703c42f092e321a659c2d5196513a6274836e9c0b0fd41fd81fa9c07036407545578aae15ea700c16102e9329e24a8ca69bf703144ac47e9865e0cb43f44ddb8916376a6fcc421067a030c18d4c999a8e173a3efcdd10b55132626a84c88dc31b8437246eb86b20c4c1ab46e18de237e424f86e7099a173426d86eb0dc21bba375cdfb0dce37e424f84cd0b9a136c13687df0dd61b84377841f19311b8608586e09bff106c6fecd2f099937ee24f8df9099a173426d86e70fbe1bac0858dfb0dc31ba466386e09bf337e43784dfb89aa1bba6fcc4390dc511be24a8cc088db11bc1fa846c8b5f0e842d747df8fbe1bc26fbc5c30afa1122679c4e719e51f7e3ef86e69beb0b941914df387a6129a3efc7df093e1b923efc42f099a173426d87df18ca1bba6eccdd9075d37c61c48c349bdf0e3461a43b7894e15c41db45a38ae6168a6f6c0ff06f537ae6bd8c869bd30b6c1514de7854e348c2e8856b06453796217840f065e11226f1c19704811ba6376848b0dd13726217849707a637246434de183a6076410b808e9baf1f7c6eb8d1504ce1f726ebc7df0ffd374e6e985d08fbf10346eb83830fbe12da2c4c5890b41377e6c585ce9baf103421786ed092e122425b84cd0ba2173c2be85731bae0f4c3744ddd87a60ebc6ec84a89bb70f4c1d647df891212443ef4dd98b1216b26ebc449071e129a6eac38304c212f26e9c57d0895374661c84cc9b9f124412d84b89b9b042c65d4dcb99161332363c25f0d8d1b8665d86e09b93322c2244dc789ba25126e2c1211b3d370e0f4817a9b8314e42814dbf888607da18fcdbd09b10c5e18f83f9062d33fe05b8cff066536f628680ec9b7702bc012803901a6138c2838db8889f113c1f24db9824a03a26dbc0d5022203a26dac5390a2d153e14d854f09ed36ce06683469b6311ec1ab4daf8582139a1e0c4a30886060c1e04dad87f2101c0e94dab86120c442044da986be03ba6d3c0d301d1369600e81728473039c0048080846708e411984849b47035408c80e885230a441514da180d2023a6cfc0610132020c6cecceb09f5366e0738d6d01dd366611280209b07360c27e451d81ae040c07785110a39365e0818d958a3213ba267cc390a8a133a6c9cc871b23312c1204d8f80d6031c0474cbd806632f26c6ccb700a2144c29c80ef001a0aa266dc2c9072a02dc66d4d8b8ae612a26c4ccfd0759361e06b80ec9b0b019404c4d838a2203b26c0c2c914f135fe5378a39076a2a026becb9317ee0e545f94c77859e31da6bdc5730b9d05c60af81709af307240ba4d7793aa08ac5154d75806600b418c4d7398aa0e6a6b8c41b097935be64284ba9adb141c2874d6b8876321a6b4c53d045d22de19488b69acf063c65b4d65891212ea27ac4f50a15358e421893d02de1eea6b0c42704de131a6afc1830475357620c84bc9ab721c4194886289a3125c2684c5d884e31726acc16f09260eba6abc25b0b39067e135819e9aab066c0eb4d53833607ea6a8c16f0459134625b8c8509a1352e248841b1a95353e20c88c29a9b083c1454d278922349a6a5c265097d172e21e85ca9a93099c24884ba9a8f15cc2554cb99972053a6a2c489198d350e20381d69a83016c1514d3f85460d5269ec29f06a534ee0cb821f048d34e616c83728b7f32ec1c3810f0b7d067e0cf824a9a6f065c1234d358826123c25b4d3380d62562698c4db187212dc1f384cc87db0fb42664d2f990a12e2696c443077d34ae06081fa9a530a441584ca186fe331c1948ca10b89349e13384be9a4b0a6c68dc54f00a115c62b885aa9a2f136c2d64c7185ca31c2689c48b079612a2272c51b09c934360c584e68417139428d820a99bf003c27d4cc786fe331620c84b68b530ca42d44ca7884a0e342624ca189be0e5a638c4af03320984650420d89ca146c1064c45882612fa619c367094d09260cc82488b9706542bf45bf84523312043c025010d16e62578ca68b6302dc66f45af8942331a2d4c4371865169e1d08d1a8b4b04a46864543824e150a2cec4b31889166e01c8c708b23108c68b458d8846344a2c5c2dd068109162598244875b0e7c1d640e7804e039a1dbc3a1076d05c60148170853700ac14d429d80560a72042c0250109020601280808107009404140ef807203ba076c03901d9025e01b8096813700dc04d4099806e026204ec037013905ee01d817a82fb00ec0be40e9804e03a2155c03d05550ab601e82ac855300f415442af807a0aba268c4b109a10ee61d083b88b1316fc2c545718b9616422abc59d0aad13d62ce84f48a6f167429b44ff8b3a13fa2afc59d0ae115762ce855e8aab16a42aa452d8b5214b2288c5a90a2114262d485088aa316a42ae45418aa2150229ac5510a6915a62c485688aff169c2cd457d8b4e16922b9c5b10b5d14f62d8853c8ab316c42c6454f8a9e15622b0c54f0af9154e2a785728a73153c2b0451b8afe14e2007c5b9001d13b62dc855289d716e428d405189da)) (q (ReplayFast.packedGroup 6 0x91a78cc19b041e36fa78bc40b0afd3c5646388fb0656253a416c82d10453c4e63a81f89b33088c6cc482d90860cac416406d81223b8c036837a8353024477181a919253b960cd842304223b92788c2e902160e2c1bd4ed388763b4a787c44118ad15c61e58d130ae2169a769c4390fdd043e2208ed2820b043c0824b5397822d4c0928aee9aeb0164019802d00ae3a2c6ba4bf1883222fa1dcc17907710bae1c98bf084df09bc175413182622a7a786c7c507961f32785c57d0b09171e174831a8a8315042e34105820a3252784c11915753c1e20c843d18e13c161e383c09e07101c0ea43b9885a0f3c24c83b89e0333bc0a84eff879e126425442fd86560bf277ec09f019d3bee07f824688f310c477b43af882205bc1e98ddd075e11e46854ef988160f4c2244ef7865611222c4cddb0b12112277ac031005a0742629c42118a53bce03f841d03793bc65a18ad7024a2e6a777c41d0afd32b60988133173525ae2188cac92c325841e5896a9ddb15f42264ddd88163772775c06b011d2b7e0628092889710cc22545bd95be16f4094812d152d36fe0c18dbe9abf128c6af4ee9879e257203bc07700d20c6a773c1d7069e07d2772c1d7069e354a771c06901213b865e881b715c53b7e1e083c709513b761e083c505aa0a4c1bd4edb8826123c1d74ed988160f4c680857d1bb60bd42244dd3885e102c70383d31ba53b5e20a839f02de06541318ca30a5e311a667c4430782060c1e38cce9dab11040cd8211084607dc63a81d29d9b16ec1f78ecc9da7066c21184089da301fc1318ac28a6b14d42e34d2f9a5e321a767cdcf19a2355a6f1c21f04ae378a74ac0f51d29000615f80008aaf0b142ab4c7381f231ca746c03d1d19336e07e8cda81df035c077417d831605f2759c4971d653a9607a8ea49b8b029c6e24dbb81ea36ea6f3c4391bcd005e16b801699cb01046724ea9815a3aa2748c0ad1d2136a607b8da8810b02b40424171830e05c270ec0fd1c3938360168e0c9b7303e46dc4d9f814e367a689c4991a25376e2058dda8b5f10dc2d745a7893a169a2cdc0f30b3507ce03381f29c8f02ec7234def884a37ba6aac2111aa93b362a2824087cf0f9c1f58d929d97031c0494e3f85be0f826c6c2d10569028e16d83e0800300f41af8d8d1d1a000471f4073807203dc2734071817e028c03880729d93108c234400780561554273800705353b1e0628eb49d8b031c1878da09d87078c7414ec187ea10040e940178066031c186805d002e0a8a75fc0c101453a9e0638ea69d7b03041a0410d821a00822abc55705350bf617282fc991b32342264ebb85a20aca75ccb5f06a9360e6c280d71b0507f602d837283eb07f420081f49d633ac418a4eb7996231541ce4eb580d22562759c4891bf93ac62148959062d369e09d837a81d3034c074422581e6369a070c22501c13abe0308eae82fb07a40be4eaf814e020a756cdab011d3aae01582c3196d3aa60328e9085630b441584ea7861a023a72cc0c71cb105f61da817c9d4b04440a841db8a2603b20e8c1d107f6076a751cdb505593a866c18e828aaf155c1b74e9f85aa0aca74ec313011d3a1e05982f7010539b6031808299f703e474340ef81ea33ec07740e981e603a47364e9b85a60ac274cc52102b13a1e0698e86869f019c05d808e84670d3c1194daf85ba0dca00ac03d1b5d0046008801500b908e667582389d2f0bec0414e95807232e26dbc0f91b6d01ae035806d08113a4e0f480969d230c8404c4e65804e3992747c70f0dfa096c3ae408580c20bdc04241f3817625620f6c02d018601720e0c1ed03e610220dcc1b907d607026b3c02901ee00e41668d6681d335b40744e8d8aba32dc00182a89d170d141a08e8988420c72038c07103da028a743c12918e7054463980e89a530b3c6944e8580560b1465b4e8380ca025a2a1c543151a045454a4e639cc604ac08a89829d030d7c4f54e7f932a0e544cb4e7d9cf2045472d4e7b80de325270bce170e9539e64fd839513f139de52c811513fd38360098e0c9ceb02a44d94e73888e283a738c47d052e0d62737c0f31cdb034c0764e6b81e201e272bc3c911a9394e7298a69058629e267ace5719ea28aa0b8c22b02e139a622f83dc9ccf03f407c89d09ccb32dc28580e89c6b38d40a74e6393e6044c4c64c41884e11f46204e61806200b40ec4e5f80c6020272ec38d0545396e529839514a93966187808e9caf063c0c58a189cab00ac0148a1e9ca70b2c1638a629ca302bc05b89949c9f1d343a842398a0e08e2726c72307961c82722ce45131a04944e44e45824e3912009c01300a6023a725ca79072a2a02724c03b006e26a2723c06701453916095897e947b39145258189147939160c8818b145d390e1698e229c8327441ca89ce9c7f144c0774e3d939a0d7c4de4e3b8ec22a226e4c40b1b911d861d187609c3b03d407c89e71c0627422dbc0ef0b6e0dba3b0ce1d0ec21d5e1e783d30ead38e60538cb69c6f15ec1b84e359b7a147a3a6c3a30e9a0f2c3a549459c6624ec1e989449c670f2c1e7893c9c630ea45054e2f81ea03ba716c0b5041938ae01e803913c538a67078cca8ec30e8c3b083cb0eb1389e7138395072629fa713ca77072229d2712c3a702e5388e1d183a50565179e2f285e700b92a0e5418a7d072a285a710c30b1c3f) (ReplayFast.packedGroup 6 0x2afa486cbc1185e0e5461548f98c0e098c32648d984ca09a42f348c587260e44614489b9ad212fa44cc15b1df9222620c8489079e37dc66244c589aa1312402c4391f2d15061338d490a8208c23e9c1e517b5147607b851c8ed3101c1fd8d748ad3201444d87690ad2213c4bb87d3125e127c48688890872095413685b912e922264028c3d113515a62b188d9100a226c1c583831e2225d22b1c5690fa60e2c3b48977121a24bc21c8cbf093e37442b14853884e132a2b4c569100b22244ba88530ba217342b38c49113209c43e98769118a236465d80ff100923161c58cbf121922662e88977096637bc6f888d9084e257c3e9839f032e3bbc486488990a6173426d88991a2a257a429c977125e348c486484599760cfa402c25504e21f4c69d88528f7b173c29e821f04ae124c6a8475184be065c13a8471887611c22eac41b04d212fa2b4c84f1135107621285c687172554048c5c912a61d447d088891e2e1ef40cb825d0122211448e821f093e32ec43080ff048723dc2668c4b048d02461218fa1111217244a98389092a1d4478b87bd118a01fc7d48569083a23e41728861129a0cac180829706b62ee419f8275100a380c5af80eb1abe0dec00c8947056e247404882a715cd090e49f85c912a60e2c4aa87511f422224628884501fe087c12c824319a61754641493f8b92254c49f82711951378e2c985a6995332a44a685c908de254a49fc8450ea23e8444487bd04ba065c4628de30a9214cc49f8c469953231465487bd1e2f17247c989529953255421787511f4222240cb825d099e14bc6238845127f05bc49f4c9f843e12446684437894210da270c39f1e2d0fa61cf8413193e3452183c4e1048d0bfe18383e905fd25be1d183e08b931724209893e8b933e84444896f127e25542e48fa1111209d44028ca9128e12746c8c435091e37f2654cf1907821ef449f83c71a2a21142e18d011ab117264aa85c9087223e22e4c9551f4222242388199032e20143de8fa50b7630e46548f19128d11c62e4847108ea3642238cc8708e217227d2c7511f4222241308fa49f5325542e9891d1a4623e27d3c40d09713e9668a893e9e93087c6ab825b09223d22113c227034e094a641c4d311f110de21b8c829f4321141108fa09f470bb414a4fa198ca254c248884f0f7a099420d8c7b12aa201448e843b1f3f127c6fe4f4b870a10646934ecd80d200821f3c3e71e963b3425c4f9d879616ba79ec39f1e7a167c77b43b789360a9c21b83b69867126c6194ef788623bda7c8c39f1f2135562118d549e7b12cc79e434188ca119c0668340876f0f2c1db4ef787a63bda7cdc10b18a13e4620b85ca91af0f2c46b4f8f892e3ce46bd8df29e0f0f043fd4ddf893e1d124b7c2610ea1225e44b896e913309843b44897879216ba44ac3851e0d224e2208c52910b125c6ef8f3890f73ce4197834290df0b4c1594861883e13542cb4711910a21bc430887b07021c4243dc87b10c2226469185d309be0ca41cb83671129223e24f8cb090c3223c61c8861112e329c26a889511323ce4449488f90c2225c43d85ab194e135444a88991126125c1b38df3111d3ade1968eb6912f225c7c888971f3616ec7c74f9b913221ec61c8d2310dd3e66196840d072e160c25b4f919f2222127cbc49709993e561388cc09f27109c1388df09f230e0c3884f8f9a6a223a7c6c061012d3e2e0e58ec6817f0b64019803f017e0172752c0a91d4a33bc7414f4785d23d1a650c36719413e261f883029db73b6c67e8d349f0f0a5c071835a9f0b034c7324f8386fa12ea78ec4171e3932b60928cac9d8702ac7614f53893e3d4a1ddc49d0775356620b8d5882cb05940b9431f80760c7a685c4171ab205bc6854f81884e30d27bfc25904ba1e227bec3c71eed3dee1d1843f08d201ac10c8dfa8acb15941cb4d37989234da7bcc40b0b470f4c6f985a31eef10c419684489eeb0f4c3af4d9b81a6366a4b5c40f12d53be6218832d1df13dce1fc8c349ee333f425b4f6f865a11327b6c32f081e11327b5c42f08913bbe21c8eee98af0e8c2218c569beb0a941948df49ed3106420987208b6f03dc2db4f6788420cec150846905c20d527b2c39f082a12cc21d81990afd3d267a485469ec7376c6f9829706c60d4a6f9c48b1be53d86196832f11512096196832910493d7e16c835a8f0b3d7c3c282590db13d7e12b825d0dfd3d5e1948f569ebb0d9c1cb4f5787023d5c6364f5b8336110410881f69eb30f3c2d74f5782260e6a6e4c32f1b913d5619683969a07107c26a8d029ea710e46434f4f88763d3a3f0c2590fc13d4608f8abe9e9f10e43fa4f4d84c606541028ef29e970f9c6974cd18482334425f458987a616227a4c53d04593d1e2108d749e8b103425b4f43863a0b5c1a24f4188361eea47bc42f087223da6b4cd690b81055676984cc82a70f2c20b858e8093054c02481549e7f32146914f3d83323ca279dc4b3032e3bbe1728eee9e73125c6584f3787460f745444f35843e08c2799c2751c0d163e0b78d590b1e08c2798c25904ba1e02657c215195d3cbe10f84971b2709d421d81991b253cb620381fa8993107c2644f2b843e2122794c43d05ca328a0ebc40103ad3c9e21181d49e4b10e420d8eb29e47083c0ea4f2189b6313a78fc3cb0b4d3c761e58d58877710d41dd4f1b8332))) (q (q (ReplayFast.packedGroup 6 0x14ac283811b01ce08ac70d4a3382e200b407d80f314ca278416e8ce48a53282c28ac9f50a56141c6db41718a5614a40138a631ba214545198d6902e2290428d8a0b01f229740c4803b03c2370c10549af84f6293a4d6c3a7035a06cc0ba8a1e82e338846af89af02e2263c030852b0a5214545198d69007637445318ceb004e03e44d68125143e3abc0c384e70a4613f404c832902a105c613c83a71af2287c28a8a330a5614a42838a4f045605c40d68dfb00d227d406a811b01ce03e4710c2831415357e2958507007e389450f8283141603e4710802d00ce32540688d5f149e08ac09380e69c431454519852b0a52389450f898f1c4238c613c8a4e9c4306dc0b84d6994c60e9c05c80ad016629044d7898f1abe35e46b48a4f143e06b40b845159ba2298c6528515017202b452081ef135d374615c8e208a2b145411a89e101e63604013896d996e144c737451b850e29aa28acca503ba0e9c6e885150a26146c27f8e31148207bc4d78f8d013a263c1908d7914c2287c4b6818f14d138c665281dd07460e9c0c68191143e29a40ba83dd035a1114104452b8a1e374429542b387460e9415c8e21129a29a416082b314c138861d183e11ca5370e1d18445088e0f74534452b946614ac6fb4d75816e0542295ca5d0a5635d46e1815f1c37389450f4dc39b86051c4d74d758312062c5208d7514d137de24084830475374611a8e6f13c1362e01d818b09c5360601d8039146608d44f04d75874639a45354d6980ce37ea6afc0670119117e22f83de935b071c4d68a4f035a04ac0404d5187fa10140fd8ca49a7702a405a89aa9a2f10bc21a87cc9a270f2c1e485689a2300bc1d383a500de036c010489b822e044444d4d0b824a261a682c51f029d33de67b826704b2228a67bc77304b61c6266dca3714d9336620183f708fa0c6c1ab80c51759334e66982cd059629d2669cd81150132a616082bf1501320e1d28e20946f29e41da8a3694ab2a2453583a9145925de4bb8a14845f08bc67b87da845f08bc45182690e3108be12f825d0ee505b623e816d045e3304662894d17b525be4b78a31824a044c4df49ad874e05d2362c40307ee0e9472e831b054511ae50281b1140d08be117816d088a12041fe840509060fdc1d183e1129a028c71282d505c239545ed8c81189a1b146548a1d14a62954528803d190632bc2358ca5050628c411d8a07030e336c19081471359320e7128bdb143a32041438a071cb6250c424816f0f812f6e1fe83f704f209f423546c590b638940b6840519023134362422f845e05b45ed8cd3198a320c52c4cd3845e05b42028cd3198a29646268ca899a705b420283f70432331471281d297b705b45ed8cc587fa0fdc13c827d08cd2f6e117816d080a120c52c8e2514562d7c1288c8119522f6c42d4ca9995233da640c40507ee3202654c26504be2072641ce251aee216a051c3a301451bae37582a2987b263452782f714a530be68486229853345c6894a5f930a28140d98a0092df34444e0496785c225ba362c6c51145224650e8a3f03662632426ca49145206cc4cc47d1861a0a8a29fca71072629b2117ca5f0a7e08bc1e383f702da0ff4233840507460e9c13e8173109a074c3e882651a091f463ec83cb0fa108be29f8a5f074625744b3849909120f1c1fb816d07fa119c2348405074e11f413e8173109a31340e988910f96096c10f8c4f143a28fc2e081b30a7a15cc4c6822f0956005c071895586c60d6229fca5f02da0e8c100828504f2086442689550a7e1f2c1328a5a8a7f30a41e587110a7e1f42614c7d9114214fe132853e94bf25a41d18973079625ea4bbce311401258e72d8a068d8b2f6c3ed8257143905b64bb816d07ee0e8c23e8e2507ba258c51586c510b631043c48a5f14b2131c0d8828514951b160b6896307460f743628a5f84fa2a22362c3a307ba05b44b18e25145625dc20283f708fa313452c8d770d8a2f6c263828516be297c52589ff036208fc3cb4bdb92d205bc3ed46c594b210141fb8c4103b21b144518e0f14be08fc4ff4a4d9ab21f024bbc4b512ee29321d6cf710759293626b8f3692ef258c0b640bb81760172116c21f04b608b24baca2d149a06cc4ce49718746016c1ef496d87460e9474f49638746258c1e983c912e1258e1d18ee912cd21562238a4c838f0e9c0e381748d6b28547398a048a7f087c249819702de06ec29f822c8d6328a41d48a66895b0b641ab419f801236e20b6c40502da313444e8963074625b40cf87d50ad2215424583cb04ae087c685419f833e10140b68c4d113a258c1d1896d188225e442a856904b60f2c52c419f87460f720b6c3a307ba09544bb89630d621ad41d1896d090625d413c85691c4a215424c848b079628ac0b68a4b02de02d43ea819f188222743b68979043e386c209837d097e226c2e185c101ca34042b9820d075a0b142564ae781be39ea4bbc14b12eb258c1d1896d080a0fdc1ee85691c4a21541e58a2b142a05bc13d828303a61f524afc2dd068925561fb840507fa313413c895388ce11ac4a6c2df12dd21461c38cbb05d2108418a831d067a3ad2426c859109a0f2c42847678ee21d7c1e58766928f251c5b68121157d251e08b812d1559247648e8b37025a2a7248ec129123924fe16e8cd8925f362c2e043bb999a164c1dd491d8266) (ReplayFast.packedGroup 6 0x5ee09f89ba82bf34441c5409b88ca38ea046c0e7011a026c0bd815e82fb102c2c4417b81ce100c0bd817d06a2369a144c387054505f6241813b090204f404a803308fa05f46788d1e82fb0e8c63b817d0dd60fb43b081cf94f20c84539417d8692263a0bdc0e71906263a0afc3a318ee0e945068321141e0b5c64187d1054626141788eaf09e614240e7834d142214b44c280a7004a02540be8a1503de35445028a0303c606240bd815f1c4a28020e7c403138208944ed814306f5026e04680e70136073c0f6c8ab1419073e07383a5039e0b5c3e882a305e222ac6cf8990839f1cc407381cf01ce0b6c1d183df0bde0e9415183c7080632f40f68df90d8a0df42af41cf874622ac53981398e660c14398409b811a039c1d181cf0136229c09c8a790e661cc41e483ed0e6904e61d282d705460bc46cf87d1006e266c1608289131602ac0c884ad02721f444c084f712fe272e0798f8489ef1f444c0834d09ee265a256c0ab05ae1f44019898319ca26046c284fd0a12144425642898fa20a244ce48a7874a0b6c15182f11b3e229c4ca85ef03d9229e3e888a708ba2672256c22501ae25fc6d484ac914f0b6c1d183de895b0d344cb41ef874612b204dc3a3074a283c16b87d105462614178802500c2029c04184f309de13e404d81dd03de329450181e3140a12b623083de83df142450a817d14220d344e0822513b608d450181e9141105f6160852d1c4a28040c7807313b608d4504817d1405073e04681cf03de039c50983a50e6212b41e382db1cba157e1d6873889ef0d7c39644ad87461ccc3988a15060b0f2c39b41ef811a039c0f7898f06920d4418986eb0e360c9c39783ed065e1cd20f7c08d039e04ec07380950bde00cc03c81ef090211f4241813d1a3d07be1a680d90e5a0d4453f835f13d1073e15e808d01ce073c18281ee879b0e9423e84ad05450c161be898e83df02b401b83a3074a27bc18280df13b61cc439985ef1c1e07bc4e080d101e613dc16c82a305e20894732850b079a157c50a8335088a0f7a27bc37d143d0c161be80ad064e100c1fb83a506362614151806105f2020c16c84f71422154c1c78332839f0df44e5408d81ce100c046830513de229c0e7837a91570e8c63b41cf8fa2283c0568037074a0d241a8831314221bac4e082a3176203ec50a80270236016c5038093035a073c0e58a0518d21ad410648a793de26144b7812106a2284a182c08d01ce0c146658351114d2156544885514f9229e07380950066120424183a508fa22ac68f8055114d22ae04a8033008239aa453ccbb054512761af85b687db0ff41fb846905121192182c08d01ce282c061807b080a120c1d18ccb06fa0c4c0498c4104a605b424e849f060a21ac45388fb11e623d413084191b210c1624f83050746242c66685d309be0e641b38912860b0e8c18288ab1152217421a841314810c1620c8a4f0b8616ec2b38c3907da0c12527cdd51a6a21b224ec3a311ce23a445288ef10d2105421a849d1483123c1308dfc943f11f41ab4a0b8fa2282c4fc827b14a6046c09189cf06a229da505c3a318ee0c844fb8a0b062629c408e89cd0542030c008c01101d5282e061808f003203ac4e6811b04f629423e8c3a505ae1f421d6c48f08260eb2186c3a500d20c4c6a08e9c81bf010406f81ee811b2d7c07383a5011a0b5c64182a3061a04ec4e08a1302662612046c13b16be00dc073840307ee0e8c1d289c1141e02b450582d90692390c0a182a3142631ac50689db05e20c6c03b8135064203cc503808d140a287c2b78335088a0f7435a4a1f804e0e9c273818d02e62802505cb5f08fa0ddc1ab46eb874a11f416d86ea93eb367404049cb880637b2077c35f01dd26b62318db2931f100c6d3451b9ace38da073ca1f0716146c50580e71396263c4d68a62931f146c5058a1f071629ac0b683a307c629a46d78a650722299c4c787630eb61d8466685cd09b634d426a876e931f0ddc4fa851b131e282a50fca6b01ce272c28d8a0b1abe298401e8d6914ca0afc29583891c4a287c6c08cc514ba0ddc4fa8bdb050a293c6408a41022a06c43694d818a36282c6af8a61007a039c4e58d6914ca0afc2958389198a0ddc4fa83a31c7e29a43a6898f822a263c5354cc594ba111407e839514d6298c231845d148229a47128cc5016a064450f8e55149e06c41064d69805e100c1b980550696384c1bd4d5f8a36282c1fe83f71c46390c16a82d114ca29a453183951a2211a41428464935b0e541c989ad14c934461d1894494bb135c5354a3381b232524f0c3a31c9926be1c9812d0e3d26b61a58a66931f09f452748b5861e3b2a295c47d06a514a601f8d1085670e8c1d28eba84731ebc03f88b483df0e9c1d2802d1d9905c60f78ca481cf0e8c0b880e71482146c50580f9047214a429182b314d20f8c5354529816a053a159c0e71482064428d8a0b016a03e46c080270566139a28ac1910029039e0738e21047314540b881250252263c7628a6681cf14542958507074e08e44c7802d00d235e47c58a1f149e08ac1418a0b01f2039c06880d3192a01044f04239935a14a42958e25143e0a0c50580f9047206dc71849ad815e3882294ce25143e08ac71845158a2a282c2958ceb13ea14a44c78119135a0a0c52049ad816226b472f452993ea14a451989af01aa)) (q (ReplayFast.packedGroup 6 0x334c1a889d5004e13a427183e30a0e037c6db89fe81ab035473240ef80de039c092835113a9004e07383510013002423e835700de004c09680ee8027002423e8357002601bc2c4899880f30cf44b840098b6211f4073807905ae0d5c1d282a300de023400484d9175a0e8c066833d149629241c88e1689b3023403c80410d8a389446940879c4a33d2004c08d00de16c407e83a501ce01e416b82a305e211f41ab801300660e8c05a85db0b6e31dc39880870c3a17ec294802509ce1364279808300be002403189c11b7a2762043c08d0746039c03c85b718ee1cc423e82d706ae14a42ed806f016a16c407e83a505460bc400985fb010e00f42fc85fd0c060f2c5394087804a021c27381ad036613cc7008e6d13e116de073807905ae02342ed806f016a16c407e83a505460bc400985b70bbe17ec2ec85dc8bf7266c4cc83911c9d177e1d1803d006e31dc4d845dd804a139c04384f3035a06cc7578e01134d176e0c8818d1c4a28aa2ecc0e7074617622dbc06f002601e41d280e705ae0a8c2d8808d0b6e00947248201147a02d407e82f10bb626e44db82cd072233ca2edc02507463abc27984e70bb331dc39845b7880a0ff410081f9133225f44c4839103c61b9a277ceaf03c613bc27c8f8c8b63023423e80e700f20b5c1ab83a505460bc4009899700de02bc2db8ceb0abe009454085b10e6228e470e8d8a8b6f020c7578063136a14a44fd45b180f2004c4cb855f0e622a04537803d00de02bc01283a501ce0b5c15182f108fa0d5c2d889b50a5205c44fd8a4700c60644701879e8b6302bc1d183a71d5e13bc27c818503ba3e322afc8ab01cd03661fe840507460e9c0c28c67019a34aa03cc01300de100c1fb831b00f2036453f899705f226ba06cc06f00f2039c1d283f70026100c18d82a305720f3471380fd01b20dbc2bc85231aea157c0968589822e2d7c4c1455f933203be0898b5f13f9036603780fd00f2039c1d283f70026100c18d82a3059e0b6c15c8055079a389c01983a301b238445428a730b6e1c8c1538cfe81b303640c78e2519ea28841af823513b9036607780d90a3738942af40ef9c0638aa06cc0fd016e100c2718ceb06f614a40778a71132203644d840ef86be050c4c089e913420366096858880f3039c1d283f70026100c18d82a3059e0b6c15c8055079a01bc713803314ee29d44ca8a7914da03f4012812d015e00f406c851b09d20d7c07789e5028601e228dc18f1c4a2892077c35f028e279206cc0db01b203bc4fc401380de039c3e88013016e02d42568a45007e0d3c3e882a119b1004e23e801306ad0f561ea89fd0222274a1eac117025226fa0e7ca770252273a009c08d01ce1f440378ccb0a52037c707804500260bc42d883d513720f8c0e7866e87ab011406f86eb19a6389c28d85d907a2154c2b0833914ea29b44f2835f06dd0f4601a83d507960f442ed805087ab00d41d1869f0bba0f5402845d987460f4c1e7869e8a37011406f86eb19a6389c28d85530ac20dc453a89b514de0c84199451b87fa0114021803501be1bac6698e2707ee0e8c28d8469147a01442ec85df0bba1ad466d451b81be1bac1d38d791f1633d428d8051025e00a450e45b1808a010c1d185ff0bf617c46bf8cdb07c60f2c1e485b0935726ac08b811514ad27060208a32935727f409789f28a3729fc514851b13d1163e249858e934b0b241998cdd06dd2586707837a81df03bc4f248d5830e28ba469c06f01520e8c0738c770e621bac71587d10abe234c4cd8997133226044c8898707220d7c0c784e891a7039c3e8855f00de02a41d282d705460bc40308eaf09e613bc27384f90a5a077404b46c58746039c16b8c7708fa0d5c3e8806f1c4a1b1401f80c11759229e05a80af13151e7e3758cf309c633ac041899707222662398cca914de0b3453946eb81fa03d44f346c58abe38ac4dc89b5136e269c4be89a113620b3407e8391031e02bc1af84e88d6b111c4d583211485187601e803b146916de53c82f91335162617c8eae8abf00a401289868a5b329467a44f79e023a0a256c0b71ce912064cf89cd139e117e1908cfe87c72a047408a72863f0e8c46988d507a6232a106c2f9036a1e7a0bdc3cb124901be037828702f507b606b85b6811b028c073406f82f6023407389a5014601ba079c3a308bd01ce1d183e280df01bc16b80c1060901be50a8e251402063c0148a0f059601bc1a68a11050a281435a80b901e601cc70189da81e702e42b7835114260d34508838f06720bc417c834f130901be50a8a0f059627040f68985016603cc03780fb017e2842037ce25140205c4501803b142a063c014803309c6141c0378da313dd01be0b88a03007e0e9c1d2806f15ce00844ed80d1063d03ce50781ed130a02cc4e08a1505963894500818f005200fc01983fd080a0fdc50286b508d2297c0ea861d09022b9c4ed80f3041912064c2896f0db107b64e081ed01f634e450841ed941e07b405c828514090fb60b88df683db0d3c50a8e251402063c0148a0f059607b4273856f007e0e941d3803300ce008406889c107fa0fdc1d182f10626284c50f8e6503e602fc62083ed0d6a11a44b08383067107b601e81ec87db0ff41fb86b508d215a21efc03f0066100c1fb83a505b20d2415180bb063505ee046817b142d0c16019803f00b9) (q (ReplayFast.packedGroup 6 0x267c01f893e8027039c001834d05b200cc63389c5076a00344e383fd080a0e8c04a81e303f218d402e400d81ce000c05f806f006a004c073800306920d341e682f1009e00344be89a3015e36dc27a83d0801b039c1fb800306920d341e6840300260c6c16c80cd0066012c006404f806a039c00182d907ee0d241a683cd0806004c18d81ef019a01bc0198e43028600344be89b9136226841608dbb0316319c4d4400d806a039c00182d907ee0d241a683cd0806004c18d80cd001a0bc40278eaf09e614241a2822508c627b2027c0e9130100d61fb80e700060d241a683cd0806004c18d80cd05b2275c23183448027039c0018349069a01bc3e880350026274c1c989ce802700d40098f8b01ce1f44001834900de013c0288393136e27f46db8e430a0a14fc27c8ea880a301bc07387d1009e12b407c803500263e2c1d38d7900060d2416c8a25136627e401b8a7d1c8603cc29f8a79031e0b0406a404f818a039c00182d9060900d607387d1000601bc01a80bf095900d60098f8b01ce1f44006800306920d341e682f100de00d44e789bf00a2267c043850309f2154c28f8151009e0ccc45583211399021e0738003069a0e8c7548c771399014607380bf000500d6073800d00de00cc01a803f00ce32540688c72806b031407387d1001a000c16c803300ba01bc07c8041008a021c02880e700060d241a683cd05e201bc4f189a1057a117a009c0c5074e35e407387d1001a000c16c806f0066004c05f805d095a01040228035010e034c4f189a113ba277c190822b0c85034e037805181f20144112408780de12b40738003069229dc67d89e4806b01140218035008201bc25680f901ce000c1a483a30a7e021c5128a5313ca08ac6cd8647054e190a043c0e700060d240378393057a28a44f48a3b030e272a02fc2c1196d01462838e988027039c00180c505b200cc009804b80820172009c0e700060d344de806f01ea039c001834d0fa2273c1a489d30726031400683cd05e20b6401980bf00ba01144e682bd09010036073800306920d340378e1900123e2c00689d3025e2722006c0e700060d240378129024e295a004c0e700060d241a683d500dd000e0738009074a000c16d8288800701bc1d183a70006004c0258a81001a06440c7818b148e28e46bc81c700be0612025c0130006039c0048c8319a601bc1d28051031e012c18982a3059e021c11a8e25138628944ee8a21072a034c24e4087874e28f46bc8cf48097000c043806f0026000c028818f03220c340e3804b046a067a0e3ce45038e342c4e1430d9c4a286a0cfc3a3074e06140ee817100be270c4c389dd134e3e3462c8e6e80bf0e9c0ba81c71aaa1d82028c0130006039c0048c8300de392c4ea8e25009601bc0738cf50a5a28ac0ee818d046a292c4f581711cde26e42898ea509fe27fc7c6830d13350036540818f144d000e073800906a2000c4e8806f1cce157c15780e70012320c53a80b719a603544fd800d061a265a006c00300de039c0048c831cce274453a80b70abe009c5408a6f002a148c26c80e7074631dc0068003132e039c0048c8319a60abc03780e70012320c53a80b706a2399c7208dbb01aa279c0a18e78801b01bc07380091906000c53a80b719a60e941a883131cce3904151805b059e0abc06a8da11cf1000e0738009190601bc1f1806f00060e5407380091906334c2af82af01fa0e9402f802709c6014467585070a72067c151805b0a52035473c800d1b422652006ca6d1b7236ec00689e5055a08d466d419f81ce0024641806f072a0bc41898995024a03be0cf808280bf01bc00180e70012320c1a88e408007039c0048c8319a6157c15780ef00de03f400182f106a20c7c02f851b09ce13a4291835d12fe38f40a18a3102a10d7615780fd0a36338427480d506ba1d34092899106be0dc60a1898086bb260c518874c80bf00240738c8319a6157c1d2800305e20d4418f85510546016c15780ef00de03f4186834f011e017c1ae802701aa139c4fb89a309fa3a421aec0fd139a26fc4cf83211d5213f4281857909ce154c1b78371005219cc19b835d094a37722a8c2af00de03f40738c830a52273c01384e8863f039c641806f095a0d3c728400381ce0024641806f07c600240738c8319a603bc2af8003055e01bc07e831f0aa2146c2ad84e319d60f442b78351139915be6418351139e26fc1908145133d156e157806f01fa146c02885530ab515460738c8306a20c4c4e789cd06420d3c4cf431f8012039c6418cd301de157c157806f01fa009c02884e70aa6148c2a8855b062613a46708529067211141e7831e8ab7039c64189950672111c4ce82851315154603784d9824a05621e8c1131cd90abe30e82351c55000e03780fd01ce320c01982af09b214a4199856f0aa614242bc837107a2000c1a889cd004e36dc02889f7006e38ac57389b08007154400a800305560f2c347452980de03f40738c8314da00f41af89e5028627e406a8351139d035608880d489b3039c641806f07c702942568e5100ce3a72157c0fd06de15dc2ad83e3016e02d42568a6d148a0abc0b88a3687c70dbc2bd89a51d1a29b2077c0e7074631dc03780fd01ce00246418e4b07c6266c0778a79016e334c539803d004a33ca1f1ca73007a01bc0738009190629e405b8e4b01fa) (ReplayFast.packedGroup 6 0xc72144cc851e8907be6a58cfd0761061e248864481e7123c66340bb84ce1782048c0f302e207bc04884970176061c1e380e70cd60b040e7c8050cb9061e0b880bb03de024424580f3092e00bc01983c10cca0f2c66685cf058215cc33584a7092a255205dc0e703de024405d82cf07960f1c0e783cb078e03cc6a285bb187220140c340bb859e03cc048849703de05c405d8289100a1854073867b06fe3b6c182c16f0c8102ee02b80591a120f941a382db0176135a16dc02d00662bc461282f718590a2616080e705121882167c1ef012219c416d86951e0a03cc0738699092e0b3a16dc0f301ce1a6424b83cb059f2014160c48b005e00cc2e785cd0ae6136c2538d3506c60df41aa42b3987e0a4662a8804851317442e78d010ae6122c01780331ab2129c1b18359092a1932048c1710cd203cc0488289065219da144c0f302e207bc04880e70512342430f86b70cd20dfc69a85c30a66159c20a864b02de09943008c4700fe3e22144c66900ae00c401980590ac60f941a384d7065e335c61641ff82de2b320f7c6a30d2207bc0b8866303fe039c35241ff891235142e0857318661a0a0f7c3c70d4607fc35083cf03dd07fe34886a302e2198c0ff8d030d4907fe6a285bb187203cc66681ef87821a720e7c3c10d55067e21c8dfc830f0f0433a417180b200bc019838706e60d52079c02f0062016435e80f30d66061c0b8866d0d4e0f94245819f038e1b0c32784d716aa2f64115892f1a29071e0178033092a0e341ad417181ce05c20cfc6bd09320f04356418780ae01641e986a882e303cc35e86c309121acc0b88f450b8615f420786a71dee19fa0b8c37f0d3503ce220816d01e619b41c3876918a503ce07380f30d85039e0178033092a039a079cc2f0d7a1a6c6a285c30ace19fc65f860881df05bc76840e787120d6a06fc40d097903665998f0916d503560d6827281a72a5459481131639030603080a713ea3e3205fc39f194614bc0dd40bb84e2066c2138e608147010c01f840707fe07fa046c2cf0521021e01280371c7101e60568eaa80df03d471a406799da053a028c709090e1c5438c870b093e1c341b38c991009013e001829708fa0d6a026c003052e14aa024ce710005003602680a5000602bc054800d009239444be804102e2266c4c482b313220a3c1da804f130205144c180d700a2019c1568db51c5d019e159899100060a5c201835f132e0b741a58e8a80a30124057804f1302013472880a912fa00340b889890082266c1598991076a0144001828f007e02944bf806706be265c16e805c80cf3a8c2cd405180060e8c018869d0752261a027c049015e02a40a3897c809301242568147009200341f684ac809302a4024800d050a26ea024c04908fa3b140018297007e383c1ad404980ce100c72c837a80830b7c0f74013851e0aa2006c0b5016e34ec4538a4500ce003472c8a48801b229c69d803f06fa00260018297080611f44b0835a8007039c037800d0006229c3e88048800701bc00980f901ce000c1a4834d00f2002470c814e8013013c037801301ce000c1a482d90fa2028c71180df0a7e023401e8db70a1600241c980868013039c001806f0fa2028c06f808d0012014427d8349009e0b64711853f008200cc53b8ea9017626da051c0e70fa2013c037801301f2009c0068003069202fc28580c114ee29244f480391c8614fc15e8cb70322028c54240c181ce1f4405f850b009e01bc00183490726279401c8e430a7e021e037801301f2009c07380a314f2021c02f40bf809e004c03780bf02520e4c11289e4817f013c037801301f2009c00680e700060d2453b8a4913d200e4721853f057a25b41d3818d02e628a203cc04f00de004c07c8027001a039c0018349069a0e9c290852500a2386400481290fa2037c53b89e90072390c29f82bd196e05cc514818d149101460738003002601bc2838db7009e0d241a683cd05e2014411280790fa2023406f89e5072627a2046c04f01ce000c1a4806f13f20e4c4fe407986e2260a027c06f002603e4013800d01ce000c1a4834d079a0bc402787d1114e386403c855f011a14842918051131614544c8408d80de039c001834d0692013c3e88e19001a229c00980f902b101e603780e700060d341a4804f0fa2386400688a7002603e41e682f1129a266c74c805199d6141c077404f87fa0fdc006808d08d20124073800306920d341e684030636013c043815f0026039c001834900de2a140288129007a0af403c4087801a000c07383fd080a0e8c1d38a3d07be07ec0c2407980de004c07c80d5139627fc06f89ea80a3000c7218a72809f000c1fe83f7001a023423480e706920d3403781cf0ec229e2024c00d00de02dc05a8a448027039c1d18c7700de039c001834d07ee0d241e68403139a004c18d80490012037c4de80f505e200344e380b5139e0af44e98393009e0ce42a9852702ad0126073800306920d341e682f100de00344e380b5139a004c4e782bd13a60e4c02783390aa6149c024404f801a039c001834d138e0e8c222844707ba2752009c0e700060d3400989d501ce000c1a68349079a01e416c89d708ba0d1201ac4f11d5d004e0738003069a1f444bf806f0692386400689c7016a0f3417882d90066036400989c5018213bc4cf401381ce000c1a680330026))))) (q (q (q (ReplayFast.packedGroup 6 0x1244206869b068a0cb4016866d05ca331c2e1857d089a02ec32d819909c21aa2016c0e700461b0c20680910c7610cc016803100660c5c1be8f450b8615f42268201040a188c21481b88177008c048863b04020814311802d006202ea0e3c1c7041609ac0a0825501ce008c02b805903be1b0c3118609032a1aa40b781cf0cda3d2c29a8c468417008c35381df0282071c07380230cb609cc0cc821f01ce008c36184130926095401680310846086430481d5041612fc2e185bb0b8a159c2a284df048e008c199866d0d363d5c33f420b81ce008c361837d070a1da433641df8046024431d41c78282008c01680310b22188c01986090d4e05bc76888510cd90506011864e817f04940888aa2805f102c79e402381ce008c32681c7028202fc04880570062077c310821d178e00bc47c8bc483bf008c35b81c7017e1abc12681de805f00b40188ac1005e2ce401182811a0e2e0a0e3c023017e1abc0ef8201040a188477a825504d6082a0a0c023017e1abc0ef8141040208aa0a0c0230d6e0b6c0a08621038e19320a0c0230d6e3bd414c814085b7008c05f86af03be024402b821d049b1a940118dd304ea213c32c422b840a188477a825504d61934105c6590582127c344414184d6196205fc023041602fc32681c7017e008c0a086b70c0e00bc016803100b208ac14086990d120d9c1b98b3b159204945c3422b817e008c303820b005e00b40188b3d159a01fc099866b070e2f5a0a0c0bf004619341058141038f05bc3524141804602fc0a086b70062016434c868906ce0dcc5e54141817e082c01188f8817f02fc10581df005a13540a081c703662b6c136824d02de08ac32a424d83be00b431e822b84ea2b8a0e3c20b017e13540a081df00622f3413681c70c7a09d45e841c780622f3413681c7005a00c4566802f167a04cc08c8bd706ee2dba0e3c1df0bd23cbc3004141805a00c469040bf841602fc126825704c617a410580bf049a098c12a81c703be00b401884d518763b8416d822b178e2b341418b8901f231bc28f850d1cde2d5c11a8bc303d2050457f42db805e00b40188b3d036e2a72126c0bf04aa071c660847f05b618f412a824c85b702fc105805700b209742f341c7804602fc47c820a817f008c0e380bf0d490b0610f8d92817f008c0e3864d03be082c0ca843b096200c420b816f037602fc298855907620b0413e8279178d0b06171802d006200cc5e68bc51586118c22c82f3063219aa0e3c46f03be09b40e386450caa087c19c8d92838f12c40ef843b0416065413684d5005a00c40198417038e0b6c160816f017e2b341798bd28583077c0ca843b0bca18f41608ef285b7077c0ca843b0c7e19440dd82c184ea133c297420b8046082c237802d00621644310420b8046082c31086b7004600b401882990b1a196214cc49704aa077c0118d93043e1932105c27104aa077c307826d0c22087c6c984970c3d077e048802301ce18e20dfc25b030d06e67818318830f09d418f40bb84d60742011c0230372061c2dd8c390176223c32f40bb870e02ea0c3c0bb06fa008c7a28d35030d06e60dc81bf0b86351407986a2837f015c02c8023088a0bc41a3802d03720cbc25a84d715d600cc61082f300622f5453d842f01760df40df840d096202442be857f089211341d486a30c66077c70341bf865e103404885d10b9a15f426d844d01e612f410082551dea18cc1028618837302ec1be81b90b9a136c69a869083731a0424f8cb1004505c62448f450b76039661c8f388177008c22284b500ae016405d82f1068e135c1f282db02e203942e4417186fe0cbc61540bb81761984017803306aa0d8c0118669092e198c7bc865c81cb0f4c67140bb80ae01640118445006600b41a283168047008c3248491012218dc21d81710d2e0c346634023858205c404880bb0c4a18343198c4f02de170c68083b11ab20a64048860d0c4a313c2e185330ace09942eb8419005e00b401180310bc601fc1c28c47152206e41f880e503220c0c3178331041502ee16081bf0c32183c05d8d150b7630e430b8d230c2906fe1898171083206fc3228265060a0ce624f8682860b10ec6fe41bf80ae016446c8195087605c4258805700b234541f485c31a0206fc03f82f30762179a0dfcd150b8614cc0b88195087612c41f482e508320c140df42c1805a00c416082550b210b06189833908760b040b884191a5e125c24f868686730b040b880910c4a12442118419005a00c42c6821919ce189c0ea821f0326178c1c28cd08583108c0b88419012200b401882c104ea189412d821f1b9e08642e185bb0b8a07542b3854509be064c2f182470c5e3d5c31542c1812200b401882c10b1a189a160c339073e108c20c84b1005a00c41a4821919ce075468a81930b763ca43294171812200b4018817105820ccc314863f0c260d6c13a835886b7198c20980910c5200b40188ecf06b316343284349805a00c42c64339812200b4018863304ea163432a4333870e3d1a160c1710cce192430d86a108260e7c160431f833211c20e7c03310a105c618f8c4f0b7630e40b881cf0cd10c7e20d809100ae0164312864b087623647594313891e061a186c5bb0d0a30e464842cf84ea355a160c0910c6e10ec258802d0066213c2148657033209d46ab825b193e15241be857f05c6) (ReplayFast.packedGroup 6 0x46459084e116d1046608c84e102262a6208cc119165d0c5e16e83168b3b04d42bb811d16c9165e088812716e902fe05f8b628b2736bc1a683168b1f169406c8117025a2a322c6c125155916266078b7f047e30722c1c5630ade04de55b8137172d16062b784bf173d158e2b78563173513de089811715d1072e02a83728263072c56f40d9826203620dccbbb169e04445bd41a58372069427b8be88af72d040888b708aef04a40978117163915be2b7857715ae044c5b9456f822a04bc2b7452d825e04b456a431d8a5a0c740968129152502fe2bd80bf02262a4a270c111024a2aa218ecad1024a2cfa18ac3f708060c52173c3f708060c7214ac2e709c20a522bfcbb7180e04ac574437182120dc227bc1e917b913c608d8b6a8263169459181131535034e27b80d309e204c458c457b817e2c6a2bcc96f130a28c44bf8111130515de0968117154915be0958aaa8ac72aec08f8b6a8abf1bec3a9825b0e1915763b7871504b61c022adcab702662eda0dcc1b9034915660f081e515e9154654c812d169914b65c9852d164d0226044808b1d6107661fb840503b1153e7b088f31ec20cac45f45438a86153c56c812f15d9153e095812d181d150e55e8b9d026e2efa2a0c5410a86049c0978b508a87303c0948b448a832e7459a8135177d14fe1fc8d4283af0fd40eb45398a8214e429f8a8f026e2cca2a0c5410256049c0978a9a8a833bc4094812d152914fe09a8cad157514e65598cad165114d61e983cf119514c6222853088b3111422a8459065a1c6a298c7570b39046608c8ab68a5f10a418d452d82662ac21d0c39f07422572295c48b1bb237ca293c4911f4d142e28585268a530f4c3e7450b816a142a293c50b017202c455b452592ee297c1f84523800607444c58a3f149606dc50d452198ea08ea04cc0650131146e01580b7058633ca1f1c2c307c514565b88ad305b62fb2285c50b015e02dc567450b956202cc5c742eb8a160bac5fb450b872a0e445f9450985c20dca283c39317e9141668a848f1b11117e22287e908be1faa1e4c3d307921f3a225c1b30895026604c84f91a09017e01e805e844b35b4112450385a60dca0a7c063051e0f8a009c3211d5237040094097829e33bc04b44f781a604ac2a144f58ad20cbc19688ae89e3046c08f8a8e81a7343c06944ef8226044454e44e981ee360a17cc4e905f22bbc17a8ae485f30bdc17c8c2289d3308457582fb1855139e584832117dd0016161800489c30a7c01044d98872106412f81970b7212f423b800b0b85133e7d18020852b0a5401044bf978204dc55f4447888e201201fc41b0ea1008e01f8022895b058c0ba44a5859207b2155c3211d523704155449d808a0b545d6429185223d5224ccb1f16ce0494553448180fe2b2c56382f515890f9607583e488e30e242cb83f906f5113e197844e88df04640898b2a88930f1c6f2404380860172198c3310891117e401832b0fdd116619783290e6911563a7871f06561cba227c32b0f4506de0db844b87520fc2048c0911ab6221a048c09110be0cb442e4449979206cc56a41ab803e06aa223c5d309be318a20bc32f1ae5105612c82c087e31e9436a83f10f1e10543e482610f8e12243e587b9070635bc40244158f8e1e0c3dc87cb092e0fc43c786d504b21234160877710c21f1420b87a5100a173c2b98c330f610fc63e383f118ca1f221f8c7cb082a0fc2122c19904ea091220bc3c7079e0f043e1439b8736160c25e44158b9a136c244810b18fa30ec65a82551f050fc63d88d230f490fb6131879687d33bb42e842898512223a1f2cf5f06ad070e06381c300d63ab2120c25b04810f36218832d07990f8e74382f70a9d0f7e06b810287ab0b4475e43d184e237ba1e6c3971e1611220adc15b00b90ede102844a803b03ac00e817485ff12442a040278922009a012c02500560bfa1d7c02500560b94207832b06010e9e2d785931a45009e014802704b63cd217fc32f05fd0e9622a844f0811008e011893e86e3008c6cc435d804616021adc0231c210d660118e128693008c2df4347804633a210dc02304350ce60118c9685cf008c1734333804630da010c02300410176011805c866306d40d88ac6863f123c622431380460b7466a406f81ae01ba186c4af07d10c1624583b6821b105c2c7407580ea04320e3c32b038d01e601b80788427084c44c40138576004a17ec0a91d050bce0538f8c82a7066c7734083891a054a019c48d075d002e2588eee800303dc0004007881e0bf2002c2f7000e13cc0418005001600ca16dc2f703c5090626d8c49043e373c1f58240820b008c0828cca85532de417b8aaa853b03f425541a7808600fc14281f4821b008c0d3810c8533051465d424d804624a2116c0a909ed08ae27f855d0132002c154421d851e0aec14e41cd9d96023c0e6806a84170b744d641e3815e0f420efc40b09360d9c2d141cf89360d9c6f941c785ca10c419141b983ca078c5f141a5960e2c0c0f08b0e828305044ab83810ee505061bf83850ea9039e0b784930b8214f411640bb858a0a6a02bc11300ad0246197832b10d501660d281f68097008c0254057804a02bc74a403380560bdc1618d2480632bdc0f48b8a805b103c0f281e712d63ca42cf40238282071c07380230122015c02c863b0d861acc33f8433095e)) (q (ReplayFast.packedGroup 6 0xa2c0d58e0884371e143c88263103107be1758d7d03de2e3a109c40d08221b72106c2e9067d07e667b881d04c2216a0f7c38f172105de0638da080a3014429f838f07222e820b4c4ad03f105961b68369126d04de107819b1e260742000c6110001033e62186e080ef33dc38240518a7e30541c98ba2800313240b280cf05d210846288851053e0a8409b85c700ee05144ac8dfb014a050c307835d1a52180c000822316be08bc1ab8db1047605e40c0805104c205a2028c0511d1e157412f85710dad000626482230c1e17ec5af8177045e18641ab8db1090e08ec0bc816703020a8c1d28541000214fc2ee82750c3e0d9c43f4001826a04bc5968b31162e2bcc634800082d3099c0a7c2690ef504de067816510a20a8414f8c5105d2041c0a1835d04360a2c22b816902ce03ac6d8823a819f059409b85fb019e0a140a7419d891a12a20a7c37b07fe0fe423482ed080e01b4264861506a60d54243819d042607dc24e8bad02f20f6c10681ef067a158c29f822f029e01442ef823f072a2df2106c6170546160c2b1856f071e08342f2419d86f60fe41ff82ed0c2a0d4c23483c700da13241a081ef067a158c29f8e8f00a208fc1d682a903390d0622984870bca186c3108f4f0951033e09b85fb02ca0a1406741a384be099437940cf820e04240368145019e13241a084411c0a31fc0fa8469034632cc65e84ce86830d040f7833d0a7e2d7c11783570a72014413a86c686830514067834108a70cf429f8619045e09d42c843418bca188430e83e500b907be29085e4826f04dc10a81ef08c2114c22d8463068206ae16b8eb8826f0c9c0b2806d099206ac1bd82e3080e0ffc2cd8c9d08ba04dc0fb8ebd07aa05e416b835306aa11ec24380e31a5a150c309856300a2177c3b385888c270e0c290837f00a21b3439387210dea1c8c10f80828a87185c30982a30ac60e042a188d711bd166e0d581ef86f60bbc75f82ed1c3e0d54701814883570c9c0b2806d09920de40a281ab193a115c0fa819302f207ba2c8c87f113e0d9c2cd41ef9d7234a414b80ff16be0d5c29c83c5090e01442c885df0dbe185c3af81ef0e09177e1518f69096e16ec2e28c3909be33341cb876306ce1d022c8c5df0b220a8c7b4837f060e087c37a42a38eba0a8c3b745918a423a3c2ae82a38ae21d920d5c37902123ae414582d7054606ac22b453f9836305c1ca8ba489a31224268452186fe067440882650f15067612d825f0ef9059621182190a7e31440a1859106ba06745af81d31b6205942904591853e3ae229fc21903860dec0878143028a0a2c3118591067a0864264853f16be0d541ab8db1052e11fc3138ec9078e0eb4747826104ce205a313c5211d8114fe264853f19ee216a29fc21909923d3c5af861906ae06942438c751d823b241e384a90aba227c12c88568953125c3ef84a88387108c1ff82ed1b5a14fc0e18ec91bd20d54312cda501d5188e2c885e50c460e0c1bf870704b61bd2311c4c90c42043c264837b0b2218745af83568c3b121c5af861b0c3a187a310c14111c5187e7a784971932133230ec391071e0d9c59781350e8d186e2ae838111bd164622b819d1b1e05cc2c846198dde1f843f3461792f624e44b48973122e0d9c18246159bd2387c2344613920624946f3895a8c23042c19c460f8bca0cf2306c55b12a117ee2fd890c8c131cf4397874b093e10e4303c4131bf9180e0d188928c031e641c286d28bff1d2c1c288be8bfb1064759433d98162e6c1ca8c0686770cf419d805c841b2ed455c820d172117962f28391072630122fdc8c5177a0e3c5dd45e9833a102204cc0a9013117965cc838f172d178e3a9871f0df61c343aa86e70bc310640df45df82821caa22bc45108ad17764058275113d1766464807f0f81131620f84c48baf2374194891088130c6c22884088a93000c17d82f5132908c62a3853d046215221d8c5cf0a7a1744118cd0102de0ec47c3823088af115c20445b792ae21242db87c08b93106c2d145bf886a10e476983c511e916e6445878d1e4a21aa282c9570a0a250a170c2e105ba11a22dbc4890836087c2d1c197060d02c62d18b9301622aea2d1c0b5015e2b420a7cbab176e2aec5d78b6b029e2eca2cec2e105ba11b218bc2d9062d166e43382b310e9163e1c18d4889e313c45c640b38166201a179ceaf1b3a0bca2adc55b040e0cb4459457f881a323406f4577874611142988f368ab70cbc10342bb857a0aaa156c28f05760ab2115c59b0456144a2a5c0d71c5d02ce4ab888b108e152c4a4400581660012282c4130a090ede20883b68a6b10347bb452d8922226a280c19b1e4510b62168888840f23f419588c8813b02ac04e8501040d13c655a81b317090f7e03283de826f3cb41bd41338a6a168a093c3f507f607da091c133024e048c59981151645048e2bb81231631049e099859d024e13c2099c133165215dc5a141338b3a2e6c0888b72823b15fc296813681b303642c7811d153e04cc58c411d824204745474125824a156c5974551893e0b02092c551024a04a4574444d9b961132205c40b08220fc22d8c7550dce1d4c38681bf0df5093e6308d33049d16964a38bc115de044c5c045a39cae233a2bdc57b172916364458259108d02e605680b9161113be48e8b5287930f241f844e198f213bc2c68b248233) (q (ReplayFast.packedGroup 6 0x17042dd85731872129c1658805066d03662ce8372803b0d8c1c5801d0eaa1d3c7c7874a81130d041388eb4803b022400e80ef01b209b462d40d981de0074044849503fa09ec1a5838d01b23584049826d01a5036606c84c3049d03be085801d8112007412a82370112007412a8def03fa09ec6d080ef03872d7c29c40ef8712022200ec0ef011207f41c5827b06c611c41c482371976257c665837b04e20b8c0ce822f01b2125c47b8069069a380c00e85d1029215ac04a81c311861eec6b1848083873e3c2a7832511e503be0fe808912be0e241c5827b1f263ad420e80ff16be0494048860d01de20b424b8197043e090a044c38b01121d543a78753085e10340e18eb3021604ba0e1c14101121d3c3a9840d0eaa10bc0dcceb3071504be630809c820b164c27740898112072c13d838b03fa135c0858cbb12be04141be834b03723c543068489025e125c25b85bb187201a2082c1050385022626b827b0852022412a8d4d03ed022626b81fd04f60aac22a81fd12be135c1c5827b02120de404484ef069a0be475888c31192231c20681f2811307f46d08eb51a720222155c1fd12be135c1c5827b06ee0d2c1c382ab03723c54097844f03e60eb2227c34f0262052411a81f4885305041aa81fd12be135c13d844f085211540fe895f03960de42298b5f09dd114e6d08eb501120b6402e442986ee0d2c1c381b91e2a024409782750851113e0fe895f09ae0e2c13d844f08a6307a22acccb0385114e5d4811702522ddc5af8b4a8387070c2d2444f86fa0ddc1a5838703723c5409784d10853081c4a8422f92a232ec11788450ab6176455484f7156d0ffe2ad8845176e2de40898ae8875b2544422855b023108fe5a38b9f02222dd206cc0d90986034a06fc5d10b9a14cc26d80df129e231c4238f4d0f7d037e06f823f1185037e29380df070a208a1aac803100e0d543fb42b985723d4a0bbcadb02ee30421aac8090fde3cfc6eb431f893211bc55a8111152d0ae66258244856f037418f8d27107d0aae5ba8b9f0b2e045c5a3834b1821081e0488207030e117a151c91b12a2371c443880310861284160427b8a1236bc1b982d905a60ae413d813b187604fc143838b08e20a1c141846d02822dd46008c0918262c346018e33051e0aaa149c50902b108fe7a5884284770fe41ff8464846f0e241514217928a0e2a0f9c8f71d65070e1bd819d87f20ffc1748eea82d3018c0328a8a82b30fe41ff846882af38040b441379a520a4c744412f881a353a091c3fb080211a207dc04d0001027604e8217025d000600082a3047e0002068c0eb195501a647b84cc8003000403480d1024630ec1d28b7318162e6c07e80fb03e6158c56b80af00c6056428f851916e6051c08180d716b503ee07d81488247034409b40fb9c0605040918b4316e6302c5cd8b0b17fa1d5438680fb04ea08b2068c145038601a40008611074a2e6c60580fd161602a40ab851f0a1a050c5ad80ed1cde03440ce4217813a099c134878083ef07dc13482610f1907de3df825d1115070e0a280690002050c42781070282302c5cd8b5b161603f405481570a3e1434737819d81d62d0a0a0c55f0b1a04d62af826104ce2052077c799089e1eea06ec41317e101c6559812116c901a60e180690672000465d822f00ea01c442284d70b020e9422a8c0880e300041c5822f0672050424b837b05de0ffc20383f9045e32ec70183a5029201c410a8edd03ee0adc11b8e0101d616fc06e8487026a03bc6ff860080e33afc03883ad1da6067423441c380d204de000833906f632ec1fc840705de37840e1813709ae083c0e485810bc5070e10c81c283a3222c46388071eca25020cec3c7033905de0968b9e81df1efc42388c701de2502034c61100d104d63a987550df612443044069826a01a40008b5f028314e41aa87530eaa1b4c694838b074a106c2df8eb2826f135c1454135909e0de40348001026a083c10c8217026e10a47a1852e826f03fc09b85ff082616c41c2885f11921fac1308186826f1d4c445884712ae201c12c8c5e826b075c09a8145026d04d60e8816b00022d7c29c870d0ea61d5437d86e704ea3d22045c49b124101d60a088c880d301a403a808a825f1bec13286d2813b1efc3a98263108d01d67718eb9053e01d4626408b80d200041d28b5f02863b1c77180ff1d7236c41ab829f071611fc1ae828b09ae180c11d83ad02ce314c215808b0b6e2232045c4970b72133462f85cd0eea3c844034069909e05141bc800102860274045806901120a8402e406980d23a9c75c409d82ee368402d821716be3ae41458db106ae34fc14b8d2909ae0e2c23f8487003e3224211862702e6178c23483c7013a141476984a8813b04bc09a8af3013a2c5c596835f11c90eb61d28847102a21243c087dd0836061a1d2c3ad074a099467c43ad908e205412f8780874b1efc12b888a868337bc7c0809285d7031c1758eca813b2e445cc809d17450cf67c783f0813b2bec5c381e5031a06c404e41e183ca0784580424984922c52175cd331b550aa62318e0884932c4c1ca8afc835709d4124400183560004151cf7306f508be65d806c841b1c5c38182570db900061068001045d08360d58001041a0dea0d5c1ab047f2d7c65541ab800206ac117c4d70bf5088e25f812b025e2bba0d5c00109ae) (ReplayFast.packedGroup 6 0x1efc3c086011a91023e65a8c9281070bbc176808280eb000463280748107028c010407580ea125c1c540758002007404e810b11ee32ec664835501be133200ec84f00030004446801d071221e424f8495098a0e2c4438f390ba2173c68085731ec6220a000c00110c20072038c215195e0f140c183d503e900fe1388f80800300740008f930f8209741c4801b092a0d5c071838b1092087c03a894b0106250a000c01d1f263cc400e8f930712006c24a835706a634a41c58e03000209d401f808f00e211c410b83dd194e3b8c6138b6115e230c41af8238811f200c40087f70fde0f3c1d3403f91ee006c1a98297000634a41e284a310061dd431887f70fde00fc691833f00da1fac22f85d100fe264c79d4001803a0004045cdef04fa329a000c01d07123e4c036801b011e000403884710276085c1ee8c1d15c204b45d34071892a0e241a982970006069c05983f9098201c2000c389003612541ab800116be11c2000c8f7092a0e241a9829700060e2c0458c87054617446808ddb01660fe42608da70d260002059c27d1be1023e24a838900eb0d4c14b800306ae128c5dc848480e3369c000403f99760e1c69e8371090900760a08071007e222c00e88150922223443c849f071601d43888435011d01c601f888b02822054248888d0fca10ec038408f90f2220c24f860680e321e424f888b1bfa104c441403f807e247c0478957071602cc4a4807107962502059c847091a255c48f849f11f620146bd8ede811f255c0a0880704ea127c6b585cd1892174412280ff197623ec46382e503a100fe01f808f12960e2c1308943124234542e185951f3a23f2047c01d007e0e2c244808b04c2023c03a8808811f00fc424821f12860664130839f08260c1c07f8cbb11fa2254464403f803a00fc059808e81a70a9c1dd40b38826106c06e83f101270a64644408f803a098401f838b011601d41c58489097216ec61c8093011e333442040938b7630e4666893a811f122425c85c30b2a340404789191e3a3c7c3d781791eb5023e24484b90b7630e46918ccd11e901d624481831eb601d42e085731dbd01d668a84b908360fc201fc2610716022c244803f04ea1fdc03a84130ffd01d625c85bb1872348c3f7403f8716122413083e7043e09843ee81870582104c41f401d871600fc446895712a212242068261097217042b9801d1dfe252a00ec03f12ae22341308951003a255c1c58489081a12e42e188fd086221242be8d01011e250a00ec03f12ae2234130838b0912254420684d7101210cc0cc801d01fe32ec42288fd040e01d44648a7b18e100fe1c5808b007e024c4a788871b8e122413084351bfa104c49e40938716022c049888b0282103424480b1885e37f2049c03f071602c448f8949079e01c201fc38b0126246c4a7888704c200fc47b8f191e823aca049c38b0166222c0a0809281670e2c05881410116211c24682c1100e0f041e3888481630e2c1308093881a10bc759408f8782333c1e3819b149901c61d388fa807f254444388030aa2210a00ec40d030e3cac183401b803a218400d803f07161d4c3aa807119761cbc38f84390bf901c60978140807f0e2c00d875309121d5408581410c11006e01f801d03fa072c13d80b10036086411b8cbb0126034c1a585630ade0ce40fb8070803702c413d803f003a32ec0fe858b0166034c00e81fd0126108c04781a103a6006c0b940b1807e32ec058813103fa162c00e827b04fe13841a5850904760dea058c0b1007e007408283fb192504160848401192502c600e80b110c209ca059c34b0165022e24b808a81df0dcc28482dd02b2346201fc01d10c2042c01f40b184e209ac01f801d043202c46d780b385260dea058c03f19760d2c1be8255003a086401f81fd071609ec1b1858b01620c7c059892112ae126c24480d99aca02fe6a385c08167125c059843b04ea222c42f8489083237f2059c50b069602fc08c837d035a11141b182090a76154c059834b0af2201c1ba810e8167125c2228489056e17042dd85731872129c1e382cb1d920cdc2208d230fed02c60fe858b04aa007410c842307160d3c0e28c7f06e614241708f7b085602cc24480dd1d66223446488fd10120e8444a403f81b207f40588eb506ee09ec08280d903fa02c475a8377003a09ec2778daf069a0be41b988c910be231c3cc859d007e08543f540d983fa02c475a837704f609f40e140b1803a086406c801d04320ddc07f838b016204dc76a814101de255c44688491012250c244821f0332104c18340ef83fa368400e80ff03962d7c0278219071603bc2008f6700b904de21181d702130b841b940b186ee03fc00e81cb071609545af804f016204240f98957111a21244a18489043e104c18381991e1e2022084c04f062e04dc211810702120ba42f4829483e70954058837716be013c07f801d07160714077cf0f18a63b4c21f80b31d66104c3ff8c5f110502c65af801d043206b41bb80ff088a07f41c5827b1b420c742de80ef12ae223403a88c9109212240588419043e0c1c0cc8277041214dc2a640ef803a08641c5849701de222c42f886b091210640cf40ef96be0ddc13d81fd1b4200742c581250a1616f418e81ad088a0e2c1b18275041214ec2a980ef100e11040a28d5281df12240778d651a2a17fa077c497088a)))) (q (q (ReplayFast.packedGroup 6 0x3d6c28080a105da05ac0b0835d00420bfc07180f101c101a6133843d03320c34493402d91e224dc00ec01d1265009e6e6800103ae163c2dd8c390b86159c01388051172213c65f87b2804f00040eb858f0b7630e42e1853304ce23b44528497109e13343d083ef188e05bc473401d9df2249a00dc00100d2127c013802d0036348c2e78573016603542e88595093e227c00e86b9197625941ac87bd0fae3c3c62b88970ad102ce69185cf0ae617442b58567093e02cc06ac48d007902ce21c849f113e007446f8415197e2d2401287d7012a32242b4401b893e000433e88751226087c12c801b0166243c10a810d1162108417480d506fa0dec1ac80a31b4e180c139835d01de03ea06ac0b3121e110410a836701aa0f1c1e0846912160c9c1a18ccc821b0e0406a83c70782242c1e5890281ab0d9c2468259043e127c61985ad0b5616d46248c3909be3334266839912160fbc78c824712061eac088810c805b0004034802701aa00b46e68d230ba6137c2e785730ba2159c0b2848d06ce30cc1e3810b18fa30ec1fd8401196a0df41cb83270245059646f884f197e1f5a016c4d71b9a00b41b3814d11b60a440858c7d06fa32d20a6c381056500b619f8d230ba215ac21c84b10ad213d446f8a7b183200940168b4881ab000448983671b9a00044588381109e06a408582270f5601fc481817503fe1eac03f890302ea05bc7688acb15922a84140834b155e044454840b386ce3e3c4814069804e25ec0b6800100d203540fc88a3043e02cc1c088e31976185c07f843f18a6064c12385470ae60592059c97b01aa07e448b88a300020d9c0a683c70166238c210861702ca16d426f8397064e07120b2c00106ce123424d84aa81670d9c194809f072e1f6c2c2856b0b2a16a44b9843f0166128c40783bf087a37d20a6c21f06ce12340b68c330b6616b42da85951892137c2d7839712e60ca421f88e318a632ec0c98efa81ab000406a837d07023e6c47140d58002245c1b3884f02161f6c04f8cbb11c5027e1948565197d01a60008027122e25ec4bc81df12d1009e00083830922009c24f82890b1e17042dd85731872348c66684cd087601a401e867912121fcc10a83c103060f6c0fa809f00b901a62b4890703861fc2013c0010b1e17042b98027029a0354248806902c9071617483871ef60c6a0b2c58f0b8a137c2dd85450b8615ac2b3816d04ce228410f81651e36091c406819307de08544498c7f11c202545a4416581fe32ec47084191ead0536000802701aa163c2e085c509be15cc2e1856709220e0c427810b029a0d9c6198397078e0c9c63e8c3b07f61004091c12304fe11920a6c7d9197632fc47040d584ce12441c1891509360d9c06c4027892200042c785c10ae6009c2b48069893600f61b384aa804f00041c1849104ce163c2e185670afa17042b985c509be01a40e284d7007a071c29e80270862103419685351f323d741cd857f059a059435f814b029a08040c884e501aa0a2a0e3c58f0b76087c2e284df0a8a099c1c18f1b01fe071c2b483671976175c1cb41c784ce0e0c206832d0a5a0e6a01ec58f0b8215cc01e41c59142227443b83671f3101a61c1803d038a10c419685351f32071c7ae857f059a0d8c0b2880d0d7e1aec360819100d231ec1a488e0838b213c0858cbb0389071e21e832d1eba15fc102884f0fb100f648a8911039e2412012c88f0ba6137c2e8857d0ad6159c21c8381004a379400381c7169225ac61f8cbf058e00f40c880ab06d213920ebc8f10216213c3db8491070617542e18567197e32ec45e41d18b86159c65f41c58faa32fc46e41c387820f1c619414f84c2053a0decf7f07d906e643e82cf0ff1069e43e8935117217843fc4159892a3e5200ec01d113d04de0ac813681bf068406f881a8343098c12c82670f2905563c4815510b1056613382690efd055624485d4826f20ec13187b4826b110c0fd412f89de2d7c2d24119882208140ca81bc820b2e7c56d811316e9037e12c825d0f0d037624484a68167066c1088f5b1b7e05e421b8972816320146428d648107125c6b5407d84ea0ae2034c40d070a0b94195896b191e0c0c03e84e4803b215c20a880a8037245c6c987f48003006c632800110c2006a000c0010e1a1bec10f801b0eaa1cf424f838b091a12547c983890da601a412b83b10e95006e00087530df6006c041812f18c21b4c20d84910eaa1cf424f801c8107006c65d80010eaa1cf43a986fb026a124424f871f083200760cf872e8037042c07f80010ea61bec248870d026a087c00d85c90da5006e00087530df61c3409a801d0bea006c04186e701470d6478740838eaa154439e401b80021d4c3a7840d0035007608580010ea61c7c20c80ff0df612442fa870d026a087c0838359003a168c369401d80021d4c38f84190036178c0878f5b02fe020a00dc0010eaa1cf43a986fb026a124424f80b10e9d000600d8dcd0001006e0008c650036007400089570f82232425788fd1092042c0518cc91011028e172843d1dae250a03ac49507120d4a00dc0750002326c000810b109e04bc00d891f0f5e239420d84390371006e085801b1976127c085812f109e037466481550ba2173426d80b301450376085837d06f6101c129822901d6161a059c4b10716359447d88c7100e0b947c889408147) (ReplayFast.packedGroup 6 0xff41fb812588ce38ea091c9670091039e07388d51435026e1fe83f70135047e20283f703aa21341f8411d800628741d48a588237000c52d8a89133a06dc516411994aa1d6208ac1b1036a261a071c40507ee0754001829701c50446500897708d60fc2087c1d90da60e94448410d80060a5c20183f706321c7c1d28c3c8213000c4c68a1d08962962082ce7f130903be37580ee81e3000c16182c514e9036e001829701b60d2c18a8e0c80270d7c00940ef942203dc4ed40e7831a062450c403f9cc600fc4c2811f13dd01ee03d84ca81c729544ba83f081c30ff41fb810881bf0ff41fb895281b3088c0bb40a3982230341c78c08814308fc05180a1166d03461878e14817f10842e340b181620412035ce630a49006600c80eb00d502ce24b8deb0955017e0c5805e816302c47a88b6c816304540958aac8147165c08d8b6c81430454592409181222fd204fcb41172a04a45fd409197de2c245f6801316e1023e56e8be703662f3a044c45105d501ae024806a80ff100c0ce407b884e1094771406981be06840a7403f9cc6281a013c395094900962208ee48043105c447401b807e0004010801b0112009401388a5065e23aa012c01b01120cfc7c9838900da00941c484710276023a013c32d116d009600d8089067e0e247c9806d00d1008600d8861004a0004010801b004e3e4c1c4808900da0cfc412806984fa0e2411b813b0239009601f801b004e3194012402780360e247c9808900f5009600d83891f26000401f808900da0cfc01080690ad213d401288e10fb20e0401340258862127c26685d10ace009443287930702323a012c49f0862133412c82c1004a1e743de88ce80d3006c1c48f93000200fc044806d067e00841b38069037a01fc1c08329013e301c3ea828107fe023e5af812480ff23740ef88d080d3123424d800106ce006c01f80891f26008421c84cd029a01a42e885cf0ba6218c29985950ae6137c7ac84a70e220f1c03f40898712125465d810707ca02240fe80d0811332ec2128389068a02242e3407f81221e2c431839d072e098c1e0812d02321f8a034c49b00020d9c0108439099a1734624801b07123e4c24a803f04b2087c160806900fe087c12c814d091a023c05083b105222332050c21f04b21734624814d091a023c0cb83b1048e233408b8eb6811f0cf43cd407f9f2637bc65d827f01fe0a641238193032e04d41f88f8f0ef101a624d8259043e12341b38439099a173c2b984a70b9a31240a68f9300d20d9c09988cd060a1372034ccbb01fe091c0cb83c91e1900fe430801a8043006c0008021106e20cc430836710623e3c417402180361254010800100d20df41c0803f098a023c03f8dee811f22cc45788ad06ce023a034c01b092a00840008069194e0e346f784d5007e01fe12a807f197603fc050849b091a028c05888710f4e23fc10f81970462091a058cf8f111e21b41f885cd043e34da051c9110f5a241420583d302de14aa050c91510e615a43d48901043e223c24983b080ff0d9c48a88730ad21ea444787bd120101a600d8495004200040348c5d00360e2403dc47100da04ec097406980d20d9c26a8f93071201b403d807f115a023e7c788a880ff21ec10d87a700fe09f456b407b867e22cc48887ad0ab6009a034c8af10c23e4c1c4833f09ea1ea4036802780fe2ba2010cc6500350076085808e8037000400d801d105620ec41e8383004e3734000801b003a20ac41e883b07062084010884f004f204c13080b11071008641d8383026e00843bf401d80360074000883510b6127c69185cf0ae6215c1b3884b091612aa00ec01b0002007401380691b9a0e0c69185cd09b634d4624807b1a6a12ec25e847507d632ec77d881680f7098440b40698002006c1c18859093612241b3806903f20362034c859070601a4427815480d312241b3849b017d009e1c18837093e20cc2448367095616b469885aa803b00041c1801b004e01a469185d10b9a174c2b384db09be0074413848901621754130877d109e2042034c82910b200b62448ca0804f20dc40f8833093e35142448367017d00761c18419003900860e88d70803b31b46ae812b18c5006e000801b003a23bc49c868b126a123424b88050b9e15cc010802d10fe10543fd802700d2129c1e38f0702f624b2034c36319760e1c09d80a304e603ea016c00111de37340104027926a24e447788050ba215f44988ef91249008649c8935100a17442ca856b0ace125c21c88bb197e2d243da8095109e21fc20a87fb041e3c6464481f5125a0ee4498401d8002006c2c785c30b76340461c8545004e0074010802d100a333449581b91e320f043d983c71ab2248a016c0010b1e16ec2a28c3910d219bc16787ed005a32ec0518068805b23b479c88ea804300042c785bb18720e0c0108805199a21f445c81a71256136478c87b2804321a4000858f0b76151416787ed0706170c2be88ed114a008447582150002163c01680698f42039c473402d9912066c7ad8423069e31d40ea40219bca0cbc21683c7078223a200ec0010b1e16ec2a2826702da220410f8021003a32ec07f82471e36064c44987fc803b23c449b858f0b8615f400e40218002163c4788881043e1a340b685c30afa159c1c188bd06520b9420c8cbf06061edc03d802d084601a43fe8c89021e)) (q (ReplayFast.packedGroup 6 0xe3c57c40458036011202ac42f0899014e1f48e06808b014c02a860b0c0a125c2f785e70bea17c4402848d06ce326201dc4311edd00a620c8439095e0dfc66385c30b76159c2b58c3918da2d2426984cd0182079c23b8f28804f006c38040238076343200fc029161204140148b09004e2fd400f8b95008a2b4c057806f19d6008c5fc80bb16b203d406b811303c60bc41ea8bef00cf019c6d44027808a01bc675802317f202ec5ac801f172a01a45b88515004e0d7c6948bee808b008c5fc801f172a02e40148b09008a008c5fc80bb16b20d7c5f78d2917da01bc27683d505620bc4048404580522c241a780450a2e15840118bf9003e2e5405d8b5901ea01a45b8802717ea005c1878bed17f60b141c8836e80df143c022c01f172a02ec5ac80291612011408240238002007c5ca80230a0e2fec1a580291612007c0a2857b003e2e540148b0900462fd40a28b71016e02ec03740238052008c58440bb8052051c584402980522dc4034c01f172a0ddc03440b997ea0e540004029805203fc04a801f17d605240f4823517bd00a600f8b9505fa13f42888029008a2d62014c235012a07d4014404581ea361a00fc13f16122fac00f8bdf03ea07a4014c01b0079007e014801f06e62fe200fc029003e011409e8b5906be2fbc0c182b48053007c0ee8045027a2d6409d8b7101ae04fc584802917f203dc1af8bef05a22fd405c8ea0805304fc09d8b711612019409e8b5901ae0b741698bf517de3aa427d84eb0036040a00fc13f161204ec5b880bb17f2007c0c283b306e60b7416c82d301d9007e05d8bf9027a2d6409d8b7101ae04fc5848039003e05740b08bc7005206044378bef06e6019416e82d917ea2fb4754828f19bd03b65f78bf517da0a3c15d40bb827a2d6407b813b16e204fc58480d701da143c275801b07bd024614680ba808b04f45ac813b16e201145fc813f1612019400d851c808b04ec5f5813f1612043c02280cb00ba010c5ef81f503d218b2022c13b027e043c048804502b5024609f8bf5017204f45ac813b16122fbc0488109057a08ac086410f85ba0b64169809080df01bc5ac410d869a2d02084c13f09cd04160a28b70813f0b7c021406982862d645af8b411cde2d04112814b013e2fec08b8b5f16e100360f2800c809301a402440f184ae0b02077c85307e1039e00d871c80e332bc19d807081c70e7c1e983f2807b1bc4372849f01c6173c2b986e90dce00f437640e38de21bb440286e281c3106c25c4089807e1d2424d877080631564018404980920832001c0030111037e001860281b7000c449409b8006102204bc003039901ce001823280d7000c0e0405b800636aa027c40d1ed5013620d84190d9901260d186cb04b61b22020c70b04b61be201fc4971bbd006621784390e69003605480968013049c0a9400586fe1362001c005131e000c00281cb0099000e0028003052e003400482e6801b0064002800d0082013c02d80490006006c3b0803f05f6267410580e080b7010400680090a92006c01f4009800a0022024c0051c51010600c8daf003200340208a1512ce0062020c0050006259c1ad8a7905ea0e4c38f400d803200140018297001a36bc18a400d8032003416e80491c2a0102024c00504162a1a020c0050032259c5428e25000a000c14b86b1023d00360028019009e001453b8967150a284c1d180411c8629c40068329003604e2006c003051e001453b8a85058e00341d18133053613b42aa856d09e60cd419089b7028a0d3c4fe82db133101060028a77150a000c1fe83f702be393c234804105ee266406d8131135501061c583a3117e0f2c460403f93c21c9a00cc04d000b006c01f8041000a006471282850092389400182970aee086408c4049916a046a020c005007e006c142809a807f001414183a3000a39a41fb847d0032131c020896707ba10142418a8306ee094410c8049007e0432024c38715bd006613c8005800a0fdc23e801900e6131c143800508fa006403980491982310445a807302da000c1d18e2500b6148c084811507e2345c0358a2b13360eac09584a90db501260248005003201cc1a58e2500b6006c1fb83fd08d2000c3b08a4b14f22a0472585db01fa17cc28d407387fa0fdc00d84c30249006600283a308fa0f7466084c30259001600c8287000901ae1d183f11a2614a43e640198032006c0944019800a0e8c1ee828701bd0016024834b000a048c1be840507ee0e8c71281d300b6006445a8523021204541f8806b0dba1b6c36b8c291a6901ae20283f703a6000c14b837700d500661fe840509060fdc234824b06ee00643b08a591c960e9202dc40507ee074c00182970221006673b8e7d02bd00161d183dd01c605b403980f1088a0f1c0918049080a120c1fb8e2507c2074c16a824b055e006c00c810f020a258c02d8ccd0ba216542d3817901ce001470180ee80b71c4436b825f0ec90016001802b000a283c52283311c5900661d183e10246101402d83f71c4a074c1fe801912b1038e0918049069610141fb812d025238940e9811d116a038a08ec40507ee074c1fe846710aa2a0c49e894f0f7609a408e412d8746037c1ee412384fa037c00d83a307ba04b2024c049025e048c0708e25080a0fdc0e9801b0ec2292c52c8a2b1aee06c4364412f8246006c096c27d0253) (q (ReplayFast.packedGroup 6 0x8c58680ad00422dd40328013001a2d741a68c01006e2b6c0908e971b2a0f7a01bc01100fe369a009c013006e30340068b5d01ee00845ba80d706a230040118b0d00f2076a011c13f0021004e01b8c0d00422dd4008800d16ba00ec56d83511802008c60983331806004c020c13f161900ee01b803b05ee0d44600403b802204fc5ff8b0d00220a0c00f81e500360bca01bc32701460002010c13b002300846068011173e0d2c608800107263024063803585ba0172011c191031e062c5f28bcd17c207247004021804230045cf835100463042010c363173e0084008800d16ba03d4162803517ca031401b803b066602e46018d1d06be0a3c0f6855716ea0bc46d0403b9826063c0c58bcd18ea2f82010c0b70042302201acb9f016a00d401bc363002200345ae8b9f01ea00e4742851300020e4468e8c111d8a2dd406880d705a236a46014035831a18945e64011801a2d745cf80f515b602bc01a834b06a2303460082c50002347401b8b750162035c008803b00ce300a01dc01f1b1a00ec0c8818918260ef45f0403b801a015c5ae4011806a0d2c0008d1d181a00345ae80cd00760d7c60182d1002100ee56d803716ea018c5cf800d16ba035c058854b0a1e13ac080823d001500de1bb8035973e304401b834d18022e7c6088adb05f603640068b5d006a2dd406b80631b2e078a01acb9f015e00345ae80f5028a00d45864037981a008e1c88000804302d405780a917ca2b6c586834f1c8e0c24188806a801b04f45cf80410096013c0308c0d1a3a0e44608803b02862dd45ff814701fa2c34032800d17ca00847058c01182600ac0298e8309fa008c01b4061828e050c5ba8b9f00822c340328503180601cc5a380f917fe00345f280c118120c8404c404f973e01040a18b7517fe013c0a38b0d00c203e40398b4680c308b4029c1e9006d013e5cf814316ea2ffc0258041181a03f40a8851f09f2051c58680651d2600da025c0a9028e2c32020c1431c06028201dc2c5057e3004601830b011900de11a8be0805f36a46da835f0559008616b80cd0095005620781030042001c00a87730ede125c01b8717005e00f401d8f6b0b3e30e4041403b878e0f3c03b402f800e00543b78021005e1d7201bc84f04421b7463d804f0079005600a8021006e00ec013849100520e2a01dc037002a00840138c4f0b7630e46918744806f0054003803b0082027401b404186fe05c201dc0370042005424481ad0052001c4278140806f00540108431081e3aca00ac7711eea1dc4010840f08f2168426d8d450ea9001e00a802102060bc42228007067e1dc4000875b1f2612541cf8389186a0fd41fc837b00f600dc2e8888f0e8900de36d84b105ca10c4207856b0afa172c192803b007a025410081570661001e0818021002a0bc4222833f006e000400380210002103c081843102fa0a5c1e983cd06c601d2003c2e50862103c3af85f70bf2125c40282b3088e174402a836b06da02d42b3856b0afa001c1918de5043a0f6468d403780020b94218840f05e20df424a8f81186a0fd401b80ef0ebe125c402806d0ba201542b5857d06620c8c6f28e01054a0f1c1e18530806f0b94218840f1db217444028c650dbe1c640cb84b301c500561c4827104da008400a87150ee2009c36d8431011213343de875a802b0bc4222833f0042040c000826d04e2014c1728431081e005438c86df0966065c071875e802b0b94218840f0962125c40280550ba2173c2e685d30402159c2b5857d1db215d42b984df075e0c941918f6b012a00dc05583d907ae010400a84e309e613b410e830100c2020410281af036600f42cc8a231c0207d2020c49706da0e7414e80f508e60d84020405384fa30aa010c73700421ce40298f930d9d014e06787090e760434081840f00a6039401e405384ea081402940e58e76040c20781091ed603942cf40cf8e76125c01087390206103c42786cf04da013c067410d885e1cea084c3c7079e04161e08732809f081402a40218e5a103c39d8103093e015444785d10afa013c0c885d309be17b42f5872f06fe00841cb80b501fa0d9465c410385e2116207dc71b086e1c8a041cd23008101de1e08764805b122425a8367093600b408584ab0b5a136c3af80771a2900b665d872b005a1cea005c74900821d0c43080fb00821d0c00587470e161d14049803d04ea020c2e682410df103ee368870b0e8e097c3a2848901c216ec61c88050e59002e3a3870b01ce1cfc1cf848f01f61b440cb825f01c2170c005872c81f701043a180e7020600f47ad8c8902fe0d3c0b980fa82071064086870a8083000408285cd09b61744084803d02061d1c37c852704aa310c0204109820a17442be842f02121c2c087826f0da208147b68f1101cd043e3a381050b9a136c084870b109e1b4462786f8821304243a3840d021b06fc37c410984ea04142e8857d02121b44208820500761cb2084c74507a2039c6e4873e820b00fc658410382061d04082857d1bca039c1e881090da1040e2be81030782112407341098e5a10447bb8105879e1d12081c57d07a21b44208872d1efa0f0207dc21103363c9a076c03b0e7501a60348b1107262bea038cc331af63332022c04500e1030602283128177011407d40b9808a0932048c04506b901be022834680bb011402e40698722) (ReplayFast.packedGroup 6 0xd8005000e00240018007006600040178367003e0074012837d056500264278004800f001442780070da2002413280168013001442780070da2106c0168489001600fc0cf872c800f0014003800b001232446668d23085610ec01e805903061cca004c5cd09b6005c002884f001a0002003c007001e006c004400f803630ec00240078022001c10a82190036080412a8001002e00f421d803f099a17442e6853309b6003401881950376003a008c01b001700040088748800f006c003801f000e005400d80190026248412a84891f4e170c2be800b040203b200cc01b0ee1004e000800700360042003c013000e006c01085690912006c12a8743004e1b62009c01b040209542178001000e022401c8017099a01542e6832d09b6149c012400b881a006c00f400982160012003c26b00360016005800500220002002c49f000e001401e82750876321c2e785730002005c16080d5006d001600b80190012000400980071e32124412d819b093e0014399843501b637f420c871a800b12447ad81791a4600142e88595012603ea00cc01300123d6c0bc80251e32034c01440098026001c00c8c910b9a136c00b80091e32008a004c0091b9d008e01080410065000e0018022804f03842dd8c390836127c0cf888f0e69004e00080070112009c00f803306ce00ac01a803d00260f1c25385ab1872348c012401380660f04009403586ce09d421d80b28057123400b40278076022401387710db600ac24880168057106c0cf8736804f00ec0448001000e00441b38489000601340c38dfd0972067c01e84350b8215cc06e83c70209004e014800f09160f2c0384009881a0022006c4910019001e00087190e1200ac0038707004e10e426685cd09b603cc38740078e2a00d400985cd09b600ac24480071f4d00d64028708800f001c00b40138e2600ac244800b06ce125c0018093007a10ec64c8c90800f001c12d8709000e096c01a800100261c3a003c02b0076010c014821f1e3200f400f8f330b9a31240d580ff088a32ec0034043891a00d41e78884808300a401783cf074e0092016c01b0e8900366638c4f0019004600f802d0ee1001e00380108077001c0244039800e084a01bc0070ab900d60038cf68067001c3b74031800e1b72017c0070e8d00ae00387168053001c3b24025800e1ce2011c0070e510086003876a803f001c3b9400f800e1d72006c0030d9900262098758800f006c00f8009007a001c006800f092e005c01186cd004203c4383402199360082011c1590043001c006872500420f4c3904021801a003c0038725001200f421d84971f261b346e583b68013001c007800d003e008436682711e32083c00480250e461c6c0bc8725079e378c4024021801e001c00f800d002e1234000802109aa107c6818045078e1c8c03880e68043007c0038725003e001c006801719861c1c39082570065007e1e88002800f3194430800f000e003400c87350eb21c4c402839f0ba23cec7c986d8801f006c00f8007001d007e430801580361db2007c08b00361caa006c00d00363e4c36d400d835a006c001801b001a13542b480070e4d003600d88610ad200546538726800b00140144003800632ec07f810b0dbe1b3c36886cb001a1b64428829f0122037c01e8c5f003e0122006c0030dbe1b3c00083f100261b6a001c00d1976000c653810b001d000e000885105420a7c65d82e9070e369c0a2809101be00f400182a106e5000e21082e9000602fc04d82a902ce058c0d28023006200841c881e90fa5008e2788391011d0086018839103c22c12001c0031d8e01440f781e500d20922006c0211bde008c26b800c804f127c00540239bde37340244021870e008424a8cbb020e0f94075837306ad00866e68272802f000401380170e061bdc38288610dfa004c37f401f997637bc07f825500f9005e37c86f70e0a000469185cd09b6005c37a80f30df9005e00b848f0df9005e00b84130df9005e17487050dee348c2e684db0b9e15cc24f84391f3e12dc12a837d1b4e02ec1b184ab004d004e4028c8b1df1004639480150ed5003e1398049001b006c0078b47001a03a45ae400f8022003c09d8b74801f00345ae80d70022004c60480cb001e00d400880131812032c0068b5d181a36a460182d100b9003e0078c0d0022004c60480cb0069003e0088041001a2d7406b80131812019400f8047014e02ac56d8be5001e005c600400f802630240088e0b1826143c0068b5d001e2f840108c0305a201ba010c3b5005d003e00880131812032c0068b5d0072010c1688c03051e00bc00783b302ba06140f881eb00b6025a00fc065001a2d7407b851309fe143c06b80110026302406580391d06077400f8be51c16304c02e82d705a23004601802b051e00bc02f800f07662f840ae8184803f00345ae80f709fe00440098c09019600e47618be1013e304c16681911d0a021c600801715b5004e008800d16ba00845ba8013014a032405e80c3003e2c3456d8023181a03dc16480370642300c6948c010076143c2898ceb09fe021c04282031d0500ee0108b75004630340068b5d01ee361a01bc00d09d22d72011c02116ea004400980bd018605a456d8b0d064e0d341a58c0105f230446e2812106420f8c601828d1d35004e009834b1822))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21432 : (runProg 6 (evenMask 217) (s21432,get4 s21432 0) p21432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h64 h78 h79 h91 h92 h96 h106 h109 h111 h114
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s21432 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5293 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1182,Z6294,Z1182,Z1182⟩,⟨(R u117 Z2745 117),(R Z7747 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4038 u78 78) u124 124)⟩,⟨⟨Z249,(R (R Z5558 u107 107) u127 127),Z249,Z249⟩,⟨(R u96 Z1648 96),Z6682,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u121 Z2936 121),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5740 u103 103) u114 114) u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1947,Z6966,Z1947,Z1947⟩,Z3388,(R (R (R Z4796 u78 78) u90 90) u124 124)⟩,⟨⟨(R u91 Z958 91),Z5962,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2363,(R Z7394 u64 64),Z2363,Z2363⟩,Z3758,(R (R Z5081 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5354 u90 90) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6374,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u117 Z2782 117),(R Z7807 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z4182⟩,⟨⟨(R u79 Z321 79),(R (R Z5585 u124 124) u127 127),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u106 Z1749 106),Z6765,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u57 Z3013 57),(R Z4678 u114 114)⟩,⟨⟨Z661,(R (R (R Z5801 u107 107) u112 112) u127 127),Z661,Z661⟩,⟨Z1984,Z7062,Z1984,Z1984⟩,Z3470,(R (R Z4843 u78 78) u114 114)⟩,⟨⟨(R u117 Z1059 117),Z6034,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7455 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3827,(R (R Z5139 u103 103) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5398 u90 90) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1469,Z6462,Z1469,Z1469⟩,(R u117 Z2836 117),(R (R Z4270 u90 90) u103 103)⟩,⟨⟨(R u68 Z367 68),(R Z5688 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u4 Z1828 4),Z6794,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3199,(R (R Z4728 u124 124) u127 127)⟩,⟨⟨(R u79 Z742 79),(R (R Z5841 u112 112) u114 114),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z7117 u64 64),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3570,(R (R Z4871 u78 78) u107 107)⟩,⟨⟨Z1102,Z6110,Z1102,Z1102⟩,⟨Z2661,(R Z7485 u64 64),Z2661,Z2661⟩,Z3876,(R (R Z5177 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5527,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1510,Z6602,Z1510,Z1510⟩,Z2904,(R Z4486 u112 112)⟩,⟨⟨(R Z436 u105 105),(R (R Z5706 u124 124) u127 127),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u68 Z1864 68),(R Z6854 u95 95),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3341,(R Z4772 u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z5858 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2212 u47 47),(R Z7292 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3651,(R Z4894 u78 78)⟩,⟨⟨Z1134,Z6202,Z1134,Z1134⟩,⟨(R (R (R Z2716 u84 84) u114 114) u124 124),(R Z7596 u64 64),(R (R (R Z2716 u84 84) u114 114) u124 124),(R (R (R Z2716 u84 84) u114 114) u124 124)⟩,(R Z3978 u78 78),(R Z5206 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5297 u112 112) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1206 u32 32),(R Z6314 u95 95),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7758 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z264,(R (R Z5569 u112 112) u124 124),Z264,Z264⟩,⟨(R u96 Z1652 96),(R Z6710 u64 64),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u57 Z2947 57),(R Z4614 u107 107)⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R (R Z5744 u103 103) u124 124),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨Z1954,(R Z6981 u64 64),Z1954,Z1954⟩,Z3415,(R (R Z4815 u78 78) u103 103)⟩,⟨⟨(R u4 Z976 4),Z5978,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z7410 u64 64),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,Z3763,(R (R Z5087 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5362 u90 90) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1280 121),Z6386,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u117 Z2789 117),(R Z7836 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4206⟩,⟨⟨(R u4 Z339 4),(R (R Z5657 u103 103) u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1787,Z6773,Z1787,Z1787⟩,(R (R Z3074 u28 28) u64 64),(R (R Z4692 u114 114) u127 127)⟩,⟨⟨Z665,(R Z5807 u107 107),Z665,Z665⟩,⟨Z2032,Z7072,Z2032,Z2032⟩,Z3489,(R Z4847 u78 78)⟩,⟨⟨(R u117 Z1069 117),Z6050,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2576,(R (R Z7460 u64 64) u95 95),Z2576,Z2576⟩,Z3854,(R (R Z5145 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1473,Z6478,Z1473,Z1473⟩,(R Z2880 u64 64),(R Z4298 u90 90)⟩,⟨⟨(R u68 Z377 68),(R (R Z5692 u112 112) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u4 Z1836 4),Z6801,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z3208 u125 125),(R (R Z4752 u78 78) u90 90)⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z5845 u112 112),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u106 Z2173 106),(R Z7141 u95 95),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3594,(R (R (R Z4875 u78 78) u107 107) u127 127)⟩,⟨⟨Z1114,Z6130,Z1114,Z1114⟩,⟨Z2667,Z7525,Z2667,Z2667⟩,Z3880,(R Z5181 u114 114)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5533 u103 103) u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1520,Z6622,Z1520,Z1520⟩,Z2908,(R Z4502 u124 124)⟩,⟨⟨(R Z462 u42 42),(R (R Z5720 u103 103) u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6870,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,Z3355,(R (R Z4778 u78 78) u114 114)⟩,⟨⟨(R u65 Z854 65),(R (R Z5862 u114 114) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2249,Z7301,Z2249,Z2249⟩,Z3677,(R (R Z4898 u78 78) u124 124)⟩,⟨⟨Z1146,Z6218,Z1146,Z1146⟩,⟨(R u53 Z2724 53),(R Z7656 u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R Z3994 u78 78),(R Z5247 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5328 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1212,Z6330,Z1212,Z1212⟩,⟨(R u53 Z2757 53),(R Z7765 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z4134⟩,⟨⟨(R Z279 u78 78),(R (R Z5576 u114 114) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u65 Z1689 65),Z6734,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2953 57),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨Z653,(R (R Z5749 u103 103) u127 127),Z653,Z653⟩,⟨Z1966,Z7022,Z1966,Z1966⟩,Z3425,(R Z4821 u78 78)⟩,⟨⟨(R u4 Z989 4),Z6002,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2467,Z7429,Z2467,Z2467⟩,Z3784,Z5111⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5369 u90 90) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1313,Z6410,Z1313,Z1313⟩,⟨(R u53 Z2809 53),(R Z7848 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4228 u112 112)⟩,⟨⟨(R u4 Z346 4),(R Z5661 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6781,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4717 u127 127)⟩,⟨⟨Z669,(R Z5812 u107 107),Z669,Z669⟩,⟨Z2045,Z7077,Z2045,Z2045⟩,Z3530,(R (R (R Z4853 u78 78) u103 103) u114 114)⟩,⟨⟨Z1087,Z6074,Z1087,Z1087⟩,⟨Z2585,Z7468,Z2585,Z2585⟩,Z3861,(R (R Z5159 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5411 u90 90) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1498 u125 125),Z6542,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2893,Z4374⟩,⟨⟨Z387,(R (R Z5697 u114 114) u127 127),Z387,Z387⟩,⟨(R u68 Z1851 68),Z6825,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4759 u78 78) u107 107)⟩,⟨⟨(R Z780 u15 15),(R (R Z5849 u112 112) u127 127),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u106 Z2180 106),Z7168,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3620,(R (R (R Z4886 u78 78) u112 112) u124 124)⟩,⟨⟨Z1123,Z6150,Z1123,Z1123⟩,⟨Z2675,(R (R Z7538 u64 64) u95 95),Z2675,Z2675⟩,Z3884,(R Z5186 u127 127)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5538 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1541 96),Z6638,(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R u57 Z2914 57),(R (R Z4526 u103 103) u112 112)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R (R Z5724 u103 103) u107 107) u127 127),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1924,(R Z6883 u64 64),Z1924,Z1924⟩,Z3373,(R (R Z4783 u78 78) u127 127)⟩,⟨⟨Z885,(R (R Z5867 u124 124) u127 127),Z885,Z885⟩,⟨(R Z2268 u42 42),(R Z7342 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3692,(R (R (R Z4902 u78 78) u124 124) u127 127)⟩,⟨⟨Z1162,Z6238,Z1162,Z1162⟩,⟨(R u53 Z2735 53),Z7673,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4016 u78 78) u107 107),(R Z5264 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5336 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1223 96),Z6350,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u53 Z2761 53),(R (R Z7786 u64 64) u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4166 u114 114)⟩,⟨⟨(R Z303 u15 15),(R Z5580 u127 127),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1724,Z6742,Z1724,Z1724⟩,(R u57 Z3001 57),(R Z4666 u112 112)⟩,⟨⟨Z657,(R (R Z5797 u107 107) u112 112),Z657,Z657⟩,⟨Z1973,Z7053,Z1973,Z1973⟩,Z3441,(R (R Z4825 u78 78) u127 127)⟩,⟨⟨(R u53 Z1038 53),Z6014,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7448,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3803,(R Z5131 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5387 u90 90) u107 107) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u92 (R u91 Z1377 91) 92),Z6430,(R u92 (R u91 Z1377 91) 92),(R u92 (R u91 Z1377 91) 92)⟩,(R u53 Z2820 53),Z4246⟩,⟨⟨(R u4 Z353 4),(R (R Z5677 u107 107) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1818,Z6788,Z1818,Z1818⟩,(R Z3180 u64 64),(R Z4724 u124 124)⟩,⟨⟨(R u79 Z732 79),(R (R Z5816 u107 107) u127 127),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z2056,Z7083,Z2056,Z2056⟩,Z3550,(R (R Z4857 u78 78) u103 103)⟩,⟨⟨Z1097,Z6094,Z1097,Z1097⟩,⟨Z2635,Z7477,Z2635,Z2635⟩,Z3868,(R (R Z5172 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5416 u90 90) u124 124) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1506,Z6562,Z1506,Z1506⟩,Z2900,Z4414⟩,⟨⟨(R u65 Z415 65),(R Z5702 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1859 68),Z6846,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3319,(R Z4764 u78 78)⟩,⟨⟨(R Z784 u32 32),(R Z5853 u114 114),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z7237 u64 64),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3641,(R (R Z4890 u78 78) u114 114)⟩,⟨⟨Z1127,Z6170,Z1127,Z1127⟩,⟨Z2684,(R Z7566 u64 64),Z2684,Z2684⟩,(R Z3930 u103 103),(R (R Z5191 u124 124) u127 127)⟩⟩,⟨⟨⟨Z225,(R (R Z5552 u107 107) u112 112),Z225,Z225⟩,⟨(R u96 (R u92 Z1643 92) 96),Z6666,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,(R u57 Z2922 57),(R (R Z4544 u103 103) u124 124)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5735 u103 103) u112 112) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1939,Z6940,Z1939,Z1939⟩,Z3382,(R (R (R Z4790 u78 78) u90 90) u107 107)⟩,⟨⟨Z917,(R Z5871 u127 127),Z917,Z917⟩,⟨(R u111 (R u109 Z2336 109) 111),Z7384,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3727,Z5069⟩,⟨⟨Z1178,Z6270,Z1178,Z1178⟩,⟨(R u117 Z2740 117),(R Z7681 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z4027 u78 78) u114 114),(R (R Z5282 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5294 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1183,Z6298,Z1183,Z1183⟩,⟨(R u117 Z2747 117),(R Z7753 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4039 u78 78) u124 124)⟩,⟨⟨Z250,(R (R Z5566 u112 112) u114 114),Z250,Z250⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z6686 u64 64),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,(R u121 Z2943 121),(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R (R Z5741 u103 103) u114 114),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1948,Z6967,Z1948,Z1948⟩,Z3390,(R (R Z4797 u78 78) u90 90)⟩,⟨⟨(R u91 Z961 91),Z5966,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2364,Z7399,Z2364,Z2364⟩,Z3759,(R (R Z5082 u90 90) u114 114)⟩⟩,⟨⟨⟨Z35,(R (R Z5356 u90 90) u112 112),Z35,Z35⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6377,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u117 Z2783 117),(R Z7814 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z4186 u127 127)⟩,⟨⟨(R Z330 u103 103),(R Z5586 u127 127),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1761 u114 114),Z6767,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4682 u114 114) u124 124)⟩,⟨⟨Z662,(R (R (R Z5804 u107 107) u114 114) u124 124),Z662,Z662⟩,⟨(R Z1998 u47 47),Z7064,(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3471,(R Z4844 u78 78)⟩,⟨⟨(R u117 Z1062 117),Z6038,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7456 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3828,(R (R Z5141 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5399 u90 90) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1470,Z6466,Z1470,Z1470⟩,(R u117 Z2845 117),(R (R Z4272 u90 90) u103 103)⟩,⟨⟨(R u68 Z371 68),(R Z5689 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u4 Z1831 4),Z6796,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z3200,(R Z4730 u127 127)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R (R Z5842 u112 112) u114 114) u127 127),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R (R Z2080 u103 103) u112 112),Z7133,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z3589,(R (R Z4872 u78 78) u107 107)⟩,⟨⟨Z1108,Z6114,Z1108,Z1108⟩,⟨Z2662,(R Z7500 u64 64),Z2662,Z2662⟩,Z3877,(R Z5178 u114 114)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5528,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1517,Z6606,Z1517,Z1517⟩,Z2905,(R Z4490 u114 114)⟩,⟨⟨Z440,(R Z5707 u127 127),Z440,Z440⟩,⟨Z1871,(R (R Z6855 u64 64) u95 95),Z1871,Z1871⟩,Z3351,(R (R Z4773 u78 78) u103 103)⟩,⟨⟨(R u65 Z843 65),(R (R Z5859 u114 114) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2242,Z7295,Z2242,Z2242⟩,Z3671,(R (R Z4895 u78 78) u124 124)⟩,⟨⟨Z1135,Z6206,Z1135,Z1135⟩,⟨(R (R Z2717 u84 84) u124 124),(R Z7601 u95 95),(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩,(R Z3982 u78 78),Z5223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5310 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1207 u32 32),Z6318,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u53 Z2754 53),Z7759,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R Z4048 u78 78) u127 127)⟩,⟨⟨Z270,(R Z5570 u112 112),Z270,Z270⟩,⟨(R u96 (R Z1656 u95 95) 96),(R Z6730 u64 64),(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,(R u57 Z2948 57),(R Z4616 u107 107)⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R Z5745 u103 103),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨Z1961,Z6997,Z1961,Z1961⟩,Z3417,(R (R Z4817 u78 78) u107 107)⟩,⟨⟨(R u4 Z980 4),Z5982,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u109 Z2382 109),Z7411,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3776,Z5103⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5364 u90 90) u103 103) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1305,Z6394,Z1305,Z1305⟩,⟨Z2806,(R Z7839 u64 64),Z2806,Z2806⟩,(R Z4210 u103 103)⟩,⟨⟨(R u4 Z340 4),(R Z5658 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1788,Z6775,Z1788,Z1788⟩,(R (R Z3075 u28 28) u64 64),Z4702⟩,⟨⟨Z666,(R (R Z5808 u107 107) u124 124),Z666,Z666⟩,⟨Z2033,(R Z7073 u95 95),Z2033,Z2033⟩,Z3500,(R (R Z4848 u78 78) u127 127)⟩,⟨⟨Z1070,Z6054,Z1070,Z1070⟩,⟨Z2580,Z7461,Z2580,Z2580⟩,Z3858,(R Z5146 u103 103)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5406 u90 90) u114 114),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1495 u95 95) u125 125),Z6486,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R Z2881 u64 64),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨(R u68 Z378 68),(R Z5693 u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u4 Z1837 4),Z6802,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z3209 u125 125),(R Z4754 u78 78)⟩,⟨⟨Z758,(R (R Z5846 u112 112) u127 127),Z758,Z758⟩,⟨(R u106 Z2175 106),(R (R Z7144 u64 64) u95 95),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3596,(R (R (R Z4883 u78 78) u112 112) u114 114)⟩,⟨⟨Z1116,Z6138,Z1116,Z1116⟩,⟨Z2668,Z7526,Z2668,Z2668⟩,Z3881,(R (R Z5182 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5535 u103 103) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1528 96),(R Z6626 u64 64),(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2909,Z4506⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5721 u103 103) u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u117 Z1907 117),(R Z6873 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3357,(R Z4780 u78 78)⟩,⟨⟨Z864,Z5864,Z864,Z864⟩,⟨Z2259,Z7303,Z2259,Z2259⟩,Z3684,(R Z4899 u78 78)⟩,⟨⟨Z1156,Z6226,Z1156,Z1156⟩,⟨(R u53 Z2725 53),(R (R Z7659 u64 64) u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z4005 u78 78) u103 103),(R Z5251 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5331 u90 90) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1216 96),Z6334,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u53 Z2758 53),(R Z7768 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4142⟩,⟨⟨(R Z280 u78 78),Z5577,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u65 Z1698 65),Z6736,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2955 57),(R (R Z4652 u112 112) u114 114)⟩,⟨⟨Z654,(R (R Z5750 u103 103) u124 124),Z654,Z654⟩,⟨Z1968,Z7023,Z1968,Z1968⟩,Z3427,(R Z4822 u78 78)⟩,⟨⟨Z1023,Z6005,Z1023,Z1023⟩,⟨Z2469,Z7430,Z2469,Z2469⟩,Z3787,(R Z5112 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5370 u90 90) u103 103) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u92 (R u91 Z1370 91) 92),Z6418,(R u92 (R u91 Z1370 91) 92),(R u92 (R u91 Z1370 91) 92)⟩,(R u53 Z2810 53),(R Z4230 u114 114)⟩,⟨⟨(R u4 Z347 4),(R (R Z5662 u103 103) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1814 u103 103),Z6783,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4718 u127 127)⟩,⟨⟨Z670,(R (R Z5813 u107 107) u127 127),Z670,Z670⟩,⟨Z2052,Z7078,Z2052,Z2052⟩,Z3531,(R (R Z4854 u78 78) u103 103)⟩,⟨⟨Z1088,Z6078,Z1088,Z1088⟩,⟨Z2613,Z7470,Z2613,Z2613⟩,Z3862,(R (R Z5162 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5412 u90 90) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6546,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2895,(R Z4378 u103 103)⟩,⟨⟨(R u1 Z389 1),Z5698,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u68 Z1853 68),(R Z6828 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R Z3235 u47 47) u64 64),(R (R Z4761 u78 78) u112 112)⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z5850 u112 112) u124 124),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z7169 u64 64),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,Z3633,(R (R Z4887 u78 78) u112 112)⟩,⟨⟨Z1124,Z6154,Z1124,Z1124⟩,⟨Z2677,(R Z7545 u64 64),Z2677,Z2677⟩,Z3885,(R Z5187 u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5539 u103 103) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1551 u78 78) u90 90),Z6646,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,(R u57 Z2917 57),(R (R Z4529 u103 103) u114 114)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5732 u103 103) u112 112) u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1931,Z6886,Z1931,Z1931⟩,Z3375,(R (R Z4785 u78 78) u90 90)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5868 u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),Z7358,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124)⟩,Z3696,(R (R Z4903 u78 78) u127 127)⟩,⟨⟨Z1165,Z6254,Z1165,Z1165⟩,⟨(R u53 Z2736 53),Z7674,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z4023 u78 78) u112 112),(R (R Z5265 u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5338 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1228 96),Z6354,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u53 Z2762 53),(R Z7787 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4174⟩,⟨⟨Z304,(R Z5581 u124 124),Z304,Z304⟩,⟨(R Z1734 u42 42),Z6744,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 Z3002 57),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨Z658,(R (R Z5798 u107 107) u112 112),Z658,Z658⟩,⟨Z1974,Z7056,Z1974,Z1974⟩,Z3443,(R (R Z4838 u78 78) u103 103)⟩,⟨⟨(R u117 Z1053 117),Z6022,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2478 u47 47) u64 64),Z7449,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3806,Z5134⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5388 u90 90) u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R u91 Z1393 91) u95 95),Z6434,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,(R u53 Z2821 53),(R Z4250 u127 127)⟩,⟨⟨(R u68 Z361 68),(R Z5678 u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u4 Z1822 4),Z6789,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z3181 u64 64),(R (R Z4725 u124 124) u127 127)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z5838 u112 112) u114 114),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z2068,Z7090,Z2068,Z2068⟩,Z3551,(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨Z1098,(R Z6098 u64 64),Z1098,Z1098⟩,⟨Z2639,(R Z7478 u64 64),Z2639,Z2639⟩,Z3873,(R Z5174 u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5417 u90 90) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1507,(R Z6566 u64 64),Z1507,Z1507⟩,Z2901,(R Z4418 u127 127)⟩,⟨⟨(R u65 Z418 65),Z5703,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1860 68),(R Z6847 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3331,(R (R Z4765 u78 78) u124 124)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5855 u114 114),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z7253,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,Z3642,(R (R (R Z4891 u78 78) u114 114) u124 124)⟩,⟨⟨Z1128,Z6174,Z1128,Z1128⟩,⟨Z2698,Z7573,Z2698,Z2698⟩,(R Z3950 u114 114),(R Z5192 u127 127)⟩⟩,⟨⟨⟨Z228,(R Z5554 u107 107),Z228,Z228⟩,⟨(R u96 (R u92 Z1644 92) 96),(R Z6669 u64 64),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,(R u121 Z2930 121),(R Z4546 u103 103)⟩,⟨⟨(R u4 Z561 4),(R (R Z5736 u103 103) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1942,Z6941,Z1942,Z1942⟩,Z3384,(R (R (R Z4792 u78 78) u90 90) u112 112)⟩,⟨⟨(R Z938 u27 27),(R (R Z5872 u124 124) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7387 u64 64),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3729,(R Z5074 u90 90)⟩,⟨⟨(R Z1179 u95 95),Z6274,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u117 Z2741 117),(R Z7684 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4028 u78 78) u114 114),(R Z5283 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5295 u112 112) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1186,Z6302,Z1186,Z1186⟩,⟨(R u117 Z2748 117),Z7754,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4040 u78 78) u124 124)⟩,⟨⟨Z251,(R Z5567 u112 112),Z251,Z251⟩,⟨(R u96 (R u92 Z1650 92) 96),Z6694,(R u96 (R u92 Z1650 92) 96),(R u96 (R u92 Z1650 92) 96)⟩,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z4606 u107 107)⟩,⟨⟨(R u79 Z637 79),(R (R (R Z5742 u103 103) u114 114) u127 127),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1949,Z6977,Z1949,Z1949⟩,Z3412,(R (R (R Z4798 u78 78) u90 90) u127 127)⟩,⟨⟨(R Z966 u84 84),Z5970,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2368,(R Z7402 u95 95),Z2368,Z2368⟩,Z3761,(R Z5084 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5359 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6378,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u117 Z2787 117),(R Z7817 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4190 u90 90)⟩,⟨⟨Z334,(R (R Z5654 u103 103) u107 107),Z334,Z334⟩,⟨Z1765,Z6769,Z1765,Z1765⟩,Z3066,(R Z4686 u114 114)⟩,⟨⟨Z663,(R (R Z5805 u107 107) u114 114),Z663,Z663⟩,⟨(R Z2001 u47 47),(R Z7067 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3472,(R Z4845 u78 78)⟩,⟨⟨(R u117 Z1064 117),Z6042,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7457 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3829,(R (R Z5142 u103 103) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5400 u90 90) u112 112) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1471,Z6470,Z1471,Z1471⟩,Z2859,(R (R Z4290 u90 90) u114 114)⟩,⟨⟨(R u68 Z372 68),(R (R Z5690 u112 112) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u4 Z1833 4),Z6798,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z3205 u125 125),(R Z4732 u127 127)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z5843 u112 112),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R (R Z2081 u103 103) u112 112),Z7135,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,Z3591,(R (R (R Z4873 u78 78) u107 107) u124 124)⟩,⟨⟨Z1110,Z6118,Z1110,Z1110⟩,⟨Z2665,Z7502,Z2665,Z2665⟩,Z3878,(R Z5179 u114 114)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5529 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1518,Z6610,Z1518,Z1518⟩,Z2906,Z4494⟩,⟨⟨Z452,(R (R (R Z5718 u103 103) u107 107) u112 112),Z452,Z452⟩,⟨(R u53 Z1874 53),(R Z6862 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3352,(R (R Z4775 u78 78) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z5860 u114 114) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2247,Z7297,Z2247,Z2247⟩,Z3672,(R Z4896 u78 78)⟩,⟨⟨Z1137,Z6210,Z1137,Z1137⟩,⟨(R (R (R Z2718 u84 84) u114 114) u124 124),(R Z7651 u64 64),(R (R (R Z2718 u84 84) u114 114) u124 124),(R (R (R Z2718 u84 84) u114 114) u124 124)⟩,(R (R Z3986 u78 78) u90 90),(R Z5228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5311 u124 124) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1208 u32 32),Z6322,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u53 Z2755 53),(R Z7762 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z4122⟩,⟨⟨(R Z275 u78 78),(R (R Z5571 u112 112) u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1659,Z6732,Z1659,Z1659⟩,(R u57 Z2950 57),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R u109 Z644 109),(R (R Z5747 u103 103) u124 124),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1963,(R Z7000 u64 64),Z1963,Z1963⟩,Z3422,(R (R Z4819 u78 78) u112 112)⟩,⟨⟨(R u4 Z982 4),Z5990,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2391 106),(R Z7425 u95 95),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3778,(R Z5108 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5366 u90 90) u103 103) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1310 u28 28),(R Z6398 u64 64),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u53 Z2807 53),(R Z7842 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4220 u107 107)⟩,⟨⟨(R u4 Z341 4),(R Z5659 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1789,(R Z6778 u64 64),Z1789,Z1789⟩,(R Z3076 u28 28),(R Z4706 u127 127)⟩,⟨⟨Z667,(R Z5809 u107 107),Z667,Z667⟩,⟨Z2038,Z7075,Z2038,Z2038⟩,Z3501,(R (R (R Z4850 u78 78) u103 103) u107 107)⟩,⟨⟨Z1076,Z6062,Z1076,Z1076⟩,⟨Z2581,Z7462,Z2581,Z2581⟩,Z3859,(R (R Z5147 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5407 u90 90) u114 114) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z6490 u64 64),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R Z2883 u64 64),(R Z4306 u90 90)⟩,⟨⟨(R u68 Z379 68),(R Z5694 u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1838 4),(R Z6805 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R Z3232 u47 47) u64 64),(R Z4756 u78 78)⟩,⟨⟨Z773,(R (R Z5847 u112 112) u124 124),Z773,Z773⟩,⟨(R u106 Z2177 106),Z7159,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3610,(R (R Z4884 u78 78) u112 112)⟩,⟨⟨Z1118,Z6142,Z1118,Z1118⟩,⟨Z2670,(R Z7530 u64 64),Z2670,Z2670⟩,Z3882,Z5183⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5536 u103 103) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1530 96),Z6630,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2910,(R Z4510 u127 127)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z5722 u103 103) u107 107) u124 124),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6879,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,Z3359,(R (R Z4781 u78 78) u124 124)⟩,⟨⟨Z879,(R Z5865 u127 127),Z879,Z879⟩,⟨Z2261,(R Z7306 u64 64),Z2261,Z2261⟩,Z3690,(R (R Z4900 u78 78) u127 127)⟩,⟨⟨Z1158,(R Z6230 u64 64),Z1158,Z1158⟩,⟨(R u53 Z2728 53),(R Z7666 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R (R Z4007 u78 78) u103 103),(R (R Z5259 u103 103) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5333 u90 90) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1217 96),Z6342,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u53 Z2759 53),(R Z7782 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4146 u103 103)⟩,⟨⟨Z281,(R Z5578 u124 124),Z281,Z281⟩,⟨(R Z1706 u105 105),Z6738,(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u121 (R u106 Z2978 106) 121),(R Z4654 u112 112)⟩,⟨⟨Z655,(R (R (R Z5751 u103 103) u124 124) u127 127),Z655,Z655⟩,⟨Z1971,Z7027,Z1971,Z1971⟩,Z3428,(R (R Z4823 u78 78) u124 124)⟩,⟨⟨(R u53 Z1027 53),Z6006,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2472,(R Z7433 u64 64),Z2472,Z2472⟩,Z3789,Z5113⟩⟩,⟨⟨⟨Z88,(R (R Z5371 u90 90) u103 103),Z88,Z88⟩,⟨(R u92 (R u91 Z1375 91) 92),Z6422,(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,(R u53 Z2817 53),Z4236⟩,⟨⟨(R u4 Z351 4),(R (R Z5673 u107 107) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z6784 u95 95),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,Z3158,(R Z4719 u127 127)⟩,⟨⟨Z671,(R (R Z5814 u107 107) u124 124),Z671,Z671⟩,⟨Z2053,Z7080,Z2053,Z2053⟩,Z3534,(R (R Z4855 u78 78) u103 103)⟩,⟨⟨Z1090,Z6082,Z1090,Z1090⟩,⟨Z2623,Z7474,Z2623,Z2623⟩,Z3863,(R Z5163 u107 107)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5414 u90 90) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1500,Z6550,Z1500,Z1500⟩,Z2896,(R Z4398 u114 114)⟩,⟨⟨(R u1 Z392 1),(R Z5699 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u68 Z1854 68),Z6842,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u96 Z3305 96),(R (R Z4762 u78 78) u114 114)⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R (R Z5851 u112 112) u124 124) u127 127),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z7172 u64 64),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,Z3635,(R (R (R Z4888 u78 78) u112 112) u127 127)⟩,⟨⟨Z1125,Z6162,Z1125,Z1125⟩,⟨Z2681,(R Z7556 u64 64),Z2681,Z2681⟩,Z3886,(R Z5189 u127 127)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5540 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1568,Z6654,Z1568,Z1568⟩,(R u57 Z2918 57),(R Z4534 u103 103)⟩,⟨⟨(R u4 Z551 4),(R (R Z5733 u103 103) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1935,Z6933,Z1935,Z1935⟩,Z3376,(R (R Z4787 u78 78) u90 90)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5869 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z7361 u64 64),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3719,(R Z5066 u112 112)⟩,⟨⟨(R Z1176 u95 95),Z6262,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u117 Z2737 117),(R Z7677 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R (R Z4024 u78 78) u112 112),(R Z5266 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5339 u90 90) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1231 u84 84),Z6362,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u53 Z2763 53),(R Z7792 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4175⟩,⟨⟨(R Z306 u15 15),(R Z5583 u127 127),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1736 u42 42),(R Z6747 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 Z3010 57),(R Z4674 u114 114)⟩,⟨⟨Z659,(R (R (R Z5799 u107 107) u112 112) u124 124),Z659,Z659⟩,⟨Z1975,Z7058,Z1975,Z1975⟩,Z3445,(R (R Z4840 u78 78) u107 107)⟩,⟨⟨(R u117 Z1056 117),(R Z6026 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7451,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3823,(R Z5135 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1447,Z6442,Z1447,Z1447⟩,(R u53 Z2822 53),(R Z4258 u90 90)⟩,⟨⟨(R u68 Z365 68),(R (R Z5679 u107 107) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u4 Z1825 4),Z6791,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z3182 u64 64),(R (R Z4726 u124 124) u127 127)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z5839 u112 112) u114 114),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z2072,(R Z7094 u64 64),Z2072,Z2072⟩,Z3566,(R (R (R Z4869 u78 78) u107 107) u112 112)⟩,⟨⟨Z1100,Z6102,Z1100,Z1100⟩,⟨Z2649,(R Z7482 u64 64),Z2649,Z2649⟩,Z3874,(R (R Z5175 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),(R Z5521 u103 103),(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨Z1508,(R Z6570 u95 95),Z1508,Z1508⟩,Z2902,(R Z4470 u103 103)⟩,⟨⟨(R u65 Z421 65),(R Z5704 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u68 Z1862 68),(R Z6851 u95 95),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3335,(R Z4766 u78 78)⟩,⟨⟨Z811,(R (R Z5856 u114 114) u127 127),Z811,Z811⟩,⟨Z2197,(R Z7256 u64 64),Z2197,Z2197⟩,Z3645,(R (R Z4892 u78 78) u114 114)⟩,⟨⟨Z1129,Z6178,Z1129,Z1129⟩,⟨(R (R (R Z2714 u84 84) u114 114) u124 124),Z7574,(R (R (R Z2714 u84 84) u114 114) u124 124),(R (R (R Z2714 u84 84) u114 114) u124 124)⟩,Z3954,(R (R Z5201 u90 90) u112 112)⟩⟩,⟨⟨⟨Z243,(R (R Z5556 u107 107) u124 124),Z243,Z243⟩,⟨(R u96 (R u92 Z1645 92) 96),(R Z6670 u64 64),(R u96 (R u92 Z1645 92) 96),(R u96 (R u92 Z1645 92) 96)⟩,(R u121 Z2932 121),(R Z4548 u103 103)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1945,Z6942,Z1945,Z1945⟩,Z3385,(R (R (R Z4793 u78 78) u90 90) u114 114)⟩,⟨⟨(R Z942 u27 27),Z5954,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2348,Z7388,Z2348,Z2348⟩,Z3732,(R Z5076 u90 90)⟩,⟨⟨(R Z1180 u95 95),Z6278,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u117 Z2742 117),(R Z7737 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4031 u78 78),(R (R Z5284 u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5296 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1203 u32 32),Z6310,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u117 Z2751 117),Z7755,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4042 u78 78)⟩,⟨⟨Z254,(R Z5568 u112 112),Z254,Z254⟩,⟨(R u96 (R u92 Z1651 92) 96),(R Z6698 u64 64),(R u96 (R u92 Z1651 92) 96),(R u96 (R u92 Z1651 92) 96)⟩,Z2946,(R (R Z4610 u107 107) u124 124)⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R Z5743 u103 103),(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨Z1950,Z6978,Z1950,Z1950⟩,Z3413,(R Z4814 u78 78)⟩,⟨⟨(R u4 Z973 4),Z5974,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u109 (R u106 Z2379 106) 109),Z7406,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3762,(R Z5086 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5360 u90 90) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1279 121),Z6382,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u117 Z2788 117),(R Z7832 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4198⟩,⟨⟨(R u4 Z335 4),(R (R Z5656 u103 103) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1782,(R Z6770 u95 95),Z1782,Z1782⟩,(R Z3073 u64 64),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨Z664,(R (R (R Z5806 u107 107) u114 114) u127 127),Z664,Z664⟩,⟨Z2030,Z7070,Z2030,Z2030⟩,Z3475,(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R u117 Z1067 117),Z6046,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7459 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3830,(R Z5144 u103 103)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z5401 u90 90) u112 112),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1472,Z6474,Z1472,Z1472⟩,Z2878,(R Z4296 u90 90)⟩,⟨⟨(R u68 Z373 68),(R Z5691 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1834 4),Z6800,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z3206 u125 125),(R Z4751 u78 78)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z5844 u112 112) u124 124),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z2082 u112 112),(R Z7136 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3593,(R (R Z4874 u78 78) u107 107)⟩,⟨⟨Z1113,Z6122,Z1113,Z1113⟩,⟨Z2666,(R Z7511 u64 64),Z2666,Z2666⟩,Z3879,(R (R Z5180 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5530,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1519,Z6614,Z1519,Z1519⟩,Z2907,Z4498⟩,⟨⟨Z461,(R (R (R Z5719 u103 103) u107 107) u114 114),Z461,Z461⟩,⟨(R u117 Z1903 117),Z6863,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3353,(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5861 u114 114) u124 124) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2248,(R Z7298 u95 95),Z2248,Z2248⟩,Z3675,(R (R Z4897 u78 78) u127 127)⟩,⟨⟨Z1143,Z6214,Z1143,Z1143⟩,⟨(R u53 Z2721 53),(R Z7655 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R (R Z3988 u78 78) u90 90),Z5233⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5312 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1210 96),Z6326,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u53 Z2756 53),Z7764,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4126 u90 90)⟩,⟨⟨(R Z276 u78 78),(R Z5572 u114 114),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u1 Z1663 1),Z6733,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2951 57),(R (R Z4649 u112 112) u114 114)⟩,⟨⟨(R u109 Z645 109),(R Z5748 u103 103),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1965,(R Z7005 u95 95),Z1965,Z1965⟩,Z3424,(R (R Z4820 u78 78) u114 114)⟩,⟨⟨(R u4 Z986 4),Z5998,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2465,Z7428,Z2465,Z2465⟩,Z3780,(R Z5109 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5367 u90 90) u103 103) u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1311 u28 28),Z6402,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u53 Z2808 53),(R Z7845 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4226 u112 112)⟩,⟨⟨(R u4 Z345 4),(R (R Z5660 u103 103) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1790,Z6779,Z1790,Z1790⟩,(R u57 (R u53 Z3110 53) 57),Z4714⟩,⟨⟨Z668,(R (R Z5811 u107 107) u124 124),Z668,Z668⟩,⟨Z2044,Z7076,Z2044,Z2044⟩,Z3527,(R (R (R Z4852 u78 78) u103 103) u112 112)⟩,⟨⟨Z1079,Z6070,Z1079,Z1079⟩,⟨Z2582,Z7464,Z2582,Z2582⟩,Z3860,(R (R Z5158 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5408 u90 90),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6538,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2890,(R (R Z4310 u90 90) u127 127)⟩,⟨⟨Z384,(R (R Z5695 u114 114) u124 124),Z384,Z384⟩,⟨(R u68 Z1848 68),Z6823,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z3233 u64 64),(R (R Z4757 u78 78) u103 103)⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5848 u112 112),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u106 Z2178 106),(R Z7162 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3613,(R (R Z4885 u78 78) u112 112)⟩,⟨⟨Z1119,Z6146,Z1119,Z1119⟩,⟨Z2671,(R Z7534 u95 95),Z2671,Z2671⟩,Z3883,(R Z5184 u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5537 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1535,Z6634,Z1535,Z1535⟩,Z2911,(R (R Z4520 u103 103) u107 107)⟩,⟨⟨(R Z515 u15 15),(R (R Z5723 u103 103) u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6880 u64 64),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,Z3372,(R Z4782 u78 78)⟩,⟨⟨Z882,(R Z5866 u124 124),Z882,Z882⟩,⟨(R Z2264 u42 42),(R Z7319 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3691,(R (R Z4901 u78 78) u124 124)⟩,⟨⟨Z1161,Z6234,Z1161,Z1161⟩,⟨(R u53 Z2729 53),(R Z7672 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z4008 u78 78) u103 103),(R (R Z5261 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5334 u90 90) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1222 96),(R Z6346 u64 64),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u53 Z2760 53),(R Z7783 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4154 u107 107)⟩,⟨⟨(R Z302 u15 15),Z5579,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1712,(R Z6739 u95 95),Z1712,Z1712⟩,(R u57 Z3000 57),(R Z4658 u112 112)⟩,⟨⟨Z656,(R (R Z5752 u103 103) u127 127),Z656,Z656⟩,⟨Z1972,Z7038,Z1972,Z1972⟩,Z3430,(R Z4824 u78 78)⟩,⟨⟨(R u53 Z1032 53),Z6010,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2475 u47 47) u64 64),Z7447,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3801,(R Z5114 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5372 u90 90) u103 103) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u92 (R u91 Z1376 91) 92),Z6426,(R u92 (R u91 Z1376 91) 92),(R u92 (R u91 Z1376 91) 92)⟩,(R u53 Z2818 53),Z4238⟩,⟨⟨(R u4 Z352 4),(R Z5676 u107 107),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6787,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R Z3179 u64 64),(R Z4722 u124 124)⟩,⟨⟨Z672,(R (R (R Z5815 u107 107) u124 124) u127 127),Z672,Z672⟩,⟨Z2055,(R Z7081 u64 64),Z2055,Z2055⟩,Z3548,(R (R (R Z4856 u78 78) u103 103) u124 124)⟩,⟨⟨Z1093,Z6086,Z1093,Z1093⟩,⟨Z2634,Z7475,Z2634,Z2634⟩,Z3866,(R (R Z5164 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5415 u90 90) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1505,Z6554,Z1505,Z1505⟩,Z2899,Z4406⟩,⟨⟨(R u1 Z398 1),Z5700,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u68 Z1857 68),Z6844,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R (R Z3311 u112 112) u124 124) u127 127),(R Z4763 u78 78)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5852 u112 112) u127 127),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z7214 u64 64),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,Z3637,(R (R Z4889 u78 78) u114 114)⟩,⟨⟨Z1126,(R Z6166 u64 64),Z1126,Z1126⟩,⟨Z2683,(R Z7563 u64 64),Z2683,Z2683⟩,Z3907,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5541 u103 103) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z6658,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,(R u57 Z2920 57),(R (R Z4542 u103 103) u124 124)⟩,⟨⟨(R u4 Z555 4),(R (R Z5734 u103 103) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1937,Z6934,Z1937,Z1937⟩,Z3380,(R (R (R Z4788 u78 78) u90 90) u103 103)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5870 u124 124) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u111 (R u109 Z2325 109) 111),(R (R Z7369 u64 64) u95 95),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3725,(R Z5067 u114 114)⟩,⟨⟨(R Z1177 u95 95),Z6266,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u117 Z2738 117),Z7678,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R (R Z4025 u78 78) u114 114),(R (R Z5278 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5352 u90 90) u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),Z6370,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u117 Z2781 117),(R (R Z7793 u64 64) u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z4178 u124 124)⟩,⟨⟨(R u79 Z315 79),(R Z5584 u124 124),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u106 Z1743 106),Z6764,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u57 Z3011 57),(R Z4676 u114 114)⟩,⟨⟨Z660,(R (R Z5800 u107 107) u112 112),Z660,Z660⟩,⟨Z1976,(R Z7059 u95 95),Z1976,Z1976⟩,Z3469,(R (R Z4842 u78 78) u112 112)⟩,⟨⟨(R u117 Z1058 117),Z6030,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7452 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3826,Z5136⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5397 u90 90) u112 112) u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1450,Z6454,Z1450,Z1450⟩,(R u117 Z2833 117),(R Z4266 u90 90)⟩,⟨⟨(R u68 Z366 68),(R (R Z5687 u112 112) u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u4 Z1827 4),(R Z6792 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3183,(R (R Z4727 u124 124) u127 127)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R (R Z5840 u112 112) u114 114) u124 124),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R (R Z2077 u103 103) u112 112),Z7114,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,Z3568,(R (R (R Z4870 u78 78) u107 107) u114 114)⟩,⟨⟨Z1101,Z6106,Z1101,Z1101⟩,⟨Z2660,Z7484,Z2660,Z2660⟩,Z3875,(R Z5176 u112 112)⟩⟩,⟨⟨⟨Z175,(R Z5525 u112 112),Z175,Z175⟩,⟨Z1509,(R Z6594 u95 95),Z1509,Z1509⟩,Z2903,(R Z4478 u107 107)⟩,⟨⟨(R u65 Z424 65),(R Z5705 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1863 68),(R Z6852 u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3337,(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5857 u114 114) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2198,Z7279,Z2198,Z2198⟩,Z3647,(R (R (R Z4893 u78 78) u114 114) u127 127)⟩,⟨⟨Z1131,Z6194,Z1131,Z1131⟩,⟨(R (R Z2715 u84 84) u114 114),(R Z7577 u64 64),(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩,Z3958,(R (R Z5205 u90 90) u124 124)⟩⟩,⟨⟨⟨Z248,(R Z5557 u107 107),Z248,Z248⟩,⟨(R u96 Z1647 96),Z6674,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u121 Z2934 121),(R (R Z4550 u103 103) u127 127)⟩,⟨⟨Z599,(R (R Z5739 u103 103) u114 114),Z599,Z599⟩,⟨Z1946,(R Z6958 u64 64),Z1946,Z1946⟩,Z3386,(R (R Z4795 u78 78) u90 90)⟩,⟨⟨(R u91 Z954 91),Z5958,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2362,Z7393,Z2362,Z2362⟩,Z3756,(R (R Z5079 u90 90) u107 107)⟩,⟨⟨(R Z1181 u95 95),Z6286,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u117 Z2744 117),(R (R Z7740 u64 64) u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4032 u78 78),(R (R Z5292 u112 112) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21432 ok21432)
