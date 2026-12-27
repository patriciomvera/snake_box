import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s33382 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 7969714097152671875092) (lf 155653)) (node (lf 11879653541) (lf 1116994971095728186) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 139653412798566) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 1022407285701640218) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 3187075) (lf 8117288053041151606810) (lf 1006739467)) (node (lf 26941189365777) (lf 138547391594596) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761491) (lf 8855274923874838855732) (lf 1761491) (lf 1761491)) (node (lf 132506990739632) (lf 1022425979412856888) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1220629) (lf 11678048302) (lf 8560280130087163756576) (lf 1220629)) (node (lf 12416639143) (lf 1080966172666970140) (lf 12416639143) (lf 12416639143)) (node (lf 14564384969) (lf 1035940071327170636) (lf 14564384969) (lf 14564384969)) (node (lf 8121032761) (lf 6936669403027247153164) (lf 8121032761) (lf 8121032761))) (node (node (lf 51131384602653) (lf 1035923580733145134) (lf 990895278289190972) (lf 51131384602653)) (node (lf 1499311) (lf 117659824472116) (lf 1499311) (lf 1499311)) (node (lf 122060556402848) (lf 1022395190134030348) (lf 122060556402848) (lf 122060556402848)) (node (lf 3260687) (lf 8117234003248553295886) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3244369) (lf 8191183112428646236180) (lf 1204363)) (node (lf 11611234443) (lf 1144026464464650316) (lf 11611234443) (lf 11611234443)) (node (lf 51132458688525) (lf 9371765739143089799212) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693613) (lf 1022407286104293408) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 3244417) (lf 8191183115727181119514) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 1144046255204073477) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832836757) (lf 9150566944242804670516) (lf 14832836757) (lf 14832836757)) (node (lf 2007219) (lf 1022435875822960708) (lf 2007219) (lf 2007219))) (node (node (lf 963870386017198214) (lf 819205) (lf 6936804525309719674918) (lf 963870386017198214)) (node (lf 11511308765289750265880) (lf 1144031961552699420) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357961242) (lf 9150548944137946316878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040507) (lf 8560009903114404757516) (lf 1040507) (lf 1040507))) (node (node (lf 1319057) (lf 927840488210939956) (lf 999920069864292432) (lf 1319057)) (node (lf 5570601027) (lf 112162668904506) (lf 5570601027) (lf 5570601027)) (node (lf 57731273252903) (lf 1130524462145044492) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211553) (lf 6125057700878335901710) (lf 3211553) (lf 3211553)))) (node (node (node (lf 122887) (lf 3277151) (lf 6493974572352735019030) (lf 122887)) (node (lf 95119232770189) (lf 981902372551442437) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 9150566939844758159404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 1022413883442593828) (lf 8523735143) (lf 8523735143))) (node (node (lf 927837190347636870) (lf 95666571690012) (lf 8560280126788628873242) (lf 927837190347636870)) (node (lf 6863008549520194945170) (lf 13690830876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 1116992771199893558) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 1022439175968505948) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563877015) (lf 17046741118) (lf 8560136023695180660784) (lf 14563877015)) (node (lf 11585104750433446281242) (lf 1144046255204073500) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725718491165) (lf 1117010363385938006) (lf 68725718491165) (lf 68725718491165)) (node (lf 2089087) (lf 7305703363693911605260) (lf 2089087) (lf 2089087))) (node (node (lf 810742502000967812) (lf 1144013269854748677) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687899719) (lf 136353133035596) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 1130524462279262222) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 8191183109130111352846) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3359083) (lf 846759198686937110) (lf 1187975)) (node (lf 26941189349391) (lf 1080983764853276677) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071978770998051014) (lf 9298122879135705120814) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 1022435873809694758) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 6711115781) (lf 6936804522011184791584) (lf 11879456909)) (node (lf 101716973625493) (lf 1144008871808172060) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 1144016568390025274) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 6493920523659648335884) (lf 7986798679) (lf 7986798679))) (node (node (lf 981886983751221386) (lf 1035922481221517356) (lf 8191201146618365050936) (lf 981886983751221386)) (node (lf 33538661785629) (lf 100067235512366) (lf 33538661785629) (lf 33538661785629)) (node (lf 1576329145188302926) (lf 1144040757645852772) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3416479) (lf 8191201122429109239820) (lf 3416479) (lf 3416479))) (node (node (lf 8486322024707295297670) (lf 1135007170716205110) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286983) (lf 138552827412566) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 1022439171136667668) (lf 893027) (lf 893027)) (node (lf 3178809) (lf 7969669061156398088212) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 6125057704176870785044) (lf 155659)) (node (lf 15637815465) (lf 927853682350473292) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 138555109113976) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 1130504671874973722) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 3416479) (lf 8117306067439661121562) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 1080990363332509798) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698602707) (lf 918833286741590068) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 1022439173552586808) (lf 974947) (lf 974947))) (node (node (lf 10182836931263069331460) (lf 12214255623) (lf 6936768495413189017636) (lf 10182836931263069331460)) (node (lf 135802102669463) (lf 112156897542172) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 1144026463994675276) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 8191048000041778364428) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51131384569869) (lf 1135002771930857477) (lf 8191345264005464424508) (lf 51131384569869)) (node (lf 1548473) (lf 136351522422836) (lf 1548473) (lf 1548473)) (node (lf 14765719712) (lf 1022405085738827788) (lf 14765719712) (lf 14765719712)) (node (lf 3227925) (lf 7305586271203111387150) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3178841) (lf 8191201126827155750932) (lf 1597587)) (node (lf 12550758539) (lf 981897977524863054) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 9371783753541599313964) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980517101) (lf 1022418281220735008) (lf 16980517101) (lf 16980517101))) (node (node (lf 918813498284261508) (lf 98965106622469) (lf 8117414153830718210074) (lf 918813498284261508)) (node (lf 1466419) (lf 1135043454599921784) (lf 1466419) (lf 1466419)) (node (lf 16443482309) (lf 1144013269855141940) (lf 16443482309) (lf 16443482309)) (node (lf 2023603) (lf 124807857963078) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 15436128358) (lf 7305757421183091310630) (lf 2214797335)) (node (lf 136901614297269) (lf 1144034160575987740) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610379350171) (lf 8855419053356566134862) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089211) (lf 6936714439023520940044) (lf 2089211) (lf 2089211))) (node (node (lf 12013838499) (lf 981883680853491717) (lf 8560289168072744091736) (lf 12013838499)) (node (lf 13624713411) (lf 12483067962) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 1022399588314824718) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 6936723447322287325198) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171591) (lf 3391845) (lf 8117288050842128351254) (lf 1171591)) (node (lf 103915728511117) (lf 1080981567239487574) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 9371981911925203976236) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 1022425978070679588) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 98965106622492) (lf 6936714450018637217824) (lf 3288473615)) (node (lf 31339638464533) (lf 819228) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 9298239977124063477814) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 6124958620587021942796) (lf 2040053) (lf 2040053))) (node (node (lf 12416458905) (lf 810742499852582956) (lf 7969885249331675054128) (lf 12416458905)) (node (lf 12685107371) (lf 95669054717996) (lf 12685107371) (lf 12685107371)) (node (lf 16980353243) (lf 9372081014206750490710) (lf 16980353243) (lf 16980353243)) (node (lf 17114718431) (lf 8560081960708442816524) (lf 17114718431) (lf 17114718431))) (node (node (lf 56628003282983) (lf 927841584031383557) (lf 56628003282983) (lf 56628003282983)) (node (lf 118211393167559) (lf 119860592590926) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 1022401787740766228) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260721) (lf 891790796914212878) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1187973) (lf 3539307) (lf 8191246163922941165590) (lf 1187973)) (node (lf 11142328842871013457934) (lf 1135026961187028997) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1071978770998018190) (lf 9371927869829187059758) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584194609) (lf 846773493613166640) (lf 7584194609) (lf 7584194609))) (node (node (lf 1543675923) (lf 131948911755269) (lf 846764696245076000) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 98962757812252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 9372062984415078187066) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 7969660049559096819724) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521691) (lf 1116987274514333740) (lf 7969885253729721565240) (lf 51129505521691)) (node (lf 12685107381) (lf 117659421818926) (lf 12685107381) (lf 12685107381)) (node (lf 14967038159) (lf 1144050653250650212) (lf 14967038159) (lf 14967038159)) (node (lf 3178761) (lf 891789697402585100) (lf 3178761) (lf 3178761))) (node (node (lf 3825541159) (lf 918836583665713157) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 131956025983066) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 1022407285433204758) (lf 909411) (lf 909411)) (node (lf 3326265) (lf 6789095454835348815892) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 6789194534027151147028) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 112156897542149) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 9371729710346070769708) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023323630321834) (lf 124804905173018) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 3539325) (lf 6936768489915630878746) (lf 11476787339)) (node (lf 132503030849709) (lf 1117019159478976519) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 8486430114392524308532) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 124807186874428) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 13690830853) (lf 8117396144929766834212) (lf 1237015)) (node (lf 9076626847213796245654) (lf 113256409186332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777817) (lf 9298239989218691383372) (lf 1777817) (lf 1777817)) (node (lf 136904835801273) (lf 6493974566855176880140) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1318945) (lf 1144009971790233646) (lf 999906875724660804) (lf 1318945)) (node (lf 1515681) (lf 112162400469046) (lf 1515681) (lf 1515681)) (node (lf 1859779) (lf 1022418279878557708) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 6493947546356924235790) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106501) (lf 3342681) (lf 1044916484390387732) (lf 106501)) (node (lf 33538393350181) (lf 1080977169192976462) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939107644646129676) (lf 7896134299634698403884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 124805307826208) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961448974183116652550) (lf 117656804573189) (lf 8117459189826991996954) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 1144052852273938437) (lf 12282405043) (lf 12282405043)) (node (lf 990910679371776148) (lf 9372026952319524274228) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1859795) (lf 1044959921408114758) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 16643981317) (lf 6936804530807277813808) (lf 3825410069)) (node (lf 12416622761) (lf 138546787418140) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 1135020364117344334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566525) (lf 8117306059743079727116) (lf 8389566525) (lf 8389566525))) (node (node (lf 55528894341157) (lf 1035926879268028468) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 138550948364346) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1022408384407977998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162407) (lf 792711605111881742) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3539301) (lf 7305703369191469744150) (lf 204817)) (node (lf 130304812884109) (lf 1135024762768031830) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 9372062976718496792620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 1022439172210409508) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957261) (lf 102263507337244) (lf 6789149504627947126816) (lf 5435957261)) (node (lf 93091568007182266614972436) (lf 16912449564) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441748119) (lf 8855355991966666555450) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007221) (lf 7305550241306580729868) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 837764097616855084) (lf 8191327243009885143088) (lf 1269787)) (node (lf 9224218816401005428890) (lf 112161729380396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2072797) (lf 9298194960918998990938) (lf 2072797) (lf 2072797)) (node (lf 8523817073) (lf 7969822179145682452492) (lf 8523817073) (lf 8523817073))) (node (node (lf 88858040197222780681601030) (lf 1035927978779656246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 136353267253326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 1022413882368851988) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 1044913185855504398) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253521) (lf 3391859) (lf 8191327228716233981974) (lf 1253521)) (node (lf 97318524477583) (lf 126452763508836) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434513) (lf 9371981913024715604014) (lf 62127843434513) (lf 62127843434513)) (node (lf 7583965233) (lf 124806381568048) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403094675) (lf 136348368306204) (lf 882793493264105504) (lf 10403094675)) (node (lf 1499191) (lf 1135006070465789980) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 8855365009061525962828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 5903633720499123699724) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537051025421) (lf 810743599364210734) (lf 8117540271112959230008) (lf 33537051025421)) (node (lf 12685058221) (lf 131953073193006) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612367) (lf 9372026979807314968678) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293449) (lf 999876089399083020) (lf 3293449) (lf 3293449))) (node (node (lf 7046766629) (lf 981886979388424197) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 15435874404) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 1022424877619511318) (lf 811051) (lf 811051)) (node (lf 3473723) (lf 8117261028144852451348) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 8560081965106489327636) (lf 1597573)) (node (lf 3959775243) (lf 1080976069681348684) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 8855247897879028072492) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 1022438072027676698) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 3441023) (lf 8560081968405024210970) (lf 1155085)) (node (lf 132503030849681) (lf 1144040758115811430) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832787653) (lf 8855401024664405458996) (lf 14832787653) (lf 14832787653)) (node (lf 2023669) (lf 1022439173821022268) (lf 2023669) (lf 2023669))) (node (node (lf 10256777044238889312262) (lf 13825531982) (lf 882795692287361060) (lf 10256777044238889312262)) (node (lf 11511025036863824265240) (lf 1135020364117164060) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16711884953) (lf 9372081008709192351820) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 720652911562194956) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 158331889221648) (lf 837768490630152197) (lf 999907975236288582) (lf 158331889221648)) (node (lf 12685025441) (lf 131953610063926) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076773038304280612) (lf 1022425976460066828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 6936696425724523053070) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155205) (lf 3473755) (lf 5903651740395191353366) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 1135020364721520718) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464516) (lf 9150548925446248644652) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211047) (lf 1130524463487221792) (lf 7584211047) (lf 7584211047))) (node (node (lf 783705509597364358) (lf 1105948) (lf 8117540254620284813338) (lf 783705509597364358)) (node (lf 12550856883) (lf 11677319196) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269854576788) (lf 9371783759039157452854) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007157) (lf 127558583386192) (lf 2007157) (lf 2007157))) (node (node (lf 5973155865) (lf 16912449541) (lf 7231970450385677025328) (lf 5973155865)) (node (lf 16711622809) (lf 1135033558256893980) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 9372062995410194464846) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 8117315066942334484492) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99517413531813) (lf 1116991672560844852) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758931139) (lf 119860458373196) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755045) (lf 1022424877082640398) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457325) (lf 7305739393590442262542) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598041) (lf 3457383) (lf 828744800177422358) (lf 598041)) (node (lf 8707709976289488486540) (lf 1144031962157006934) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439694991) (lf 9371783754641110941742) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040911023) (lf 1022420480646676518) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 113258757996572) (lf 7305703374689027883040) (lf 9731956877)) (node (lf 103915996995733) (lf 1035922479140667420) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 9150548933142830039098) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 5682263784414951669772) (lf 8121147447) (lf 8121147447))) (node (node (lf 102264984453258) (lf 981879282806915077) (lf 7305757431078695960632) (lf 102264984453258)) (node (lf 68723570860085) (lf 131952938975276) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938767) (lf 9298276025712291807322) (lf 52232909938767) (lf 52232909938767)) (node (lf 211114689233008) (lf 7305757406889440149516) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 6715398561535624495238) (lf 1116992772072472630) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 14362116182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110232232) (lf 1022425976996937748) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3408183) (lf 8560280120191559106574) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646745) (lf 3252619) (lf 6789122479731647971354) (lf 1646745)) (node (lf 11745419407) (lf 136347495727109) (lf 11745419407) (lf 11745419407)) (node (lf 12396716465226405969936) (lf 9372062977818008420398) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085498367919587504) (lf 1044959919931719728) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013723795) (lf 139647037456412) (lf 1044923081460154400) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 100062269456412) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1549304248486510616) (lf 9298122895628379537484) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16577650871) (lf 5903651734897633214476) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537319477269) (lf 918829990421299246) (lf 891816085681651772) (lf 33537319477269)) (node (lf 1135011022429913260) (lf 100067638165556) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14967087265) (lf 9298276037806919712880) (lf 14967087265) (lf 14967087265)) (node (lf 3326221) (lf 8191345237617185357836) (lf 3326221) (lf 3326221))) (node (node (lf 11342766245) (lf 1035930177802911802) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 17046683748) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 1022438071759241238) (lf 1941731) (lf 1941731)) (node (lf 3547567) (lf 6493974571253223391252) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 8117288049742616723476) (lf 286725)) (node (lf 12416524453) (lf 1135009369605242938) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 136355548954736) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 1022408385213284378) (lf 2056431) (lf 2056431))) (node (node (lf 1812045835) (lf 3219847) (lf 8191075029336124031002) (lf 1812045835)) (node (lf 62125695688749) (lf 139646433263621) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794259) (lf 9150422829054728552500) (lf 1794259) (lf 1794259)) (node (lf 958563) (lf 124806918438968) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 12080685108) (lf 6936723459416915230756) (lf 83417800140907063963435012)) (node (lf 12416639127) (lf 1144016568389681180) (lf 12416639127) (lf 12416639127)) (node (lf 16711885015) (lf 1080976068271964236) (lf 16711885015) (lf 16711885015)) (node (lf 8120901689) (lf 693631313797922828) (lf 8120901689) (lf 8120901689))) (node (node (lf 33537050976269) (lf 1080959575597105157) (lf 1044938474622943292) (lf 33537050976269)) (node (lf 2089143) (lf 119858847760436) (lf 2089143) (lf 2089143)) (node (lf 122060556402848) (lf 1022398488668962828) (lf 122060556402848) (lf 122060556402848)) (node (lf 3326223) (lf 6493929531958414721038) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3260753) (lf 846758099175309332) (lf 1335435)) (node (lf 11745452195) (lf 963883575726948357) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140421) (lf 8855274919476792344620) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 1022408385615937568) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835723) (lf 3342721) (lf 7305757414586021543962) (lf 112711552835723)) (node (lf 16174686377) (lf 1144046255673950320) (lf 16174686377) (lf 16174686377)) (node (lf 16443449541) (lf 9298140896832749518900) (lf 16443449541) (lf 16443449541)) (node (lf 2056439) (lf 1022438074846249028) (lf 2056439) (lf 2056439))) (node (node (lf 963870385950048390) (lf 1089636) (lf 7305739406784581795878) (lf 963870385950048390)) (node (lf 11511308765289616048152) (lf 1080983764853276700) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825608357357895706) (lf 9298122896727891165262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007707) (lf 6125057699778824273932) (lf 1007707) (lf 1007707))) (node (node (lf 1335331) (lf 927840488345157684) (lf 1044956066809086032) (lf 1335331)) (node (lf 5033746499) (lf 113262180548666) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 1022439170599796748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 6936714440123032567822) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3318163) (lf 6789122477532624715798) (lf 188423)) (node (lf 103915460059277) (lf 117654455762949) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970472097415308) (lf 9298140892434703007788) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449927759) (lf 1022418281489170468) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 98959536390149) (lf 6125057710773940551712) (lf 1187857)) (node (lf 1482805) (lf 13825064988) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1144014369366769718) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 1044959922884509788) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 17046757502) (lf 882802289357127728) (lf 10805780629)) (node (lf 11585104750433446215706) (lf 1135043453861691420) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1567303803656044572) (lf 9150621006130030886998) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 8523735135) (lf 792710505600253964) (lf 8523735135) (lf 8523735135))) (node (node (lf 810742502202318980) (lf 1144013270325116980) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 56630687948871) (lf 138552156323916) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 1022439170734014478) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178801) (lf 8117414147233648443406) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253511) (lf 3391851) (lf 8117414151631694954518) (lf 1253511)) (node (lf 26941189316623) (lf 1080983766262743130) (lf 26941189316623) (lf 26941189316623)) (node (lf 999912930287337614) (lf 8486484154289517969454) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210993) (lf 1022438072832983078) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879587985) (lf 8926298140) (lf 7969822190140798730272) (lf 11879587985)) (node (lf 103915996881045) (lf 927837185984806940) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 9298239979323086733370) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 6789068428839538032652) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236565) (lf 1035922481355735084) (lf 8560136028093227171896) (lf 18143888236565)) (node (lf 68723570810925) (lf 102266258800686) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070935) (lf 1135039055815114852) (lf 14967070935) (lf 14967070935)) (node (lf 3482023) (lf 8560136003903971360780) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 1144014369366392837) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 139652339056726) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 1044959918052671508) (lf 1007725) (lf 1007725)) (node (lf 3227961) (lf 5903651739295679725588) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548875) (lf 3375437) (lf 6936714443421567451156) (lf 548875)) (node (lf 15637881001) (lf 963882479369502796) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 139654620758136) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 1022420479841370138) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 3441021) (lf 6789149501329412243482) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 1080990363466727526) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 8855355988668131672116) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 1044959920468590648) (lf 974931) (lf 974931))) (node (node (lf 12147925139) (lf 12214919222) (lf 8117360116132747804708) (lf 12147925139)) (node (lf 12282290327) (lf 1117004865827602460) (lf 12282290327) (lf 12282290327)) (node (lf 136903762043033) (lf 8855473095452583051340) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456441) (lf 8559982881516640485388) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280076) (lf 1135002772535476270) (lf 8560280145480326545468) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 138550545711156) (lf 1548465) (lf 1548465)) (node (lf 827491) (lf 1022407284762116108) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 7969669057857863204878) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3227993) (lf 8560136008302017871892) (lf 1597603)) (node (lf 6862972516324592599178) (lf 113256409186309) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 8855355984270085161004) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177933) (lf 1022420480244023328) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891447050372) (lf 100064618266629) (lf 8191201130125690634266) (lf 918828891447050372)) (node (lf 3691421747) (lf 1144050653720461432) (lf 3691421747) (lf 3691421747)) (node (lf 14832672917) (lf 9150620987438333214772) (lf 14832672917) (lf 14832672917)) (node (lf 2056419) (lf 1022435875957178438) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 15436144742) (lf 8117414160427787976742) (lf 3825410071)) (node (lf 12416639145) (lf 126450683117596) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066907) (lf 9150566958536455831630) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056411) (lf 7231862344203410636812) (lf 2056411) (lf 2056411))) (node (node (lf 12013854883) (lf 981883683739484212) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 126456320278586) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 1022401787338113038) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227941) (lf 7305658328797149446158) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3424613) (lf 6125057705276382412822) (lf 1237127)) (node (lf 130304007577741) (lf 1080981567373705302) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784527) (lf 9298239971626505338924) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449731119) (lf 124805576261668) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 100064484048924) (lf 8117306070738196004896) (lf 5435957263)) (node (lf 33538661720085) (lf 15435874332) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 9372026953419035902006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712114357) (lf 6493893502061884063756) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563942553) (lf 819749699107340332) (lf 972874282441506864) (lf 14563942553)) (node (lf 12685107355) (lf 98967589650476) (lf 12685107355) (lf 12685107355)) (node (lf 14832853197) (lf 1080983764853358682) (lf 14832853197) (lf 14832853197)) (node (lf 1148555360443678942) (lf 6936804511016068513804) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 56628540153895) (lf 927841587722567734) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007486189767) (lf 13825245262) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404841) (lf 1022405086275698708) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309873) (lf 7969885230639977381902) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253509) (lf 3285391) (lf 972859988790345750) (lf 1253509)) (node (lf 11142328842320922066958) (lf 1135026961791287386) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535523156041) (lf 1135002771931299886) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584161873) (lf 1022420481317765168) (lf 7584161873) (lf 7584161873))) (node (node (lf 1812111379) (lf 131950321729564) (lf 7969840204539308245024) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 1035926877187244060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 9372080998813587701818) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 8117234002149041668108) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 1116987274648551468) (lf 8191246182614638837816) (lf 15944730714125)) (node (lf 12685107373) (lf 119858445107246) (lf 12685107373) (lf 12685107373)) (node (lf 17114587351) (lf 1144052852273938532) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 7969885229540465754124) (lf 3211529) (lf 3211529))) (node (node (lf 7046766631) (lf 918836587491065914) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 136354072559706) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 1022408384944848918) (lf 909387) (lf 909387)) (node (lf 3359035) (lf 6936669407425293664276) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 6936768486617095995412) (lf 1138821)) (node (lf 3959791659) (lf 112159112331340) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 6862999537914772619308) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 137999044706330) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3359103) (lf 792718202181648410) (lf 13624270987)) (node (lf 11879702697) (lf 1117019160485757030) (lf 11879702697) (lf 11879702697)) (node (lf 14832836819) (lf 8855364995867386429492) (lf 14832836819) (lf 14832836819)) (node (lf 811059) (lf 1022435875286089788) (lf 811059) (lf 811059))) (node (node (lf 10256632912558071889926) (lf 13691314252) (lf 7231970443788607258660) (lf 10256632912558071889926)) (node (lf 1515577) (lf 1035941170838618140) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 9372026965513663807564) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933528) (lf 6789122472035066576908) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1297054836503805968) (lf 1144009971924451374) (lf 8191345268403510935620) (lf 1297054836503805968)) (node (lf 1450145) (lf 113261912113206) (lf 1450145) (lf 1450145)) (node (lf 1859747) (lf 846753702403866636) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 6936669404126758780942) (lf 3211543) (lf 3211543)))) (node (node (node (lf 172037) (lf 3359067) (lf 8117540251321749930004) (lf 172037)) (node (lf 26941055082509) (lf 1117005965339246597) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 8855364991469339918380) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 1022435873407041568) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961593089371192508422) (lf 119855827861509) (lf 8560181047596826542106) (lf 9961593089371192508422)) (node (lf 12550840499) (lf 1144052852743716988) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269854691476) (lf 9298276004821570879540) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1859763) (lf 124809065988176) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 16644087928) (lf 7305739412282139934768) (lf 5972893717)) (node (lf 12416622745) (lf 139646433263644) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029609626) (lf 8855473096552094679118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389369917) (lf 8191093036038052151308) (lf 8389369917) (lf 8389369917))) (node (node (lf 88253503491431971867082756) (lf 1080962874132037637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 139650460008506) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1022413881966198798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 8117360104038119899150) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335889) (lf 3359079) (lf 792716003158392854) (lf 335889)) (node (lf 6936768500368374268044) (lf 1135024762902249558) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 9372080991117006307372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 1044959919126413348) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288604689) (lf 112155286536197) (lf 8117315077937450762272) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 17046683676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 9150503897146556252218) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 639588118269378572) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 918828887084204037) (lf 8560280138883256778800) (lf 50031738724379)) (node (lf 1548349) (lf 117659287601196) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 9371981937213971415130) (lf 16980353229) (lf 16980353229)) (node (lf 8389599345) (lf 8117396131735627300876) (lf 8389599345) (lf 8389599345))) (node (node (lf 88859811120682653817520134) (lf 1080963973643681797) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 138552290541646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803241) (lf 1022418280415428628) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473717) (lf 8117540248023215046670) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384593) (lf 3424627) (lf 8191345243114743496726) (lf 1384593)) (node (lf 11879702671) (lf 131948912345093) (lf 11879702671) (lf 11879702671)) (node (lf 12396576851988690042896) (lf 9298239972726016966702) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507192074417) (lf 1022435874480783408) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 138547391594524) (lf 8117450185926272122912) (lf 12013707411)) (node (lf 31339772698647) (lf 1144013269854748700) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 9150512914241415659596) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 7305586270103599759372) (lf 17114783927) (lf 17114783927))) (node (node (lf 51129237069837) (lf 819750793317302277) (lf 8191327247407931654200) (lf 51129237069837)) (node (lf 16980091061) (lf 136351119769646) (lf 16980091061) (lf 16980091061)) (node (lf 140202699579599) (lf 9298276032309361573990) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326217) (lf 1044912086343876620) (lf 3326217) (lf 3326217))) (node (node (lf 3825606697) (lf 981886982274367546) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 16107044964) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 1022425977131155478) (lf 614443) (lf 614443)) (node (lf 3506491) (lf 8191048004439824875540) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 6936804515414115024916) (lf 1138823)) (node (lf 11745468587) (lf 1117004865827602437) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 9297969755648862617644) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194605) (lf 1130524463084568602) (lf 7584194605) (lf 7584194605))) (node (node (lf 42334217805837) (lf 3473791) (lf 6936804518712649908250) (lf 42334217805837)) (node (lf 11879686313) (lf 1144040758250029158) (lf 11879686313) (lf 11879686313)) (node (lf 14832787605) (lf 9150548929844295155764) (lf 14832787605) (lf 14832787605)) (node (lf 2056437) (lf 1044959920737026108) (lf 2056437) (lf 2056437))) (node (node (lf 819738705199775878) (lf 14362386518) (lf 7305703377987562766374) (lf 819738705199775878)) (node (lf 11511308765289750364200) (lf 1144027563506122780) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1794139) (lf 963883576666538062) (lf 1794139) (lf 1794139)) (node (lf 1121531562716496056) (lf 7969714092754625363980) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 158331889188880) (lf 837768495663366196) (lf 1044943972181082182) (lf 158331889188880)) (node (lf 12416589985) (lf 136351656640566) (lf 12416589985) (lf 12416589985)) (node (lf 107598382910851810972958756) (lf 124803965648908) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3375389) (lf 720654011073822734) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1220741) (lf 3490139) (lf 6936669408524805292054) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 1144027563506122757) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990904631520952460) (lf 9298122878036193493036) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523751535) (lf 1022439171941974048) (lf 8523751535) (lf 8523751535))) (node (node (lf 927820697673220230) (lf 94560953008133) (lf 8191327230915257237530) (lf 927820697673220230)) (node (lf 12282388627) (lf 12080021532) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8486466144289054965814) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 1022438076188426328) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893333) (lf 16912523388) (lf 846773492338098224) (lf 10268893333)) (node (lf 9150418326558640242840) (lf 1144040757645852700) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 68725718605901) (lf 8855419057754612645974) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054572732) (lf 6789194529629104635916) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6641602578041397330052) (lf 1116991672695062580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758963909) (lf 13691027532) (lf 13758963909) (lf 13758963909)) (node (lf 57731273498697) (lf 1022425976594284558) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522861) (lf 828740402130911246) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598057) (lf 3506535) (lf 8117396137233185439766) (lf 598057)) (node (lf 8707709974640019669132) (lf 119853479051269) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131406606491847) (lf 9150503890549486485550) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114718415) (lf 1022424878693253158) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715087) (lf 117653515763717) (lf 792721500716531744) (lf 10805715087)) (node (lf 99517816152213) (lf 1080958476085461020) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 8855419042361449857082) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 5903624713299868942348) (lf 8523800679) (lf 8523800679))) (node (node (lf 119857170497674) (lf 981879285692973100) (lf 846777890384609336) (lf 119857170497674)) (node (lf 33539064438813) (lf 136350985551916) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451415) (lf 9372063002007264231514) (lf 69825364451415) (lf 69825364451415)) (node (lf 211114555015280) (lf 846753701128798220) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 8486285992611741450374) (lf 1116992772206690358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 126458199326806) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 124804502519828) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3424567) (lf 5903633724897170210836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646761) (lf 3408249) (lf 6936696432321592819738) (lf 1646761)) (node (lf 16040452239) (lf 136348368306276) (lf 16040452239) (lf 16040452239)) (node (lf 1728595) (lf 9372080992216517935150) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 846777891659677752) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161207443) (lf 11543814188) (lf 8117540257918819696672) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 1080963973643681820) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900403601495359512) (lf 8855419052257054507084) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9372063017957162926262) (lf 6125012663782550487052) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 51129505521685) (lf 963865986695086126) (lf 7969885255928744820796) (lf 51129505521685)) (node (lf 1532087) (lf 102266661453876) (lf 1532087) (lf 1532087)) (node (lf 14967054497) (lf 9372081028500401651824) (lf 14967054497) (lf 14967054497)) (node (lf 3162383) (lf 8560280119092047478796) (lf 3162383) (lf 3162383))) (node (node (lf 11879653543) (lf 1080966172666970117) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 131956831289446) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 1022439171270885398) (lf 2056429) (lf 2056429)) (node (lf 3195205) (lf 6789122476433113088020) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 8191075026037589147668) (lf 548869)) (node (lf 15637749925) (lf 1144016568389681157) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 138554572243056) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 1130500273828397082) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 3375485) (lf 8560009910810986151962) (lf 1812062219)) (node (lf 11215841098488869093392) (lf 139646903238756) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728707) (lf 9297996781644673400884) (lf 1728707) (lf 1728707)) (node (lf 958547) (lf 1022435875017654328) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 12080021511) (lf 7305658340891777351716) (lf 10182728842672787832836)) (node (lf 16577405111) (lf 927853678659469340) (lf 16577405111) (lf 16577405111)) (node (lf 14564384969) (lf 1117004865827799116) (lf 14564384969) (lf 14564384969)) (node (lf 66527500640313) (lf 7969687071156861091852) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237020685) (lf 1080959577006932014) (lf 8117540273311982485564) (lf 51129237020685)) (node (lf 2089135) (lf 12080414772) (lf 2089135) (lf 2089135)) (node (lf 14899970208) (lf 1022399588180606988) (lf 14899970208) (lf 14899970208)) (node (lf 3178773) (lf 6789077437138304417806) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3342673) (lf 7969840197942238478356) (lf 1597579)) (node (lf 11745452171) (lf 963883579015348302) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 9150422824656682041388) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389500973) (lf 1022413883174158368) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552868493) (lf 1105925) (lf 846761397710192666) (lf 112711552868493)) (node (lf 16174686353) (lf 1135043453861691397) (lf 16174686353) (lf 16174686353)) (node (lf 14564237461) (lf 9371927873127721943092) (lf 14564237461) (lf 14564237461)) (node (lf 2023651) (lf 1022439174357893188) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 1106020) (lf 828753596270444582) (lf 1253401)) (node (lf 12416639157) (lf 1117012562409111580) (lf 12416639157) (lf 12416639157)) (node (lf 104576584816600607743361050) (lf 981897975176052814) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007675) (lf 6493992581253686394892) (lf 1007675) (lf 1007675))) (node (node (lf 2617548835) (lf 963869282075574277) (lf 1044957166320730192) (lf 2617548835)) (node (lf 5570617411) (lf 117660227125306) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798886) (lf 1044959917515800588) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 6494001589552452780046) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3514795) (lf 7305631311597431685142) (lf 319495)) (node (lf 103915728511141) (lf 117656670470230) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 9371927868729675431980) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 1022420480512458788) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 98964972404764) (lf 6493992592248802672672) (lf 1140973581)) (node (lf 33538930286629) (lf 14362001436) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641470487) (lf 9150620988537844842550) (lf 52232641470487) (lf 52232641470487)) (node (lf 7852564533) (lf 1044959923018727518) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 783720902088310828) (lf 8117450194722365145136) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 1144050653250650140) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810651) (lf 9150666042126304673878) (lf 1810651) (lf 1810651)) (node (lf 14093884496544902529118) (lf 8117360102938608271372) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1368103) (lf 837769595174993974) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 139651667968076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205353373736) (lf 1044959917650018318) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211569) (lf 8191201123528620867598) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3441003) (lf 891795194960723990) (lf 1384583)) (node (lf 61026184060943) (lf 1117012562409111557) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071970524325265550) (lf 9150566940944269787182) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856716849) (lf 1044959919260631078) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 792721505079378060) (lf 126452763508764) (lf 8117396142730743578656) (lf 792721505079378060)) (node (lf 6936804533563976614036) (lf 1080959575597105180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068439) (lf 9372026955618059157562) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 6936642381429482881036) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 1080958477495304236) (lf 8191237175415384080440) (lf 18143888236557)) (node (lf 68723570810909) (lf 112161863598126) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967070927) (lf 1144046255204073572) (lf 14967070927) (lf 14967070927)) (node (lf 3514795) (lf 8117450174931155845132) (lf 3514795) (lf 3514795))) (node (node (lf 2751782949) (lf 1144014369836744758) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 14630551642) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 1022401787874983958) (lf 893003) (lf 893003)) (node (lf 3277113) (lf 6125012668180596998164) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3440973) (lf 6789149498030877360148) (lf 286739)) (node (lf 8560118009301034123428) (lf 981896874993221637) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893198019) (lf 139654889193596) (lf 13893198019) (lf 13893198019)) (node (lf 2056363) (lf 1022424877887946778) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 3473789) (lf 8117315074638915878938) (lf 13624254603)) (node (lf 11879702701) (lf 1117019159478976517) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 9150503893848021368884) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 1022424880169648188) (lf 974899) (lf 974899))) (node (node (lf 12147957909) (lf 12483338298) (lf 8191147092427720228900) (lf 12147957909)) (node (lf 16577388711) (lf 1135019264605519900) (lf 16577388711) (lf 16577388711)) (node (lf 1777865) (lf 9150621000632472748108) (lf 1777865) (lf 1777865)) (node (lf 136905641238745) (lf 6051252709085342334988) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663780156267462668) (lf 1135002772669693998) (lf 8560289152679581302844) (lf 85837127663780156267462668)) (node (lf 1548449) (lf 139650057355316) (lf 1548449) (lf 1548449)) (node (lf 843875) (lf 1022408384273760268) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 8117243010447808053262) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 8117459186528457113620) (lf 7158066364012550996100)) (node (lf 1417261) (lf 113258623959118) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 9150503889449974857772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177901) (lf 1022424878290599968) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828891648401540) (lf 100064484048903) (lf 8560136011600552755226) (lf 918828891648401540)) (node (lf 3959857203) (lf 1144050653250650119) (lf 3959857203) (lf 3959857203)) (node (lf 16443482261) (lf 9371981916323250487348) (lf 16443482261) (lf 16443482261)) (node (lf 2056403) (lf 1022438074980466758) (lf 2056403) (lf 2056403))) (node (node (lf 5972893719) (lf 16107217008) (lf 8191201136722760400934) (lf 5972893719)) (node (lf 12416639129) (lf 131948912345116) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 9298140911126400680014) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056379) (lf 738667310071709708) (lf 2056379) (lf 2056379))) (node (node (lf 1351717) (lf 98962757812229) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 131953878499386) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1022405085873045518) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260709) (lf 6789194530728616263694) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1368199) (lf 3457381) (lf 6936714444521079078934) (lf 1368199)) (node (lf 103915460010125) (lf 1117010364258517078) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 9372026947921477763116) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 1022435873675477028) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 100064618266652) (lf 8191093047033168429088) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 16107044892) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038389123694614) (lf 9372062982216054931510) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072821) (lf 6789041407241773760524) (lf 2072821) (lf 2072821))) (node (node (lf 14564139161) (lf 819749699241558060) (lf 990888681219424304) (lf 14564139161)) (node (lf 12550824091) (lf 100067101294636) (lf 12550824091) (lf 12550824091)) (node (lf 16980353243) (lf 1135026961187111002) (lf 16980353243) (lf 16980353243)) (node (lf 8523849849) (lf 7305739392490930634764) (lf 8523849849) (lf 8523849849))) (node (node (lf 30239724199971) (lf 981884780365135877) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023060679) (lf 126457662455886) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 1022407285298987028) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326257) (lf 8117459183229922230286) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1384581) (lf 3482023) (lf 1044917583902015510) (lf 1384581)) (node (lf 97318524510351) (lf 1144034160575987717) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 1144009971320258606) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161841) (lf 1022424879364341808) (lf 7584161841) (lf 7584161841))) (node (node (lf 1812127763) (lf 131948911755271) (lf 8117414157129253093408) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 1080962874132037660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 7896134317226884448332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130743) (lf 8191020978444014092300) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537051025429) (lf 1135001673023848492) (lf 972878680488017976) (lf 33537051025429)) (node (lf 16980091067) (lf 11677761582) (lf 16980091067) (lf 16980091067)) (node (lf 17114587343) (lf 9150666050922397696102) (lf 17114587343) (lf 17114587343)) (node (lf 3227913) (lf 8117459182130410602508) (lf 3227913) (lf 3227913))) (node (node (lf 3288670245) (lf 927843783054671877) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 138553095848026) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 1022418280549646358) (lf 909355) (lf 909355)) (node (lf 3391803) (lf 693635711844433940) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 792714903646765076) (lf 1204357)) (node (lf 3959808043) (lf 1035940073407561804) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 7527082324569524437036) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 1022435873004388378) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 3383707) (lf 7969786158045244817434) (lf 13624369291)) (node (lf 11879702673) (lf 1135033558861054054) (lf 11879702673) (lf 11879702673)) (node (lf 14564352197) (lf 9150512901047276126260) (lf 14564352197) (lf 14564352197)) (node (lf 679987) (lf 1022438074309378108) (lf 679987) (lf 679987))) (node (node (lf 10256777027746147745798) (lf 13825064965) (lf 846766895268331556) (lf 10256777027746147745798)) (node (lf 31339772813353) (lf 1080977167783411740) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711884953) (lf 9298276018015710412876) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933496) (lf 6936696424625011425292) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1297054836503805968) (lf 819754097153851444) (lf 972886377069412422) (lf 1297054836503805968)) (node (lf 12685090993) (lf 119858981978166) (lf 12685090993) (lf 12685090993)) (node (lf 57731139018789) (lf 1022420478901846028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 8117261024846317568014) (lf 3227927) (lf 3227927)))) (node (node (node (lf 303109) (lf 3391835) (lf 8191345242015231868948) (lf 303109)) (node (lf 33538393350157) (lf 1117005966212005966) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793800333) (lf 9298086849239174463532) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399170220) (lf 990879885596262432) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 81605370723237347941498886) (lf 139647037456389) (lf 990876586591518746) (lf 81605370723237347941498886)) (node (lf 12148170915) (lf 1144052852877934716) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070428668052) (lf 9372062981116543303732) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1728691) (lf 124809334456400) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 16643981319) (lf 828759093828583472) (lf 3825475609)) (node (lf 16711622837) (lf 1080990361923141660) (lf 16711622837) (lf 16711622837)) (node (lf 9224362949183415074970) (lf 9298194954321929224270) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852565098911132447113276) (lf 6936723446222775697420) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 1080962875541815348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530505150531) (lf 113263388508236) (lf 55530505150531) (lf 55530505150531)) (node (lf 1908841) (lf 1022418280012775438) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 8560081961807954444302) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598033) (lf 3408231) (lf 8560081966206000955414) (lf 598033)) (node (lf 8707709976289488486564) (lf 1144031961552699397) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 9371756733043346669614) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 1022413883576811558) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 112159112134684) (lf 6789194540624220913696) (lf 5436088337)) (node (lf 101716973740181) (lf 918828887084204060) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 9371864826031473524794) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523817079) (lf 7969633027961332547596) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073868947) (lf 918828890909671468) (lf 8560289146082511536176) (lf 120409073868947)) (node (lf 33539064504365) (lf 119858310889516) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353229) (lf 9298239996915272777818) (lf 16980353229) (lf 16980353229)) (node (lf 1729451534465302640) (lf 8191183108030599725068) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 127005875314855) (lf 1080963975053443126) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 139651802185806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465800) (lf 1022420479438716948) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522869) (lf 8191327224318187470862) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646737) (lf 3473779) (lf 6125039693076896153626) (lf 1646737)) (node (lf 131403519221903) (lf 131950321729636) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901283135817486237712) (lf 9372026949020989390894) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057856689) (lf 1022438073504071728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161191059) (lf 139646432673797) (lf 8117459193125526880288) (lf 14161191059)) (node (lf 30239992635415) (lf 927841584031383580) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248486510664) (lf 9298086866831360507980) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16577781975) (lf 675616915288408076) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569883) (lf 819750798618968110) (lf 8191345261806441168952) (lf 51131384569883)) (node (lf 16980091053) (lf 138550143057966) (lf 16980091053) (lf 16980091053)) (node (lf 1144036915530088654) (lf 9372063008604333998182) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3195149) (lf 8117540246923703418892) (lf 3195149) (lf 3195149))) (node (node (lf 7046832169) (lf 102261292744709) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 16643981412) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 124804636737558) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3522875) (lf 8559982885914686996500) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 7969822183543728963604) (lf 1204359)) (node (lf 11611234467) (lf 1117004866700378188) (lf 11611234467) (lf 11611234467)) (node (lf 51132458688581) (lf 9371756731943835041836) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501029) (lf 1022439171539320858) (lf 8389501029) (lf 8389501029))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 7969822186842263846938) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 1135039056419192944) (lf 11879686289) (lf 11879686289)) (node (lf 14832836805) (lf 981883681524891700) (lf 14832836805) (lf 14832836805)) (node (lf 2007267) (lf 1022425980218163268) (lf 2007267) (lf 2007267))) (node (node (lf 963853893275631750) (lf 14362402902) (lf 792724799251415078) (lf 963853893275631750)) (node (lf 11511308765289750364184) (lf 1117010363385823260) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 52233044189211) (lf 8486466157483194499150) (lf 52233044189211) (lf 52233044189211)) (node (lf 1121530463204868280) (lf 8117288045344570212364) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1297054836503805968) (lf 918833285130780677) (lf 8117540278809540624454) (lf 1297054836503805968)) (node (lf 103366442483872) (lf 138550679928886) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076771388835266596) (lf 1022435872064864268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490077) (lf 8117288046444081840142) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1351813) (lf 3539291) (lf 7305604289999667413014) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 1144027563976278094) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062962225558880396) (lf 9371909854331165917228) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211023) (lf 1044959918857977888) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 94566925828124) (lf 8560262112390119358490) (lf 7600842263877932630150)) (node (lf 12550824099) (lf 12214255644) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 8855419040162426601526) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131109) (lf 1022439175700070488) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780631) (lf 16912539772) (lf 8117414165925346115632) (lf 10805780631)) (node (lf 1531963) (lf 1117024657037197340) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 9298140915524447191126) (lf 51133398229021) (lf 51133398229021)) (node (lf 1139548160517701820) (lf 6936768482219049484300) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 774711505958748292) (lf 1135006070465789957) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 918844288368394372) (lf 126457528238156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498665) (lf 124804099866638) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408175) (lf 7969822180245194080270) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 8191183113528157863958) (lf 79791760605869320014184452)) (node (lf 8707709976289488437388) (lf 119855693725786) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439662223) (lf 9371864819434403758126) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718383) (lf 1022425978204897318) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456911) (lf 117656670355484) (lf 8117360113933724549152) (lf 11879456911)) (node (lf 103916265447589) (lf 1116987273641295900) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 9298140900131284402234) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800663) (lf 6051198665889813790732) (lf 8523800663) (lf 8523800663))) (node (node (lf 119859250946194) (lf 94564711235589) (lf 7969840217733447778360) (lf 119859250946194)) (node (lf 68723570860077) (lf 138550008840236) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451407) (lf 9372081016405773746266) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162371) (lf 7969840193544191967244) (lf 3162371) (lf 3162371))) (node (node (lf 8486322021408760414342) (lf 1135007169977434117) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899528773) (lf 131955757547606) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579047833768) (lf 1022435872601735188) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473719) (lf 6789077440436839301140) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7379454317793767374980) (lf 3424633) (lf 720660608143589402) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 136347495727111) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 9297978767246163886132) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990128) (lf 1022420481854636088) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161240211) (lf 11543830572) (lf 8560262115688654241824) (lf 14161240211)) (node (lf 12416639155) (lf 1144014369366392860) (lf 12416639155) (lf 12416639155)) (node (lf 1549304248486395928) (lf 9150566957436944203852) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2039929) (lf 6493947545257412608012) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477261) (lf 981880385204600878) (lf 8117459208518689669180) (lf 33537319477261)) (node (lf 1532079) (lf 112162266251316) (lf 1532079) (lf 1532079)) (node (lf 14832836769) (lf 9372081032898448162936) (lf 14832836769) (lf 14832836769)) (node (lf 3211535) (lf 6493920524759159963662) (lf 3211535) (lf 3211535))) (node (node (lf 12416524455) (lf 1080966174076698682) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 136354877866086) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 1044959918186889238) (lf 1941707) (lf 1941707)) (node (lf 3227973) (lf 6936696429023057936404) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 8560009907512451268628) (lf 155655)) (node (lf 12416589993) (lf 1144016568860000314) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 139654083887216) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 1022418280818081818) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3391869) (lf 6936714446720102334490) (lf 9597722763)) (node (lf 91882494582086001678942224) (lf 139647037456484) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728659) (lf 9371783757939645825076) (lf 1728659) (lf 1728659)) (node (lf 958515) (lf 1022438074040942648) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 12214902838) (lf 747687703466000420) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 981896874993221660) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 1135019264605716556) (lf 16711885015) (lf 16711885015)) (node (lf 113643491687329514818043960) (lf 8117261023746805940236) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384569877) (lf 1116988374025961518) (lf 8560262131081817030716) (lf 51131384569877)) (node (lf 139650460467374) (lf 131953475846196) (lf 139650460467374) (lf 139650460467374)) (node (lf 14899937440) (lf 1022401787203895308) (lf 14899937440) (lf 14899937440)) (node (lf 3195157) (lf 6936651389728249266190) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3424599) (lf 8117414150532183326740) (lf 1335443)) (node (lf 12550758563) (lf 981897974504865797) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 9297996777246626889772) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 828750299010629664) (lf 7315497005) (lf 7315497005))) (node (node (lf 774698310208405636) (lf 95666571689989) (lf 7969840201240773361690) (lf 774698310208405636)) (node (lf 8855234388183685070992) (lf 1135043454465704056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443449493) (lf 1080962874132430900) (lf 16443449493) (lf 16443449493)) (node (lf 2023635) (lf 1044959921273897028) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 15435874309) (lf 7231970444888118886438) (lf 1677910037)) (node (lf 101717107974313) (lf 1135026961187029020) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825607806998102042) (lf 8486484171881704013902) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 6789140486433576091660) (lf 2072827) (lf 2072827))) (node (node (lf 11208532131) (lf 963869285229969460) (lf 8191345279398627213400) (lf 11208532131)) (node (lf 13356277955) (lf 119859250413626) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 1022398488803180558) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326241) (lf 6789149494732342476814) (lf 3326241) (lf 3326241)))) (node (node (node (lf 581639) (lf 3375461) (lf 7969714098252183502870) (lf 581639)) (node (lf 97318390243469) (lf 1080981565829988357) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784583) (lf 1144008871808630828) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735119) (lf 1022424878559035428) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 98959536390151) (lf 6789140497428692369440) (lf 2214731791)) (node (lf 33538930286613) (lf 14630469660) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 9371981917422762115126) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980582645) (lf 5534662810227242549260) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563877013) (lf 810742494416699397) (lf 891809488611885104) (lf 14563877013)) (node (lf 11585104749883086422042) (lf 1144052852273938460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853197) (lf 9372062999808240975958) (lf 14832853197) (lf 14832853197)) (node (lf 17114783967) (lf 8191147079233580695564) (lf 17114783967) (lf 17114783967))) (node (node (lf 30239724216359) (lf 918834388467810358) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768226848774) (lf 117661569302606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803303) (lf 1022399588717477908) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 8560136005003482988558) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646727) (lf 3457387) (lf 8117459187627968741398) (lf 1646727)) (node (lf 11142328842871013457958) (lf 1117012563281772634) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1071978770998050958) (lf 9298140893534214635566) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695761) (lf 1022418282294476848) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 126452897726492) (lf 7305757417884556427296) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1144009971319816220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 9298276008120105762874) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 666609716033650700) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537319477275) (lf 1116987273641295877) (lf 891813886658396216) (lf 33537319477275)) (node (lf 68723570745373) (lf 113261375242286) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114587355) (lf 1135043453861691492) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 8191237151226128269324) (lf 3383707) (lf 3383707))) (node (node (lf 3288670247) (lf 1144014369970962486) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 126458467762266) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1022405086409916438) (lf 892971) (lf 892971)) (node (lf 3309881) (lf 6493947549655459119124) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 8117315071340380995604) (lf 548883)) (node (lf 1400875) (lf 981896877879017548) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 9297942734051098345516) (lf 14698537163) (lf 14698537163)) (node (lf 1663147) (lf 1022425977399590938) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 3506557) (lf 6789194537325686030362) (lf 10403045515)) (node (lf 97318524526737) (lf 1117019160351539302) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569923) (lf 9371864822732938641460) (lf 14698569923) (lf 14698569923)) (node (lf 1007667) (lf 1022425979681292348) (lf 1007667) (lf 1007667))) (node (node (lf 810731505810817156) (lf 12483354682) (lf 6936804524210208047140) (lf 810731505810817156)) (node (lf 16577388695) (lf 1144026463994478620) (lf 16577388695) (lf 16577388695)) (node (lf 2040025) (lf 9298194953222417596492) (lf 2040025) (lf 2040025)) (node (lf 136905641238713) (lf 6125039685380314759180) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736230924) (lf 1144009971319816197) (lf 8117459212916736180292) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 102266795671606) (lf 1515697) (lf 1515697)) (node (lf 1892579) (lf 1022413881831981068) (lf 1892579) (lf 1892579)) (node (lf 3326229) (lf 8191029986742780477454) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3293529) (lf 990873288056635412) (lf 1089541)) (node (lf 26941055131661) (lf 1080977167783411717) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 9298077842039919706156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 1022425977802244128) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 113258757996549) (lf 8117450182627737239578) (lf 1171471)) (node (lf 3959873587) (lf 1144050653854679160) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269854691524) (lf 9298239976024551850036) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056371) (lf 1022439174492110918) (lf 2056371) (lf 2056371))) (node (node (lf 2214797333) (lf 16107233392) (lf 8191327237512327004198) (lf 2214797333)) (node (lf 16711622839) (lf 136347495727132) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 1080977167783592014) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 7969732107153134878732) (lf 2072701) (lf 2072701))) (node (node (lf 29140078338083) (lf 98964972798004) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161633475) (lf 136351925076026) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1022407284896333838) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309861) (lf 7305703364793423233038) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3506533) (lf 7305658333195195957270) (lf 1630343)) (node (lf 130303739076749) (lf 1135024762163740677) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104501263) (lf 9298276000423524368428) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114734831) (lf 1022438072698765348) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473613) (lf 102258473926661) (lf 6494001599448057430048) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 16643981340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110882003) (lf 9372080996614564446262) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549813) (lf 6936615359831718608908) (lf 16980549813) (lf 16980549813))) (node (node (lf 7969822190145161576596) (lf 837764092583575557) (lf 999895880608383024) (lf 7969822190145161576596)) (node (lf 12550758555) (lf 102266124582956) (lf 12550758555) (lf 12550758555)) (node (lf 1810637) (lf 1144034160576069722) (lf 1810637) (lf 1810637)) (node (lf 8523849841) (lf 828739302619283468) (lf 8523849841) (lf 8523849841))) (node (node (lf 56628540203047) (lf 100064484425782) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 131955220676686) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915945) (lf 1022408384810631188) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375413) (lf 990869989521752078) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646725) (lf 3359091) (lf 8117540252421261557782) (lf 1646725)) (node (lf 11879702695) (lf 1144034161046044762) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434569) (lf 9298194936729743179822) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 1022425978875985968) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 136347495137285) (lf 8560136014899087638560) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1116991671687872540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 8043708269816829296716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 8559955859918876213260) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129237069845) (lf 1144008872278605868) (lf 999900278654894136) (lf 51129237069845)) (node (lf 103916399665325) (lf 126455514972206) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612375) (lf 9298240003512342544486) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 990868890010124300) (lf 3260681) (lf 3260681))) (node (node (lf 3825541157) (lf 963872580610506757) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 139652607492186) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 1022420479572934678) (lf 811083) (lf 811083)) (node (lf 3440955) (lf 7969687075554907602964) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 8117360107336654782484) (lf 1335429)) (node (lf 3959775267) (lf 1080976068271767557) (lf 3959775267) (lf 3959775267)) (node (lf 8043708269824413548682) (lf 8043591158634331406380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389533805) (lf 1130522264061280282) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 8117360110635189665818) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 1135033558995271782) (lf 16174686383) (lf 16174686383)) (node (lf 14564352149) (lf 9298086853637220974644) (lf 14564352149) (lf 14564352149)) (node (lf 111830139851395718072385586) (lf 1130524465366270012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546404981246148614) (lf 13825515598) (lf 8191201135623248773156) (lf 84023517546404981246148614)) (node (lf 66524279136309) (lf 1117005965339246620) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885001) (lf 9372062994310682837068) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521802424) (lf 7231844329804901122060) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 158331889221656) (lf 819754097288069172) (lf 990900775847329862) (lf 158331889221656)) (node (lf 12685090977) (lf 12214632502) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076773038304280644) (lf 1022424876948422668) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 6493974567954688507918) (lf 3277079) (lf 3277079)))) (node (node (node (lf 565253) (lf 3440987) (lf 8560280123490093989908) (lf 565253)) (node (lf 33538124849165) (lf 1135020364117164037) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629901) (lf 8855401020266358947884) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 1022438072430329888) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 1089564) (lf 1044919782925271066) (lf 113811198713999)) (node (lf 12148170899) (lf 11543085084) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269451923604) (lf 9372080995515052818484) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9224480056518695862450) (lf 124809468690512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972959257) (lf 16644104312) (lf 8117396151526836600880) (lf 5972959257)) (node (lf 16711622825) (lf 1117019159478976540) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 9298276019115222040654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703836) (lf 7305658327697637818380) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517413499043) (lf 1116991671687872517) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 117661435084876) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243941) (lf 1022420479036063758) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440941) (lf 6936804512115580141582) (lf 3440941) (lf 3440941)))) (node (node (node (lf 335897) (lf 3424615) (lf 6936804516513626652694) (lf 335897)) (node (lf 8707655931444491223180) (lf 1144031962022789206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439695047) (lf 9371765740242601426990) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911055) (lf 1022418281623388198) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 113254932381701) (lf 6936768493214165762080) (lf 5436219409)) (node (lf 103915996995749) (lf 981879282806915100) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 9150512904345811009594) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 8117206980551277395980) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868939) (lf 963864887183458348) (lf 7231970454783723536440) (lf 120409073868939)) (node (lf 33539064504349) (lf 11543543852) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 9372026973210245202010) (lf 1826911) (lf 1826911)) (node (lf 211114689265776) (lf 7231970430594467725324) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 127005338427555) (lf 1080963975187660854) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 119861129461846) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1117024664621465768) (lf 1022424877485293588) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359031) (lf 8191345238716696985614) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384601) (lf 3539315) (lf 6493974574551758274586) (lf 1384601)) (node (lf 11745452175) (lf 131950455947364) (lf 11745452175) (lf 11745452175)) (node (lf 12396716465226540187664) (lf 9298276001523035996206) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507124990184) (lf 1022439173015715888) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10403111059) (lf 139646903238684) (lf 990879885126402080) (lf 10403111059)) (node (lf 11437512781245968695334) (lf 981884780365135900) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1549287205854838808) (lf 8855401037858544992332) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577781943) (lf 8117243009348296425484) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 837765197128482862) (lf 8560289150480558047288) (lf 18143888187405)) (node (lf 139100905971885) (lf 139649654702126) (lf 139100905971885) (lf 139100905971885)) (node (lf 14967087321) (lf 9372081023002843512934) (lf 14967087321) (lf 14967087321)) (node (lf 3244301) (lf 8560262104693537964044) (lf 3244301) (lf 3244301))) (node (node (lf 7046897705) (lf 102263507681338) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 16912449636) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 1022435872735952918) (lf 1958125) (lf 1958125)) (node (lf 3350935) (lf 6125039689778361270292) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 8117396136133673811988) (lf 1335431)) (node (lf 12550774955) (lf 1135019265209892940) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 7527091331768779194412) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 1044959918455324698) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 8117396139432208695322) (lf 81000833945388945089052676)) (node (lf 16174686381) (lf 1135039055815114759) (lf 16174686381) (lf 16174686381)) (node (lf 16443482329) (lf 8855419039062914973748) (lf 16443482329) (lf 16443482329)) (node (lf 2007251) (lf 124807723745348) (lf 2007251) (lf 2007251))) (node (node (lf 7896026202252887867526) (lf 14630838362) (lf 8191147093527231856678) (lf 7896026202252887867526)) (node (lf 94300641405253634983526424) (lf 1135024762163740700) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357961290) (lf 8855401038958056620110) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1024123) (lf 8191075021639542636556) (lf 1024123) (lf 1024123))) (node (node (lf 1319065) (lf 918833288956182580) (lf 8191345269503022563398) (lf 1319065)) (node (lf 4765294659) (lf 139650191573046) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1022438071088152588) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 8560009904213916385294) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1613957) (lf 3342685) (lf 8117261029244364079126) (lf 1613957)) (node (lf 97318390292621) (lf 1144027564110495822) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464460) (lf 8855419034664868462636) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584210991) (lf 1022408385884373028) (lf 7584210991) (lf 7584210991))) (node (node (lf 927837190414786694) (lf 95666437472284) (lf 8191345245313766752282) (lf 927837190414786694)) (node (lf 12550824083) (lf 12482723868) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 9371927874227233570870) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 1044959922616074328) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393367) (lf 17046683653) (lf 8191201142220318539824) (lf 12416393367)) (node (lf 11585104750433446281258) (lf 1135039055815114780) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 68725718605853) (lf 1080981565830103126) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 7231916387398939181068) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 810740302977712260) (lf 1135006071070359604) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1630279) (lf 131955086458956) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1022435872199081998) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 8117396132835138928654) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1106053) (lf 3260777) (lf 7305757412386998288406) (lf 1106053)) (node (lf 1433647) (lf 119855827943514) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 9298086850338686091310) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040714415) (lf 124805710479398) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715085) (lf 119855693643804) (lf 8560081971703559094304) (lf 10805715085)) (node (lf 103916265447573) (lf 1135001672419213340) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 1080966172667314234) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800631) (lf 6124985642184786214924) (lf 8523800631) (lf 8523800631))) (node (node (lf 119859250946186) (lf 94566926286892) (lf 8117414170323392626744) (lf 119859250946186)) (node (lf 68723570860061) (lf 139649520484396) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418639) (lf 1135033558256894052) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260675) (lf 8117414146134136815628) (lf 3260675) (lf 3260675))) (node (node (lf 8486322024707362447494) (lf 1135007170581987382) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5436416071) (lf 136353804124246) (lf 5436416071) (lf 5436416071)) (node (lf 1117024664621220008) (lf 1022438071625023508) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3522871) (lf 7305586274501646270484) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3449251) (lf 7969714100451206758426) (lf 1138699)) (node (lf 1450033) (lf 136348502524004) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 9371765743541136310324) (lf 6107586627) (lf 6107586627)) (node (lf 132507124957360) (lf 1022424879901212728) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7748434236364146507923) (lf 11678031918) (lf 8191345248612301635616) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 981886979388424220) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777879) (lf 9371927886321861476428) (lf 1777879) (lf 1777879)) (node (lf 8121032793) (lf 6789095450437302304780) (lf 8121032793) (lf 8121032793))) (node (node (lf 51129505521677) (lf 95666437914670) (lf 8560181066288524214332) (lf 51129505521677)) (node (lf 2089147) (lf 113261777895476) (lf 2089147) (lf 2089147)) (node (lf 14899970264) (lf 124807858315334) (lf 14899970264) (lf 14899970264)) (node (lf 3244303) (lf 6936642382528994508814) (lf 3244303) (lf 3244303))) (node (node (lf 15637749927) (lf 1116994970222804997) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 138553901154406) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 1022405086678351898) (lf 1941675) (lf 1941675)) (node (lf 3260741) (lf 720657309608706068) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p33382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e4303825684d7084431081b104d54bb60d89102a5d719342d852e9871e19e2973c7210e894b963758fa18a0e1c4a226c653052e19e2135c6db0c8e1c840e78fa1220a113413552e3865e1bb438a485790ae21fc40b52e1866a0baa96fc86d10994b7601d803f25b14b6e19782eaa5b3143c25a477b808222043bd80b2a5af19042d152d588ee4b4e0cd882310d61e923b6c8790eda0172968c825032a1fdc3d352cf88ee4a46948805ca53b017494e81b2a59b212c43f888a84df09bc0ed52a7a5524a9c38b52cb90521e4644087908a33146403e52a782924a9a17ac6430dc649c442a82f510e322244388696a51311242618a248f2b4a243ca478791061e1a95bd2b703394b2660e835918514b1e1f384fca58b4abc3b552c381d20452960c1410235487e3f187c68eeb487c3ba4c7d855a0abc63e47db90fe1f6a95fc6c5257b21fc95dc8730d2d20ae43c882aa57322043bd52b790564a2643c87a29a7b4adc9448d3ca56f156c2af8d2ca5671b6c32084ed256613aa95ac6db0c82119c23292b38aae0efc3a292410b454ac693e87f0a55f220c3ba52ad81ba119a955c2f3244d4aa60a592a781c601f2952c35d06b22522951c5d10ced1a8e351838f0c0619f2950c5190e2d1a8e34d86a3253f143c38b4a5f94be297403e529d8f521daa94dd1c10fb14a6627e876f80ba1dbc416529780ba11e4948d2910ed94a5623c929390564a4643c88208f5721e43d5528f950a2a1c03e528d829a01f241dc72b0e5a05720afc6dd0ab611f4290883b108a1fcc44e83430bda1d120aec15d02bd4a2e28384ea82bb00840ae52898aba348a943c2a5054601f2942c3430fea149a25cc1ed036512c6258869f09714a0e1d683a7095d1fd63fa87f9107948d63959234a4671c9c919482790fe209a40dc845103547a639281530a7a47a28ecc54923b14a063fc87f4a4ff1f7493ec86d10b147562fa91d50fe149ee8ee8884a4f30abc93bc725067d204e44a8812a473163491c527581ba02ea939c6090d6214d2938c3c30b4549be3148738a4db101421c526b87f201f28d8c4090906152c29a51ad8e5a46b41a891b1057a0afc92352698f4a499e3b7805ca35b1cb43078227045246b2932c7a30fc721e43f1482f905e1f9e42187e6a4af13fc92b52638b5a176a3b3c7670f6949863158676a4bf194c33e525d90ce17d292dc64f0e95494e316840f24a549662a4873b0d3e14ba922c72d0d6a0af415f92450a6d221e1f592268ec31d844435257890213aa419c8951065495607b812289df1214243802c89d313bc35384e8a4a7194430852518822103401645a78b1a169a927c6f10e9549362c7859303b521863b388610be91ef62fa826710c622243de524b8e6a49262fa8885112a21823b2c765107520d64448834a48f1054922c4130059101e20584070059475e8eb8834a48700a40ad43af812a0ebc07e802ca48348f444c522f8b22164c016480f90da203a8e4c55323911fb6917843084d716342fa88630ec21ef442a889704d6169c22787448ec716343f687f10ec21d8c3de885510ce09ac2d3844d0be948fe3df923d90fe215a91dc2110506099a8dad1b50be948e61e185a6a3ab21b443344538e4608540a991d50e8909861308452a46f08541578346a46b1b342a68736a46715443668736a463147c217922f9066225440551558ce219ac8aa522d90662254442522b90da1f02914c6ed065e1c62913c32100ba1f943b7c86b0edd48961d383d285df00f40fc81a7037d0b9617286a105dd488e02681fb04de0762053c0390492029a910c787243f220c3d040f5891214c2079c0f501e61ada90ec11b0df2047290dc653015a029c315808d044a184215dc03b05620aec08744cf899e135435b52198076051403e51ff8b5a0fd48ff5217834e06f290ac6d105d1484e02783ab080a0f42908c04d043608740ed520f8b220ef2906c1fb03f20952905c62b0bb1482671783df1c61115e22b83ab07a14816902920707aa0e9c21c520787e210e2902c4570bad47fe02691fea40703c408750cda19a14a4865520181e2051408751ff83ba00ac1ea44dd89c2137435b51fd809e0fd403e50f98cda19c487c51fb81fa120c0ad51f98b1e1ca437786b6a3ef09348f851f5a3e202a43198254a3e70d2c0ac51f18072029a347c6930d1e1a342fa85a510c6222442a47a991061ea28f7c1f9009a069c0ee51ed84de01340fd81de9007220440151eb8e3e1794291834110661a1c3b388850e69179638f87eb0fe61d9c3b288851076148429186850bca1cd28f4c3450d2a14928f3c337067201f28f2c7210dbe1d128f1c5e10e6a22143b387eb10de0cfc2f886968bc317842f38697067e21cc43f87eea3c3120c2a291c58e5615948e251df8f6e20348df85f30861477644a87eaa3b71cac8ecc4830a5d475e3b08896a35746ac29b51bf8c4e46fa8ead1c3068546ee2c586c50c4246ea8e9c7270c621b341ba8738a3a30acc17651cf8f2a21e43bf51cd8df21ada8e5c72b081214d28e4c62f0e79471e19a82e8a38b103c29751c3912e470644487eca37f026c11e51bd855a0cfa8ddc1b10b3946e63bd8881103946de2fa8897236b222443151b3855e0d12449c895112546c629a86b506a146be04d818aa35b14d48d5c48f092200b22ebc3ab07b117562ea807b0bad) (ReplayFast.packedGroup 6 0x162299cc37f02b94a7e364929ea66f1ca42b6874aa53f1b9c94f475d8eba0042996c0d726594cce287871a88ef111423b5331904211e2996c3df259d4cae05c8091264b024c30853238ace057298ec52902b940e61ea8591075a1ada778cef11fb605ac81c448b8c1608a411386b70916123401653198c16182404b922e90ef1a7435287128faf024c05d47458092013413e44c585561c8436281b1059a1f543e787f9112a227c43b87d70e8a1a5c26282f899bb1c8c3928cdca6272f4c2af8be0a5f318840d88238a5df1c8c3908d5ca423484496ec04f09d14b662c9860b037e095a951c58b0b1a357a950c6c92541497e37586c90a061c5a637c6490c8231ba908c6eb09d213ac1d683d29413120425a471d8d924b6238dc71b0d321c724fcc5890a33145c28c49a182c605dc78348ff8d92126435b48ad8ca221ce202846690cf1b2424186b690c7006c00e815a90b31b242898712909b194495147eb866a0b923e0c6cb25c21ad496e405f80be0cfe14b925e84d7224c42340bd8a0e1bac273405f927600ec02f8017007a01b447f80bd0d960cd497092db05ca0aa435486b503b20d4c1b88715211616d438f803b007e0a04312826b04260cfc3f587f1112a21b44428859109a1f044bf484d909a273c53887638b1a1d8a426c71f007600fc3e0c6c10e6a14e425b47638c8a1b8c456426b8c4a1c7c01c803f13ee25dc4e289f90b161b0410881cf0c8a1b8c2d2885310aa22544448847110a218c1358596850325844a5894512a2163432286e3039e085497c426b8e6a17d429c83fd083a11044f540bd92761a8c47f884d0e3e017c00b806d05020bc40ec908b017a25c44d7899b1362162c30e8215055e0cfc0e786e30c8a1fc43b1886d04d6268205ec05f00da005c351893b11fe213414082f103b2422c38f88670c4a02f44bf89f714e208447fb858d039e1b8c32287f10ec621b4516826b8f82216432882672646169205ec93b0d4623fc426828110ce189415586c300be01b400b82f103b2422c38f803b007e162c05e89771302084c19f86e30fd61fbc44a887f110a21cc99940bd8d4624ec47f884d0502219c0d8858b002e004c31286c300be01b417881d921161c7c0348039003200f401f806f042248447fb87eb112a211c3da8885264a167411e87350c0a193c3288539085602f41e98441142a28241358a20a42306c4116908b1276213401e89f9039e0de4881486780be01b400b82f103b2422c47f871f10ce25fc4fb895f14e23fdc14f858d039e1b8c32287f125de21b42da88590b49219e15586c311fe1c7c01c803d007e1874433894512ee0a7c12b820f0c1e22fc19f87eb112a221439a85390a824c62456c1cf0b49219e30e86c311fe1c7c4868ff70fd62254442931d0e69213601c803d06a61ee4952899b06c625423dcc29f04b90a0647f88671206189438f802f0dfa1b0c3dc89c5139e22b44ba8215055a3fdc2c581b10fd6225442387b50f9e16642ce8239059a0b4c0fa83e9050204c491347b98d86189438f803f00761ee44bf89f726263fda3dcc6ed0d86189438f81b10f7225dc156821324220cfa3dcc1b10b161b0c312871f04224c7439a888d10da21343dc8599047216d413f8680a63b14e4984c03b007e4c72908c7eb112a1b2499647678ece1faa433c8ff2612240c47f871f007200f4361932b053e4bbc12b85b5041e48444e289cf12ea3fdc2c5861d0c921fac3f8889510da211c44288670b2e1cd42fa841d26614cae361871f007e00ec4a2895112be3fdc30e93138fd62254442932aa4230cbc01c803d00da0a7c12b93130c16484400a86ed00d6017c99b8311023a134436486b689a31a7c2688716a66f00ec01f86a10d6a4b62984d30913860e0c4ca53098e3e1b0c9848383138a273c4ba8ff70c3a1fac44a888511961cd42a093318a724cc2984ca8512de0a7c97793130b6a4c2454c48ff91fe1b2c15992e0a66b48fc13353338e6a1a5c29c847b0d9212da998d31b138d23fe1bd803d00724ca448388ff26620d8c481533192924cbe1b288bc91ff248c036801700be0dec01e80392652076484588fb120606c447f532d8b16211c3e78599059a16d4189871491ff00ec01c803d11fe24a40e7910320123c8c1c690c302ee22da995c7350a724c72845c58f21154ca614f821f04ad4c9e9868feaa64b162c42387b50b3208e4991c5b504fe19e2990d10f209a0bcc881531f90da1ee298ec50f09614c6e01c803f088546f60b58dfea1a341dc7fc816b1e2141d632884689fef08548de4f0fa0ea3c3c0b58ff6a117171c37492eaa01b422c806816321a14c662208978a62f09fc13353158ca219f2989c5c70c9a19e2988c6c90e294c3e23e855b0a4120664368818a61b4c2c78a816b20f54c2e0b181771e014c2630e858b0d861c7c01c803f140e4c244c88215055a0cfc1fe87eb112a211c44285970e6a14e420e844114414c265038991042a0ab419f864523a94b8601d803d25c14c1e16086b6a5b71b2c96d53058e4a085419f530387020df44ef8a0304260d5493c5301859a1f4e426886d0fa54bfe01c803d0522086c12b52fd86f6280a97dc84b10fe1eda97cc5a525620cfa97bc6070cf94bd691587f0a57721fc23d92baa5e715a42c352db807600f415892daa5e3079473252c5a58a0172977c039007a)) (q (ReplayFast.packedGroup 6 0x140c9b99210a7af021c0164d6d8dc61b646b653d58dd216ca9e9c15302bd4f4637493caa79f1bac9e5537d8d864df29e6c6e727954eee15793baa17b188c85e53cb8d960cd438b53c98276046a9e3c6e3039e1d8c93fd27f05ed4f161b18734a787163437192bca6e701bc9b953c18be6148a91dc64b24754efe201840119e14ef6109835d24f149a63b98884832749a40c953bb855632028e3c6cb238d4ee63078258a76f0abc1a053b58bca0d029d9c14102414ec69d88caf06ae338a9d8c36506be32029d7c1fd03bd4eb69d6836506c2312a9d6ccaf06ce30629d5c07507794ea6261919ea74f0c6490fd21f05154e9615982e8a7470d2c0ae53a1827a046a9cfc7870ed14e761568344a737084c1a1539985661ada048c09101814e5e11484eea72b022c8f85393836e09520a4c14900f94ca62049328a7231e740c5538f8dde19543a547f98ff220829c6c483095d4e2e1d383d0a713195437785b30b5e07fc2ef5387890212ba9c2c1ab270707fc0ec538181e60b54087537fa6f621aa9bec3650e6920061db880100b9152e24183bb0a9612ba9bdc765113a4b9a9bcc871112d4dce375851700f601e403a848110b247f41fc84ed26e61c729bbc08f01714dd61fd87168a271b242898716a6e703bc08d537187fe492a9b7c4f30e0d4db62a7857ea6d704fc08d52118dd6484409f811b091a4da601483d2a6cf06848f35365841617629b1c50f0e254d862879354a6bf132c4138836a6bb1f2c3b5535b828a043a9acd0bd0a454d5e04780c0a6ab1b24389535381e6043a9a8c76b0f960a228bbc7030dfe45da8d4d1a922e54d3e2a98584a45b153c2c450bda45a1cd284ed09d0e0242f29a6c08f01754d2e2028460a6931b9c3a5429591324b9a149c295052601f29a3c54b23b5197632e924ea68708549a15345881e1524297534386be1cd493d8342a6831b3439d53378cb6493a8d4c7012351155631785550e6d4cb623e853b2657100428f53298a8e14ba987c65b266d4c2e2a2852ea4971c7c10a835f24954b5e201851e85370a7414d807ca5871dac3e5828a891b13a4273848d02354ad62b184890a5d4ace10485d8a50b187439a52718dce497632d874a902f205c41384caa4b3037405f523b84222192231c60508c548c61d383d4a43746d442a52058aee1d2a262c6dd09890bd62c682f4a3eb1c8495951f38e424ad28f4c0472659478e3929284a3671c8c91851ab8e3e478a7fbc0492655268620091e882bf1c940af48a38072486a44ac72b2355178e01c91f48bc3178c2f048898dc249c2441c72b24b12206027920489a31a9c26848678e56219a43fc17b134121f60bc930a90f31c947fb487580864b0a437c58d25ad1ee631687b890db18b4994426f809a09ba435c721261d12e601a84b890d318fc91d485f811247ca1a1c7250685165e2c58596820700cc08145a38b1a168a0dac035036906ce01a81b2876f00dc1db40a18062028204ec0310139027e018809e822f010c08b41158086045208cc0430231044e0218112820f00cc08340b1808202c205ac041016902ce02080b283a701140e941d1808a0742084c03302110416019810490a71c948d943c5808e0f121e3c047078d16962c685a4909322244244773912a1dca422c89510a5004643580108fff21ac3ff47ad90d61eb2411c86b10bd1f2643587c88f0321ac3c0480790d6208a402c86b100d1ff643c87fc8f1321e43c447f990f220123efc7f90fbd1f563fc87d48f771fe43dd4811908a20423cec8450f392196436925c909721fc43e47d190fe1f4241fc87f10951fde3fb883e90031fdc40048318fee20c2412c7f71049210e3fb88a290131fdc40447cb90861f2a3d9c8430f651ebe42187ae8ff7220c3fd475d91021d723d8c8810f611a5e43a86968ee721bc34b45f590d217d23b8c8650be901763b9805c8ed71dc402e47698ed601723afc76900b900463af801088a7192422943478e4a0d1a1a0c72506810d1639283448e6b1c7c39a45238e46148a293c7230a4d147e391851e8a431c8c29045258e4614922ccc58b0b31166e2c5859a8b3b162c2ce47d780921f5a960c04b25814b8636592e0a4eb012493a52eb8b1e4baa99fc62b26294c6e315931aa4df1c9c937525b8e52496a927c729249d4876025921c814f03840535225809e489292ac04b24a9472639391c881eb1cac07a4457809e115a90bc1f9242d480601d9200a3ff07fc8ff52038076480a99ec08923ed076602681d883b701340ed41dd809a07720f0c04d03c10f5602783d487b3013c1ec43d3809e0f4a1e8c04f07a10f5e02783d68baf013c2eb474b8e521d2a0efc04d03bd06f601e81bc8a671cac29945318e5614c229bc72b0a6d14be395852e8a6b1cac29a51d98e56476239dc7270e7502ae01c80aa815300e405443b18b220ec2087c03b021d030602480c08b67163c2d9411d8096047208fc04b023d048e02581228243012c09040bf809202fa05cc049017102ee02480ba815b00e4056411b8096046a2d8c58f0b6116be2c785ae837700f40dd41c3807a070a0dfc03d037d070601e81c0877b00fc1de43518e5a0d4239fc7270e7d1cf6393873c8e731c9c39c47378e4e1cda66ec71f19b94bbe38f92eea3631cac8d852ff8c5a4bfa939c72b24e54936026924ca41f00fc907533b8a1e) (ReplayFast.packedGroup 6 0x545601e803904b5350e30586b30b261a7412c82552972350aa89c0cd01060272a17c593285d351606b80c91b79350e17481be9a83163c6a28d431a815446a888dd5058a3732a88c2c705923912a87ce59058e373aa86c1f103d638faa85c037006a391aa84c3ed07d23a7a94ec1a52539541ea83817902ce3722a83cdd502c6382aa82c0cd01aa366a184c7870611540e01980371bad53f6a7e8d9502ee3752a7ec17929f9540600d8061015134ce300860908c234cc6f054ff85c2530a6d8c045008236c2a7ec17d1b050a1e3378286a9f753ec73c81e71cc953ee0fa81eb1ca9134e1f984d2a9f31e5c08a4d338b1e378c6ed8dd11b9e19bc6ec84470b4234caa7bce2d02c63832a7ac66126c953ce43287f1068953c61318dc4a9ab19bc73a4b378b1e2cda965c115259613da59bcb3729aa2cae2df85c3165553be9018063297153ae09d94eaa9db4ae405847758eea0652a75c0ef021d530e2c994c2a9d33a1c3828ebaa9cf47743e754e59d0639fc2138d90a9c7008405454e19c0e38041648dc8a9bf04a408a54dd81a64b0aa6dc047008637caa6cc021021d535ea6b86ff0e023a12a6bce8b0e063afaa6ac58f166a16e459654d3868a17cc292520f8b2608140df42a1854219f2464d4a5241d134e2c7859109a60f52143c263050d230646288c900f922fe45f88c100f952e601d94b8967b394c6f182c91d152cde2c78b2f965e2cf42db8b36a9a3163c03380650bb1533e7618e3d02d205eca5d8e1f1bc6018c90154cda99a367c0bb8ddea99b05ec0bf8d82a9773b0c0b494baa9971db4a5454c9a6ba0a12a63ceb90ce239e2a62c1db0621530e10181bea9831b142ca82cca97f38a471082c91b9537ee7578ebd098637eaa5ec2910cf147a622491e8a977387c761817b02fe378c6d294b981e252de044922ea96b163ca59c07900ee1762a58c69d0e6d52be41e92810681498e1fa92628edf1dbc27b54ad864220bc27d47f98ff211caa55c1ab0581498e0ff92628fff1ffc41654a98f46066aa53c1fd03b906ee0d381baa94b1b342aa54a381c247c2a50c5b3270616ba843d0871e5205ac805549f8c66096a88bcf61222e08cc89f549d81b64ddaa4dc4090a8e14ca922c6b52489089e307822704522252a4cc587033e0684a4a85d1292f19fc1cd871aa92b479c03e85d30e35524e08d84e8a92319342e38676a91f12d421a84b2a8031204a0050bda65a14ec85e548d86da49ba9b1c6c926c51a06943867f8d0217dc33f48898b1a2222a45c66b08a1491629b84152489522624484e6a90f0f3c37a84e6a8071bb4a0154858d6e03cc159935aa9070ecc2cb54818b8e4b8aa01c72d280551fe1b882e681eb158c07a547d881e1182a3dc563265151e63149232a8ef193c927547590c21ed2a39c56b271d1a5e4328696a8e315b49c7546f8ada49c2a36c5670e9551ae10281c2a8d30aac3b95467895e12c4353848728cb4d6c38b546386e61cea242c6a7090a1c4ca30c3f90779517e15886b6a8bb084c93b545b8c5e4fbaa2cc1a703b14e5e35a82bd272e0d42a2bc6a905cd51562b184e6836f097412c81b7044200b242ec5b70b2d1f7e3b181cf10ba1f7c17d54158ba6017c03e470d8e1a1c2435b521387aa0f44909941481f303ec07c86b6a87b021c06c91f1015250cc05c93d5880a197ca1e521d8276043c368811b243a0aec35b44438bee181421e443b8bb24f542ef4437888617f421d4433886e10cc30852d181aa4b4423942bd857a089c1a8545382060c643f3878ca8a303544108473088a50caa27c03101a21d7aa26c5ab09b20f52a25c0cd0062010c07487690f0e51260bb8104a56f03ac0b1810480b7016c02b8053256e13daa23c71107f6176a404c3f90c560ef23e5c8090f3111a61cf83b688c7118c23442878ed61f2c143544587ea0f5a9a3c409268d510e32d8872a8831a6435384b2a87f17dc302843ea87b18cc9f34d438b6e350a3d7c7110bb91dee042877a8e7f1b3c39f41d3834a014402987b30fce1ebc0e9831f0b7206d2a1dc49509461adaa1cd27d0d2d50de0748104835306a40df43098206002404e42ff86120bfc35b48418f022102a1ac08901511df604080b3013e4abc3be40b5810202d2a19c08701b202eaa18c6b30d4a0c42a17c201037d50b610181bca4d700fc935400fa4ce01743cb8809022e003c1e2542b8da213bc25a54298192031c86d5427810a02ca7cbc0d501963e5aa12c3eb1d71508e7558e610b423afaa10c303024148c61f89230a83f06940d951cd848e06f215cc72d05724732a0ec09b031d506e06f80aca83304f4090541781b602faa0ac6570c21504e044815aa823023c0ad540f8c924b9aa06c7d1059d204e15593c29017204c405540b880210c2a04d267105a13ea9f6c6ed27d9501e07b811ca80b18c439c540385721ada9f6c6cb27d9500636886b6a7ff18c49fec3750e714fee0d886c50b314fe615592bca7ef17cc1a353f5864a0ac490a53f38d1a4b9a9f8c35910f14f8e37693e2a7df1b3c1b98738a7db0ca438b53eb865e497a9e0d3c10689179e2f38734a7d3086c12c53e7843618429f2c1b105994f8e364832f0e2d4d8e3739362a7c31d8439a53df8f8e1f8c19153b586be054c9da448b89160d429eec507279d4f6e1af8b40a7b317bc28f53c58d8618949e25211a4be))) (q (q (ReplayFast.packedGroup 6 0x101431588ad266e10faafec4010bea21949408839134157ee3b28522abf3022405555f7853e57d6316867ca8af085415781cf0fbb0bdc133922b0fb94e4e34c9456843b08749c9465d8ad61972af9c61d0d821662923c6b5056e491c29b55f1882a00b2247c48f082614baaf7c6510aca119aaf6c62d2bd7087c12a55d9a6b20af299ac1cf266a5762a79c2150c8a1c94a7955e98416177aaf3c61f0b1606c4108836110c21ed48df527f839e49fcaf2c5b90ec5578e10d862d0c2157861fa83d0a8f71224a3d53598046009c0ad4883880214ec9ac473d8e7a17f444155df8e42192410a88650fe220e41a386950a4951d6141821128ea08eaaeec09b06c23ca2aedd2f911231eec44855d98b6e1d8aa2ec2ad06aa5172aebc6c50fe21fbc96f87d10b321c0416644c58b1613122e2c6ff0b8955762c6955cab97082c0df5553825e554aaa8c1392aa152b609c94aca82b1744a0a400f8086003a245c72d091547d62c691f4a3e716348f955c387c2572a1dbc3e7076d488609792209a8717e46a14005808e0012242c4950909514e0989452a073013c81c51b3880246caa93c3ef2b8515860428560a89717e4a9354478252512a90ec0ef24394ed610594468fbf1b8c3ef51a98a7e4ed28bbd17723514b662fc92d8abab0abca2e55d38caa574aae7c12d2b9d55f61f7957cab7704c4add547f864a51faaa2c1312a89553e065954eaa9b032caa655a188265682a0fc1e5283d52de01c94b6a89304bca24477d818a1df23d7c20b0f5d565e10295d0aa87102cacb51cf8216473a182c13b0609544e1029542a9bf082ca6f54ed82ca544a444c643111151361fd944c816b031405a51cd84024732a14c0cb28513e5e06b8f96a84304fca1053458aca4d1243ac12710e921be36d886e84df07ec13752378e4a48da3e1c0c9051253b43e155cd81b2573299bc087266d51660fc9458a7170fc49c546a38bf61a8a912c3f12449485e01e9216aba71bbca5053e985224fa2946c6e724b5208e2ae85228fb3081c94644f990e21f6417b44f589ea016427c45c587ce19ac2e292c7104620b2ae8c3f90bb5573e26180ed022d573604394330cbe02e2ae5c0470986003e007800500021e5c08b55c9808604b43b655c78bfa119aae2c65f08c9570e0fb95c182721db2abec1392af956fe070959aab7b03749bb51b9a37211caaddc2c9021156e69c485d4ab6f17dc3038254ab6b1f243d255b3805606f294dc651080a18ac30842fb855e0bec94d92768fff0f9421183b78ffe0eda9ccc72d273156c62f985ed103249f4228866b0b4509b613695af81ba3fda216c3ff085951fe158947e8aab1b1c2aa5269a6fa0aac93455ad8d3e1a9c38b44d189d21bac26884e6ab572f8c5ea855917dd044ea1380ed022509a631f8268ab5315ac2b68bc6ab4f0acc1b491c6ab2b565421c55a3827a568c08e8491892214ba42ec61510b9569606d934cab4704f407d94070a6956860128029091e056429a559f86ae0d02acec0df2b3702248f855998c5608249358438ab2f028c1108096ab2b18cc8f88436a21306c48845437824e50daac9c13f0606046a27dc70309f5564604080c5013d09061208610ab1f0e7c1ee83b68eeb1dd404f558d87e601f2aa7c0852a9d557e0b2803101aa04a4aaf558ba4ce20b4ac4c6ff09f955f638284fca857020cabe425d87f65622129c2530bfe09728e7c021003a0054013942a8227473c0895589829615caac3c2b7242956160bb8309833a0c243d047ff8ffe13daa6fc14d0e220cea3cad4df0f2a066aac1c3f507a956063358478aaff10d4054484181be02a22b0c0cb0896147405988410ac155f60688427013d55ee041809eaa6f04bca9b557987be0f12abbc4830a6955d61f983d0aae71e1cab8c7a1033954de0749536aadf021c06c80a8860b03bc08e42fd860a0bf435b556da86a03c4044934702b555ae10291fcaad3120c29849439286250403e55678112178aab2c015003a01f2ab1c013003601f2ab0c3df088e11ca184d2af0611557e021819287530ea41de555d90e221542d3555b821e1b2407955598416176aaabc2df26b54ade09792b681fb03f42418160aaab0b7c900408b81160234308554989ae5522aa9c033033a1e843d187870eda001c082555189fa20be4178322837707e40dd554f889202caa8ec0332a395536040842701410a8631682a0aa9715449a055498282501a99bc0d923e115ce01c80df00f909d62b9933684db09b413a8610aa8f01440298703064220bc963554581d60b24081554387f2177aaa0c14109ae0472a9fc0452a7b1dac3f3831881f7137c07d811ca58303dc960553b88ba0f42a9cc4810a061b2425a4005900a499c00283c4a997034ca65553782f648860ca9221020921f643e8ed902ce3b929fec6310d3a4ff2a8cd51902fa059c6c355278c16164ca9380a900e603840df8254aa6b130c6fe5533a41a09baa98c08f245d52dea8094b6aa4f182ca93552f8652530aa96c04b009a50c2a95d5111c8639f41658dd2aa53031c6de552784b650bc12c55258cde38c2a91c6b10d3a0ecc25a4c918b423242a90c12701d2044aa86c5b71a195426a848ea707ca3ae2978d50d25e2394aa0fc2cb283d547e09b812f1bb95476933878b0209546e06c80870171546670581651b29545e73e817d1b21) (ReplayFast.packedGroup 6 0x1afc16782f92cea00cc074804317da054c23f8011286d328e651815315e1325eb1b874d0bc20d4c36c8c97062e1afcb7687ef276e2fb4b74815316315bb631682af0e4a1f443ed82cf05f2040408885e92dc6155c973833f2d9117a669e92e70bd2191c95e8d2d08fa348ab71c48109fe13a427586990dea489425a4c97992e5ba4651563786a6120c2a29637276e0544b0a8534ac6f18b43a685e10db24a0444f96370ac60cfcb6f56378a8a120c29796158c0a57da8ecc5e12dc534be3a68647192e35346984ca78a7a054c619c40118321a4429245e18ea20dcc2f086b90d7a1afc2a887370c52329a2f0c3751866178260cc15304261c9420086271a5d17862f0869108f60dcc3a88353055e51e460c8317294a154436692330c26476461f8adb08fa054c61b834109fe1fbc25987d12ccd47663a8872504265754b4b87f31a962cb4681876502a614f42008d2f9a5e57f260cc72515da306464f94a52466054c10995d51916184c3f9853d080257f43b28d2f8e86148a2f0c6d906a60abc2f083730ea251e48ec94a52c2a30fc56d8c2b02a634bab0ac7512baa5a5c3f98d4b165a340c3b2934582a6324a8eccaed193e52940a98c8b1a5f58dc649c53d2c2930ce1ba83731a5e11ec34896ef0ea20d4c9a28c9318662d64323875106a60abc39282132baa35343f894a52c4a340a649c7251832324ca5282132baa191c64596250fe134beb778353055e1b64b3a889706e6152491a85fd256a34bc8f087510db230ccb784d2f8c8e4b9c2ab91d898671d441578c332dda34bab78cc992dca324ab77c62924695bb66a695d48bdf054c2f74d4d83621884aeb42cd8fde1f446518c43062e0b340d88d4cadd74edcaea815318855ba6323855d25cd5b9e2c58ac8adcb191c2af92e6ad9f30d4b678cf4adc70cf41bc56e18aca1612b6fd3132d924b9ab67c2132d9e5ac2b64c6492d915b76b638386ada35b441ce56db9e9643840b2909aadb3086c13e56d78bfa181433c5391a7221fcab6ac751195d5b4eab7827cada301cc038833aad97084c58f96cb19f15b3e3b3962aad9b18ac19f56cb8c4e026cb58835b0ece08ea9b7c5b526dd5b263238c5ead8f18b419f5223a4460e72a1cc58d28721d8a2d7d27d0ec50f362e486f50c9a0f342d756c58c76191c5e756c386c20844141962aad075a0cb3b55ff842a0d6c04d828324ee1d9caff56c1842a5aea9f3c65f27cd5afe10a861d2d755ace8ee8878acf75acc39b561d8ae2103cb0e967aad7b18b433c56bba4f649dab5cc35d277a49ee93d8734ad6f1f4416656b5840e4862220c03f00721102a06d40d11155ace34f852ead630d6caea42f7839e1fbc3ed82f6a7b3009c0ac41999116221495e883327b1065e0cb805103315abe07c8122ad5b55bc12b56ab8db2073c3b1870105ed179e8e087610bce49dab54c5bf256348dc9588762ad4f0854b4956a58e4a084cb12c3ff2c495a8e0ff81dead430a5c99f562d86b6084c30d962cad3f185414193fb25f64be2b4ec08910815a6e0d893fb05a71f4c16954e7855a084c0d8834529ce0b4ab4cc6212d2f0ab41aa945d0362575ab4ad1dd108d5a4e32583ff10c159462019650ad23181c12c55f1891e57c4297568f8c5a0962a79c58d29e55a3606d80baad1750cc13e43778d9e18c41bb8738ad071814b415689ac1e19f2b43c6290e6d5a160d682cc85af0b5c35b5683891215bc29b568182c6409232bc03d00760bb21e7c3cf0dea195ca5047bd8b1a19140e787bcaceb1c948e09674a5d71bdc9755663acc659cab3fd1d725ad578e32995e2acfb0fd4274567b8ae24972b3cc69d0e7159de2b7924eaceb597443856738c5658bab38c1831df151a636c9468acdf19542d753e78c624ff49f3566d8de2139ab35c62b0a8e59a6204843eaccf040416756658b1a190c2018864802300443c55663a66e1192b30c08b0155597e30486b6ac5b58b41a25247856a491ab2ec5f10d2649da365c6ed0d960ca438c565b82d63c72b2cc65f08cd595e62385b71891595637485aeaca70ffc43253718c46192c9b856518c962192b27c04d009e16cab26c1cf10d1069e0d381da8eeb020c06681650ee9592e20785650a654c1e014802b260d10b6236842cac9348f43b1563d881258f2b23c6210b2d591624486b6a913158ca44564382a20d12b20c5250be60d0ab1fc16510f9534e41991dd29a558f62b2865f08c117be29285ef257958ee0a98beea47f099c91f85a4ac73195437785b0ac6f1c9441b883d257a4a042f88346a8a31db4a285635807a00e4129549b8ace526ab19c02500520562b18c3f70b0158be202843eac5b1a4c43253f98db24fe2b15c09b0c4e08eab14c3ff0861589e8138f5f02ee43b2b12c62710c9588e0c1818521d9433e17990ceac43087c159836f06a135e62018526844f089c92283509adf35e46b185b91add587e2e18d72ac3b1a9c29b561b97fe2e740e78b7489f3163437181cf09f1586684f90e502ca3d4ab0bc17902fa3bbab0ac4010a49584e04580a8ac1f0384056560d8bee181421c560bac1658340bd960ea4870094921561180ba2094239560fac1a05bc83b560d9fce05a47fc560ba1ba405c0b19096ac13407c84f816b1ea5581e2db8d76ac0b050408e56038b7e3582b00c095011210faa3ac09b28e957fe30d823a915b)) (q (ReplayFast.packedGroup 6 0x5bce14f968eade315a418256ef8a1e4f32b76c53d0c4e026c8d9530b89064c2a945c48125154a760f2929c837709140dd56eb8242046c37580f88c5318a4b72c6c70e6d5b8e1fb803f009203743ec56df849256fab69c5452ad21604b67c14324055b2e05580ad2bf2583ca0d802100e2043cb0551df8136189c8ef56c9a4361d8ab5cc839101e502a114c0ab2bf208a41a856b7804201c408756ada78a0d8c0d896b7111559fe23e855925ad502e29e940aa9db194c10d82912cfd4b1696294ecad0b5b4c12c567fad5a09f2b3dc559217959d6315867cacdf03a4a8e562382ee588ab29c6dd2dc94fee31093fa8f5f0fec3d753ef8c524fba934c6c324d154fe01a953ea9070cc4a41473d851a1cf2b0ac0730bbd4c0631093fb03624c02af1c5b91ac90bde15782f7254557562b385492baa1cdcb3d86990c0a51b2aeac5670bee17f4a3686a70a5d475610a91d52545493e2b5924eab3f4f0c3b855998c0a14baa5ec6ef2cdd526e204949b0a8e193c3159601087e19f4afb94a28be320dc41e92bd250217c41a254878c5619dcacc867ca907081417254638c4a5ae29fbc56726514f9e32795f68e7f08041ce462f8c5e1cfa367c6cf28c54b2e31193428ecf1d9c8df473f86e61cfa951c2af260947662b59476859b06b41664d93874e0ef2635d1c1106a31aa6a8c789286d35363168653297934d63288464985f18646174d318c8e5892584c6230c3a2c22697c5b52905343e09692ca88e311c422842178da212bc25983bb042d341e0a9959e994f12cc25b8ca38a1a0ef2635d3f70a4d317e3119652986b0ecc2ce4c198c9a57da607c3bd096d294e14f88ad8c5a4c5244fc7250c92085443247cf8d7a0abc18b81b128ba0d54b5b87ee8e871c9c9f34583add21574b3f4217821a01f2008ca530022085a166c5b50d7a187c2cc401194a61d340088ad082bf15745e9401180220d6c529874d0e820cf417896dd16b90046529874d15a21d0419e82f1002218ac19f8386802300443a68a53059a35440af86d9055e0bc42c186512bee2d7452982cd0e9a35443f987650e86329c5e1474394a60b3460c45e989fe15a42bf45838e9a1c943f887f3250217a496f8765113e13fc2c185390e8630d43168cf9035a2fb40a996e919ea34c4200858b0d7a187c2cc95df0b6a113462f4743a502227c3f987650fe21d0c2ab92e71786191c6538d2c8e8708b42c3941b1786026c6538f611b2634b43a196a48b07160c2ab92e71786191cb648d2d2d8e329c61a42cd94a61d3436c82af23c20b34a3d862b23620cfc0a8834123865b7a166c4830a8a294c3a686d9059a1f3c44b91c1276e054429a961516b91f3e8f084830a8a1cac5ae9615256a14bc2ab92e72dbe190432395e30b1e34d2166d1e109061514529874d0db25754940889f059a17f48ec852e859b5754940889f23c2294c3a686d923b21b642a2848323c2057c529874d05e214bc2c1860519465754940889f045a5b3cb7296ca82bf294c3a68ad114a61d3436c8b8b062e1afc3e78d511a0e18ac19f854f059a34bc32895f71886057c60742cd9a0e1b643a68a530f9e2e2c18b86bf1aa218ac19f854f055e1fbc3e887db05f2044416781010e4a08b46a68d0f059a31ac0afc15f1159341e36c874d14a62e2c18b86bf0f9e35446838d2f0ca257dc5ae4d51a76e054c5f64d2f8fde4a0444f96ed1869341e35f8a530e9a0abc11695d51a9a1fcc3b282cd194e341a687d281113e34bc2f492e70aae5b8a3e7c5450db200443a68a5317161afc18b82af0906343c5ae8d5119f21f3cb424d51912647749db927902a217b4298855725cd343e36c874d14a62e2c8f086bf062e0abcaea8d2f0fde4a043e887db113e0b3c17c92e7020204442ab96e3262533e614f8c97ab6e57da619c6cd24dd294e008954a8e7b086c12a45e18a921cf223fd22509d9057e2ab8452802311fc008874d0bc2325c8f096eb00221d342f0837102be2d722f5d281113e1fcc3b2847d0ab64b9c2f5852682bf1d342f08ad10bc21d340088c9723c2057c2ab9281113e1b649738bed0bd61fcc3b28a5302a60e3429185390b11294e940889f0db2004464b815f0aae4b9c2f5856904261fcc3b291e10e9a17841a985110a1a30640a9852323c614f423e8a5114a633e4943933e98331d345f6415f8e9a178456887f30eca1fc493e91e10ca20d4c0af848109fe521c2c3857f073214e42a793150cfe17f42da846125460efc4378d511832343a0afc7f30eca47841a996750a72153c5f6815302be30cc67c5675871a161264bc74d0bc21b641578c972cea5bae1a995d506e25bac56f56758e9a4a0444f96ef0fe61d9439285e92cea155c97385eb0c8e5b2469681530a4614f4b668cf4aceb13fcb3a4c3598865ba461a56ef96325ba45935675871a161a2c1c4ff09021b442c184b3095e067c085811b09d258de27586f5244917a6940889f0fde1d3469e85e925ce1af43238d30992f1d342f08353192e57541b88b5c992f4a0444f874d0bc21b648ec8545192e13fc2bf4c978bc22f4c2f08c96a3b3155c973864717a5328e13f867c992f4a0444f86d92dca2f82008c01108ff178410bc74d0ea23012008c5e1067a004432895f706f100463a685e106a61b6415791d92c6e325c44c88970fa21f6c8e093b724f2086410b8ca3062e) (q (ReplayFast.packedGroup 6 0x1ce4a67cd6b0362314aa3fc60b0bf20e3c12a432d8b1e0cb2914c6e10b49472ebca858f0baa4fac1824d47a5c6580a195c2c517190c76195831d1a731a94b80432d995216dc656431d863a301c30486b10b1e1754b018ebf1a721d4c1968e3d0afa15ec761852f0a7e356a196d603065934e639787e9aeee301a195c31d0e5e301c2c7832f0baa580c75f97772c060cac71e8753065b163c2c8850d09fe0f5475886010c122abc5558d751a8e52ec1e1857708c234e2195c39b298d0c76603858f09e648a418e87e906560cbc192832d0baa51fc01f8591239601d40d083bd0a9e533a8e5c6090d62472c6f184ab24024d6c76185352aca150429f83bb19fd472e358869d0202472c2a784b2a8ff1cbcbbb51cba8fe387ca1a8da5030605dc8e5547f82da058c8e5ce9b072e38f23f4c4f30d4a1a7438b87e9063a13cc9148c070d62163c2c985910d3a17548e584b32a8e153ca3f81bea3971ac42c884ab29d63b0ca188381249a01ec03b83bd2406472c569853f17dd551e3978b3d2ee91fa627993ed0fd12ab61b881bc8fd30c7427986b10d66164c2c8869d155a1fa417582e909660dc42a781bd28ff01ec1de4aad8b1e17549148c070b261a74a18838104de535c0ed8c791cf207e4141947f18a11fa62c785d509e648a418e84ab1d861cbca96803f180e1824a6b9777297614fc71e8d5b256a568a18ecc070ea62ab419282c309e648a417895471d4e3a2c1f38139063a1fa441884fcaa8f2ab4279858f27da1752556c4f32452551c5565795a8620e04bca554789e61a9435886b30d3a530c177831129d612d2914cc070d3a16d49149602955b542c27982f10d4a163c34e97970e2e17547458e5329ae07bc5568ea702720f9caa39226af2f1cbc60386b10b1e1a7419785d50ea65dd4bbb8365095e12d474d85452aaa0dec6ad8e1f02a633a2b7ac5392de95356a6a8ec2af2b07fc92657938b1e5e4603a80730bb15cae2c785912e55580e2c79602acaf163cb2b5603ac06170c2db8d74ac07163cb018d68af17182c2fc858f0b265e2a122c593048a5e3e10081bcaa4b38f4a928e24af1b06c4626578baa6650c2bc4ce4f0b2a3a8abc3c6b10d3a5e161fb84b2a58b38b46cb8e0d019a04bc96257838b1e1754352869d073a5e0638b83fb25655dfea6b8c02aa6303dca9853758d4a163c34e85d503fe4dd42ec577d8d4a1a7438a53db9d361ce49ed8d7aa9e353c4732569f84225a7abbdc62b08715de665a8ca90b7232b2bbbcb450ea62d1abbaccb70ea632d2bb9c74d0e9e300abb8c4012bcd571e2fb95c6aedf23cc1b089beaedb0d8c1b388c0a81b503439a576b8dce51b2af8c5d10ba601f28cfc15d02b2120c01195f09faf46847eb8449233d5d96328804f00921014232564f8caa1bbcb2756d388fa160ab2ac6510bfa19daab5c3f308c149162e396548bc300f4ab5415783fa07620aacbad02aa30142ab836d0bc10556bb59763175a301c2ab96d302ae24b4497848902aa4914b2f41578dd65d920aac92f02aa24b40ab922f09124e64a2a576baec6301c8f0976997ba157c5e756d38da251562a2930b09fe5b4ca2a84b0aecf1514ab457658e9a300ab69c4ff2da5515627f80f528f612241d4807907e2480ca2a84b2a4db18cc936576386fe2eb2bb0c6052615563605480ad0c5a022a9e4c0ef27914e6e027958c8883183c2ff8440a7230d6c04d939127355d7e0f994dca7370d6c9cd42678c8a099aba6d2f50eca14fc0a984012e995d761b9954aaeb7084c1ad8723268a189c34895fcaeb30db4aa54c6b8c4a0d9c39a45eb8ab611f42f58c6b068e225c2f6c5ed25cd324e4428833192535e623e8d78acb31014b2c4537890614dababc2ad0d865aea91cc6e12471597e395965f0a6d5d5636d92e6aea71b8c17b5751a386594a9cec35702a64e72ba7c3d10b655d36312835d0426149434286952d755d2e34886830d121a4c8d557498b1e176aba3c88d25be4fea97ac35d0c4a084c3f9888f0a7e054c39a868706890eae2d985b107565782133d2a3039e4bd4133574584160ceaba1c6d128b207640fe82e6ae8308140de52398c8648e2411c40310455cfe2a0862326f95cf6044802cac8b1cacb22573b86ea4d02a45c643078616343b891b5247a2054a458888ae731b4401e803b05d55cde3279260ae6b1a5429057338b5e20e2b98c29f192e57dc05180a50cfe181432695972b295cbe1ae8ae0ae5b1934a50572b87ea0f4ab8cc58b2e314fa631693e8ad4f1c94b5357298c565c9e204854708715c961b48386ae470da41a857218c1e10e2b8fc1d90662488a7e9cf9d0af63f4ab8ecb3b18322b82b8dc65108c13326664801119c54b5609b80d525a95c66310923aae2f0e3c33f54558d3e1a64a2a5715842a4fcab89c0f102b1499609a819d24ca0c62af7c40f2bdd5c463198438a27b2ec41be8b74a25744f47e18263225547962ab91e4ae1f14dc2bc8534aca315745e85647842a59428f5c53f06be47aa135c26b2c8d4fce390864707fe21943f8889b27e649dab86c7ad0fc95c2e2db8bfcae1316dc44453718a824dc2b83c6750c2146b68d68579044d5c16327946ca397151c8e54d638ea2358a9bfc55b26fd5c0e2df85b71acd5c0628796ff8d921c5ab7ec8851126503ab7dc65b08c15be623096f787e60f52b7ac3b3095d) (ReplayFast.packedGroup 6 0x398472d8db107ce532a47cc32b0e0e163c2c981cf1ac223e41a5836906d60e346568b3b038231240d88e411c42380413181651b5e4cdc6c548f98b1e0c7412f8a3f0396182c35985f90d3a1ce41ce83511aee527459d88f91cd6098c6db48f983961acc2c7869d06ca0d9c6568c4905ce06e46a1432b8e0e097c0e5831d0d4a182c35985f90b1e1a741958a3f039e0e2c1c9873906a235dc59d8cb105e623e46ba87150e2e5e0c960829f1bde0d9c6244cb19cfa38a40bc95172972374a47cc58f16761acc305835103960c7434e82f3062e32b49d293c9297237bc6f3817d1b090cae2c78593063a07840e58e5711f20e2c1c98c0b1cb2072c72b86a50d661a7438a9783053e5e3c173832b1c7d23e637e87010e063994bcd8e60916b52e4030959a90f71acc305835103961a7457993a511f252e23aac2c329de543a383c31d04be0e1a196ce7d1d361c0cbcb83fb1d25072e1c7838903960cb474d869d0bf21ce497484f306260c74300860b0b1e19e473c8755066a0cc445a8255035a531c6b28d7b18061b04af9884910f6332c6b68706916b164c0de8e530462578c626475583960cb473c83891d360c7452c8e650d3a17e439c860b0b1e530c72982550462533c6248c2106fa073c608432d87120c7452c81cb0c02182c2fc858f065a22d41c786791afe35c46658335039e530c71f82550ea931c6371864528ad22d61c7832d0d3a17e41c487390396180430585930cf235fca3f8c75066e0cd41be81bf1962339412a83590eaa3912196c69d0bf20e2439c860b0b261984b0188b5066e0cd40df832d18e20df49ed8255259219b473553db8d3a17e439c88b5051a4b243358e90865b580c19a832d0b260cdc0df869d0bf20e2439c88b5071e182c2fc82552cae4f6c1b18e6aa8ff22d46bd53db8506595a638c58f18e231d42db8c6ca5d30e249ed81cb0d3a1a9438992e91afe0c7452c8e650bf2163c39c947f1aea1d4c6bb8ccf039e31ea6bacd75199a073c63c547f83963a6c18e8a5906fa1404a3f854f29c6578e628875318a5538e300860b0bf20a34b42547f83963a6c358869d09663b0ca7f873328fe314a9edc1cb0d3a1a9438992e91afe0c7452c8e650bf2163c6b88ccb039e31d41be8ce507124f6aa68c1771b494ba60e592e8a96b143c43b4a9b953638baa12c445244935feb01858f1806578c6b84207840e182435885f90d3a10fc25980e124310fbe6bf83ef07da3aca6bfd4251d7d34e675c85a11cbd2a6e71185a11c792a1e1f483ef1d4129662c78593294d28fe4f38a9b039e264a45ac58f1a7112f69ad854f29c5072e1c481ca85eb17e491941cb871e5dd419a920f03965344bc9820b296a49ac30585f90d3a1ce412a82f5097a39ac7488e450ce21d566b2978d196112f6a6792c91c9639043388d7a85eb0cd4358860b0d660d44901871c83975dd438886fd0b1e0c742c9820b03ba16d42fc869d0cc253c40e58339054a581cbd141cb863a1a9430086090d62163c0258049009e22d44f38a87153611942768a3f14b20f0c6bf8ea91cba36ec7558df307d6072c06584bd2b920bd445086c10ea95e8e39c9414a54f082c352858f0d3a4d9495394f0aeeb163cbba85d4af430d7c61445018a0233ac1b38b028a030d741ad8b46863b1404a3c831caf3f1eec11e5695a7f65a54a2e579daac647c2ad1d5a315e55e6e1fd9796988f311cbccc17702ca3722bcbc2092e915e3e2c9978eaf2b392c6c584271c8d5e2e6cb84291d3d1406280831d2eeb18042fc838f0cf9581e30085f9072a19f2a67d2c9299e32da964d2c906c60d7464355d18b1e082cae85547a91e0ef2a96cd951d1a109c74851cb9b1238941198e20a37b07fc0ed4c47a37a372a280c5010726551a280c501063a18042fc838b0cf91406b03952d23960c7435886b30d3a0b9c1bd839d04de0a8c14f8297054a14046238c5312de30746088c290c3a54ac10a835902765d5c74d92870a7249ac1fd84ae8a030c741ce826f06f6581ca9682f12eea54ac01d8305027612ec94383db0a025e2c1b1835519d55e2e7228e7d1d2607bc38194acaeeb1a74b0386b305ce2e32b03c31d0b26551c100829f0379551e18e94f18c0217e433e521f86e20e7218dd21f0635136e2c7859109b60f52974c6010bf24ba2a5dc54f0779472e2da831d1a8f18042fc867684df163c2c9826f28610c7634e8c07063a16d46a34d39ac0e35aa18ec5f924660c7469c8c0706f633ac8e5838b298d472e18e8d3923963a6c1ab8b469a73551c2c78d390ba9472ea5d8b8d2a8e1acc34e94f123960ba2a78c6b30b261a741b8974123960baaa5dd4f1071652ec9fe94f106e630746038e7905060e0462a54bba9e20c746038cb706e2314cbba831d168e2accaa3952d0d661a741cc824525c638f41758d7d29761284a6b54f1aa8e54b418e86b30d3a59e45598cb705d20b9cbca81b929e25e2c14e813b00fa0c149718d7d0a0a535aa78c31d0c162accaa3952d0d4a1acc2fc858f0b2639e412c838103b631ec18894f101de021c91757958d3a551c35982e7063a301c2c98c53037a0804bbac3811cf20a0c63d56798bf259e2aa3c31d180e17e42c7869d065e0c942ea96032a8e32dc39c8395298d551e1c49546ab472b840d88b32aa8f163c19785d5180e580c19294c31ca60c742fc869d28fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4f246f842019d3e0c4c35985930d3a1d7c161820101a2032c6cb8db9239a210c17345bb86260714352858f0d3a23e462c8df128620bcc62e8ea70e2a33042dd8cc498bb0c4c6108c591be20bcc47c805900aa0f6c35286010c121a74bcb8717028e3a7c3af83df05863a74100972b09a64ab262cc3db0d4a1a7462e4c2186261a9434e82e918420bcc6f88c5907b631765438ea72f2e1c5c26d8e9f07be3a7262cc31305d20e4c7168c591bae391c16481312a0607a402292670fca23e41914c59818e03346dc8d9718ab09cc04380c3017131262dc8ea6950f0f6c54383e3186b136c74e42e98d661a7412282e9285d30866eb813103d2391c0d282c903a21ec43f083188ebf07a4a178e47034a07443d887e10ebe38b46108c351bae04c418c4c35a85e391c3af8e2d184207a40d281d10f621f84a758df1025623e418f475f9d3e035409a8e47034a542c0f4804503a21ec43f0875f2a122b9c1904c21858650bc72382c518230e6474648f991f22b9e37e979707f61c0c75042019d3e07a4022831f0fc21f943d881d1000606949338e472a120f7c01e820123fa3a724f3c087294523e63808ea69087021c053432daee6358c6b3431d8d4a1a749ba8714853b16e42db8c02839719b46014085810a1a940e59700810b0cb418e80850c0217e434e88430e72333c33e829c90870c740428ccd11f20a744218cce91f30cb4a784843863a021466193fd06e60db46108c7f2d3232e2196c08507160c744f289e703961a9435985930d3a0cb438a8717108608242e8829f054a01f40de814705ce54ac63f432d863a1a742fc8739199e163c6638cc303961acc2c98ccd0b720cb414e829f054630840de836305ce31fa14ec31d199a1d4c6654085853a0e2c04248438d4a163c34e97810e291fa62c7859303f60772195c109008e0f8c9cf429d95ce182c300832b03960c7435285f90d3a0a7413e85010e2a19e4605844d8ea6301a14ec085053a0cac421844d06fa0e343f48ae70c1618041958745053a02140e5831d0d661a741bc933705d64f2451f88f918222c0c5998ae113261b04a31853924e53046573808506a62ecc5fc8b5f055e18743608213239605a4b5d47e9810a210c608444d871a11343f48c1186e22e323f4c1cb0d4a18042fc85930d3a0704ba082e30e2a19e471e93371bc653443f44ae7853a3032421c32b10860df45d948f9947e09e447c4a3f8076164c2c8808f01e200b24c9d63b15a5210e19582c3067a0a74042837903961a94b80831d0586210c22681cb0b1e175474583171815210e30085f90cf259d4907850129d91f3618b8c02889b072c35285f90d3a16d422687151afd0cae042831d06560dac1c3470784265aea195c7cd0b1e164c18e81e10656072c352869d108631543838e431c7e0c5c1798c790e2e37a40a085070241210e042831d2e491f361958c11053a31ec636861d0d8202141a985f90b2606b40e0836918b22b9c15782132d7649dc29f85410fe231a462e92df186a5c9a3abc16902c6503214ec08506e60a72383cc6d0362304214ec707039602141c68e2927fa164c0e08b8d07160db4155832b0b1e0a7437e87570baa35fc74547578396390c73381ed01a61cbc33082890f9a210c3ab4707810a0db40428b8d05560c5c14ec35307160e342c993fd03820c74300860b070e0a742da850104fa4cdc5af91cb0e0e338458186c50c4206c4b4d887b82ee362a383d69517f114062c7859303fe077214ec1cb0d4a17e434e8715089a33a46b48c511afe5a52042c32b0e0e0a740e5831d0d661a742808def010a4f241744085810a2e32280c085039639f418e86a50d66163c2c9869d05e639640ee91ef03fe0b9c74d87152ef102160e58e7d063a163c2c982c3062a140472c81dd03c209e48f691ef00ee07fc6db8e6b2a563a6c04292031c15021604287c30b6e2fe2280c1cb1cfa0c5c161831d0b260bcc6f78501023601dc09d81bf2a21140616181cb1cfa1a942c9869d01de544490781bf1d3601ec2d08e8f09b61c64605429d853a0cacb3c850106fa1d5465b8c8706be2bca3aac75506ca0d5c6754755968e0d64581450198f631541b28ae6853b0cac0e586b30d3a0b9c3aa869d0bf20a7443d850106be0d6c39c8c528a03140460883672eba31ea280c69d0bf20df461487390a0121ee43d8b0306fa2b9a43dc29d2e5e1a742fc8739168d0a7618e858f0d3a072c35982e723de0ba4b9c86010c1617e42c9859127fa06e414e82591a860d4443d827d010e042c01648f99c0637941798e0690f731ec62c835f15cd0a769fe81cb0d4a1a74146829f053a31ec63a875318f2146438b4755863a163c8f786010c16164c0328049132606f4146827c8e0f163c600432b8b1e164c18e825f03c2072c300860b0d6617e434e8707065623e472a8a3f0e7239641ce835110f6312412c80df286a1d54b3a857d1cbe398c33887331af51d560e58e570d66182c1a887550d4a1a7438b8e610e062abc65a94b9274931260e58e570d4a1a74ace8d8d046a06240c18e631b9e128438b8e610e06314243dc6b30c160d4472c8e550396395c2fc8c4904b21d5443d4c49ab3a2b8411a8d8c947f072c72b81f30b260d2c1b4836b071a380c0e08e231c7e04d4ad18593038238fc01a8e2302c605a40b28dcf1cc6363425084ab266e) (ReplayFast.packedGroup 6 0x3a741f984da81071d345f5400d8f3e065a003c2010003000c6eb800d1c5a050c2be8ea11d3e0fac00080ef29d6046cac982c3061639fc72d870303d25542000c0011c1a0034716857d1d4215e47528df1025a020c3cc883115ca0e4473f4001801a38b42be8ea11d3e0fac2bc80031bae182407881b3000e36e498580cb02ba07246f8812d000107260a1837b023500360018dd709423a8400683eb1d3d040e2ea80b5a6ca5c02006ce9f0006375c0818e0d094200340018dd7036636e40638ea103221a9430085f90d3a161c05a8df100021d7c753813b8e2619dc004c6ff13cd00060018dd7036636e409d882900121e440008114827713dc75040098082163c2c98829105a4ae43c89267023204540f182f10012077405881c71cb502d60018dd7036636e4020858f0b26012c09d9407297212ec2718d9710be3a74018882908921dbc40192b9078e02d40f1825f0392076c72d4103801a000c6eb81030aee3a7c75083eb01aa231c5728e7f08ee0514a7f8e472a162b9c6f880ef29d60b7c27b8e8d0976059c08f8193060e1402573c8c709fa13dc37f875f1d4d2b967508e9f07d61c0c27e49e78cd6300a463c82b2951217e2c784f509ee1bf438186ff07b631b473f4103820606442c3400d800600346eb48438d4a1ac43f0c04b009e13b23d8c0ed02291eb602493d68f2b000c6eb818102fe3a346cb88b506e253ba3afc58f0b2212ec26195831d3914060f28e5a863f03bc91742c781de5502143c5f929610806358869d095d06ce0248a3e8207000c2508dd6810703b43d88114801b04dc2508ea0800f3a940018dd709761ec41828df08007001c00180831c5a05e4746817b1d46003473680d3040239fca7b81031b2e04c41a5885f263a039c07b8ea51be21ec43ca4083801a39b41008e7f0d4a18042fc869d0106040c6cb80df000e000c30485f91d4610e44f34103800e000c0bb81831c5a0e3474640838afa3a7c75087170cfa19c43818c02801b001c001800d1b2e05dc0c18c111c5900361c98007000638b4a7b81792dbe3a32003c2011cfe04040f981ef1cda0ba472340039d3e080473f8131000637c4074800d1b2e020c081878b000e1eb406b87e11cda396c13787e88107080473f859305860b241638e471d1a09340e0400d800637c407480431d3e080473f8131020200cc2c980d1000e040c16182c91c8e0ba490781c11cda3a9ca84822d0cde4b0a003c0e900863a7c1008e7f026200cc2c785910f0a1e2c3c8926707b654241ef8e9d07aa12ec08b82f105e6140472d40039d3e080473f8131020200cc359858f0d3a012c42188c70fca1e2c61080071b7201043b487a90106391c17582c92a8a040c70680e7001a06cc0da809d1b2e08cc7368aeb00060c7c5738c48813b164c2c880392e79020e74f8c210066210c1008e7f0262001c6dc80410ed24abc463878b00960404300860b0bf2164c2c8803d05d239b404182c30206039c00480eb005a38340448d97013a08b4ba092171d4e19ec72d827d0cde098c5724083840204041748e6d008239fc09880330b260bbc90781c11cb63a9c1168286800f3a7c61088c70f16210c02582011cfe04c4019859318b239b40038e47007a54c470680eb02060b0c16382ef241e07047468e5b1d4e08b4126875f1b2e4abc0414007918e1e2c62c8e6d1d3e3084421804b040239fc0988033059255140818e0d000e0034a98876900721ea46cb8233036531661008e7f02020ba472395451c1a30d613995bc9843035c06a8c591cd9231e74f87ad118e035c06587e11cda36e472d8a8783f609c492648c780663a7c42182011cfe04c4463926691f355bc6cb48c7808a396c00382011cfe23e41778e470592231a47cc1010d66163c34e82c305d6514c17891ee90870f6c1f583df186a3a82041c083019e02722ddc7a10f0e56ea23bc0450b76296472d420184021ea401987931cb601143f0838f1cda079c1c88e2d025e2a1c12f82631b72546c23b83910f26396c1c78e6d03ce011447c80331b2e210c9624477871e39b43c98e5b0066011410087a90fc2079c1c88e2d025e3a7c47c8a8704c636e412f86710eda208423b9356950f3a7c33888f926a1279e0b781851c1a50d46cb48438b2608b4119942d1c8d1f8674f859301ae032c0688e6d1b72365c42191cd13ce3a34723822d283d0806100879386022962100ce5b0f2637c409382010066011447c8769071e1f8473648f987b6163c47c8e9e8f271e4c1c78e6c8f271e4c3f0c0d318411e4e72d81e70f2601143e280330fc231743b447e18b1e0f6c54387e11d4d31b6aac8ea698bb04bc610c3911c591e4e09f87931cb60114019858f04be0e3c73681e704c636e408d8021017201d406180db1c5a3a7c097876911f30faca848ea10e2255623f0d4f505111e4e18187928403164c02981e503ce391c7368245239a08046cb479385e21e4ca908df08f6312ec2c785910982132475096f71d391d7e02281eb0ed116ee02280431cb60c1c6f842019d1a060c3d0819d073638b2001cdd705e21fa472d86b30b1e1a74189800305d2073c72382eb05922baa001cc210ebe23e462e80031c5a038c0a1820080071d7c62e88f90b7607a4022859306421f843f287b103a2000c0d292671c8e03348e68d9698bb04d462cc3931c591d7e61082f105e6)) (q (ReplayFast.packedGroup 6 0x10d416384e7077a02b49fe874b10b219dc04285bdaee634f20e5c0df1c3a3abc75b81cb1d3211d46f0803302de3b0424e8435058e3af40568ec5026609341248e511cee07b433791e888eb1294255857e839705b40ba8de109563b02006c0df0b220034708800f077a02b41fc83f703963a440b681751bb612ac75a41cb9d663ae435286010bf2092437f8e710cf621640e5400f9c22037c352869d086a3ad40ba816f1d22376c252814308ea3ae41fc800f0e2e0c2a23aceb30c0216d437f926110ee300c33683991ce100362c78445244a010406584491c1e001c21a8ead02ea05bc7478dd9094a3aac1dd800d0dfa0c2c37f8eb0861718042fc858f0baa5e5c33e400d9d560fac0a1841901be163c0068eb1001e3a0409c84fd105a201c23c86610bb2078c1029267006a3922007c20b2aca555a006c6a50d3a16d438985b50c0249844f3400781be16441de80ad015201e401080070956043c756817506e23a3a003cdd902da0e347474003815e000430086090b1e001c006800f08ce489400186a50616029c358858f0002180430480af0112119c91284f10392037c054959d27fa16f43af877908ea1d2c04247799bc2061c1c68e9888eb163c000922508ea052c35286b109e2182429786011a7a156c514850f290e5dca3afcec11d5a13246fc45bd8c0218240578467178d0c2e00086090bf2164418597870a0310fc1de430b815e000430086090b1e119c912830b0007000c75b84491d5d0c2e000849d0b1e489435886a509ce0ca423a8001093a14e417a830a88eb11d46fd430b8c1617e4691830b06ce0d4c618839304b111d623a84bf098237ca23aceab099237da194c13d280d0c2e30085f90b1e346c68e8d230c3a1b0439a888d25be165c2da85b70b7219dc43b8c02801f003400380af000218043048e3b08ce38c4065844b001e12742c341c98b22022421a93ab2afd003e2c792251c5e372c71d8e37030a061c6c48e2b2dbe029c6f384c92c62163c91292091c5e372c358869d096613fc287800e814f012c07b809c801b001c00686b10d3a15ec05341178d4a5e5c1cd9700814f15e4259400d800e010400086090bf216446e58e31019600341fb849d09a655241de8e37241238bc6f38419087e58040c38449024e03a471580a71c4a041c4108472820f00cc2c987890eda041c0f181ed058606fc710400f8b1e347468d80e9024e16441de84191a42003c2dc878b0f2e38f408381172ba20c5c714400f9c62163c403800508ea078c2ed9524801b001c6e580af0002180430486b10b221a74007846507e20ef4259948f263a36240c1800c801f38c471983eb000e372c099830b0196000435286b10b1e1a749128e2f0892072404e80f709da379c2618d1b1a3a0b1c71e8a9b0b7216f4690800f0e320bc452c42c78d62164434e83f92a8d072600080071b9616446c481851c6e52ec1fc813b9c7a38cc71886a50c0217e434e813a800f02bc000803f0d4a180430485f90b221a7425280f10956001c0e482c71c6638dc718830b245e52e4b008d89077a062421483f907e238ac71e84651c5e55542248e290e321c14679430b9c6238cc05786010c12012c02788431bce11949448e2e858f03c425584a50d4a18242fc858f0b22050c90182c7077a10fcb0088b5297205641b7839127965cc42ea94d7126d0b1e0a192030956129405786a50c021824359858f0b26019c03d83f907e20eeca5c8465058e158ca03830b07020c94a62430b8c12180405784650b1e164c0ee8329071a0c2c6cc8ead03123a3a194c5f90c0219dc2c78ebb1b3a3acca118ebf085219ac685430b8bf2180433b86a50286480c9e5838d08ee0c2c6d283291b090c2e0c4830a88ef3b0c6fc83298dfe130c6a0430b9d2a3a446f784290892130c67642c78d4a1ac40ae837f06f615d49e484ec839303c425584a5008202bc30086090d62163c2c88ebd1d8214bc75b846707d6032c9128eaf089207241de94b707f2368c7628031085206242398e9910425554a938e88839303c42fc960102b500361a58e2a800f000400385570c1212ac05786010b1e119c9128003094a1ac42ab86a50b1e489427380f1007e17e42c985911c6e3aec7568143097e480c68d8d1d144a48bcb0083bd00f60fe476185a10b72398c69081dd06525df2003c001094a155c29c857e8007112c2278ea880031a9430086090d6217e40018dd700023a8c00381c91b72003470680f1058e3a9429784ff24663a7c21c84670e96112ca5b80852f1634f4677853f16090b1e0018dd7001a3834078800700023a8c30485f90af638b421c8795296e0b1a006c1c91b72001c0008ea3061615ec2698e2d1d3e3a740b4954f25720032185c0011d463a9428e86b10c12054429a81c91b72001c30085f90d3a3a7c23387370a1e112c2b08d2b0e9a34b2163cd97039236e400380011d46134c74f978b1d3a11243be41c9800e000475180031bae012451f8e0d039237c41638ea50af638b4094830b1b2e5e2c3ba430b8bf2000430484392add0b1e16380010bf2182421c80490006375c51f8e0d1d4605cc47c42c780023a8c02480031bae28fc706851d0bf2182421c86b10a6a55bcbc58b0683933a7c02480031bae28fc706800700023a8c01d80ef058e48bc752807f010e365cbc5817301a2027c3bc88252ac2) (ReplayFast.packedGroup 6 0x38c471e83ed0b1e035c23c88210f120414a1b81250262379c03e8e2909b607f454d8b34801f38c4024803f0c1217e42c98591001e38f409d83ed0cd6129424e8dcb058e38dc21f816f030e10640438dff1c5600b4a9896df01ce379c712812701ae010c0839330801f38c402486090bf2163c2c883f906160ef44648009094a127428185150e22372c71b843f246238a4019816f030e036499b8e2f241204c46ff8e2b282a08b4023933d2dbe4dd471094bf1c4a388c06b929c801316441fc83bd08320c2c37e88c91c62012435286010bf2163c34e8e330e2e0fac9b286610cfa03741039415086a04946c484fd01a24a52003c001000e00242de85f90c02000405a867710ee1a942bc874b010a0bd430486b10b224c2c2a783bd07e2139c00740b58b221de2007c461103900262de86010bf2002407183f9022e0c2c33e80b4801315fc10b86010c12012406d80092ade040c0439433266e521c05c8565001e0df40ae400f851a21dc007879518060e44a6b47958cd6531a004c5f90d3a180430486b10b2210fc1de8ca707f206cc43b86770f321e546cd8d9d001236923cac17303121e523ccc5f90c0219dc43b8eb51d86002475d40078002001c2dec79907ee232424e84a5058e180430485f90b1e19dc21f850f0af613fc985923108c250cc0e5c6a50c021d2c04285bd1b85001e00081cb000e16441fc83bd007e1a942c7869d06161c5c9b292a72eca2362003c001039618042fc88770cee217c17a8579166e3b0c00394d707360e5ca638e9b0e662cfa003cb17168615b4003485f8d4a18043a580850c1216442bf885f08c222d61f894ba90bf0bd443b81cb162e1d3458c481d8b1e0cb4bb98d3d1d7a3b1437f829d1ae5072e22286090bf2072c252849d058e10fc3cc850f286617e43008677166e37123ccc3f70ebf143c18541cb8b1e111491286010c1217e417a81cb00ea0fe443b8677166e371475c8eb1088e3b142bc8ec3286602fc21f8da5070a10a404297731619072e22286090bf2163c2c883bd0a9e10fc3cc80b50baa2cdca198dc481c737142fc86010cee21dc6df80091b79003637f8c0280070004001800d01c600040e5858f088a48943cc875f016b1a942c780b529691e662fc8601020619da0e5c58f088a48941fc81cb0f32351c59b47998d4a21623afc5d5166e072e75c84491d61038e2c78445244a38bc2248e30801b000c000875f001a38bc2c883f1077a10642c79231244a013c05786010c121ac434e8e3108ce134c2718e331bce0fac071948f297211dc6ff40e3883218242fc8d89087e564425587771aa2372a006c0af00021804304858f001a182430080af08ca00040e583f9007e1a942c788d90f32176c95392a100020fe42c785d911b218042fc926b01c619f23ccc0af0c02182c10481ff1cde397413e826315c5072e05786010c121e642328eb10c0217e42c781ca8f331804304858f0019072e58981cb16211e2e093966e8efb0f84ae0477b860e29623bcc3f929751d7e00183bf0c1218040578465158514061ae8734858f1ac42c8869d2f0a0ef20e5c5b70cee2c52077c67d0ba9001ebb980848007000430486b10006001c6ff80ef1c62032c0e58e370a6a05bc6e584a51c660fac163841908ee38bc224877c88ef032c2c79225088a11cc3bd881c858f38c405786010c1216441de807507e202b42328e2f27fa1d7a0e5c49d09560b1c09d40ef9bfe36246238173095638da003c0030002001c07784ab03960e3423b816d02d6365223bcd8302e237520e5cd87000203bc2558dc903061e52077c0af007e163c0e592250a02019c1ed83f907ee5e1c98c80e701de17e4304843f0c021a7439b94b50cee1de423b81731b0a36646ce84c31a1d11de35886a509da3ab423b8eba8ef31ac430485351c1e384470c875f889211d2280c6090bf2164428046cb825a130c3b74217807e1ac42c8807900ee018c038814b042e0ef20e5c6090c0202bc23286090bf216441f88500800f02bc00086010c12163c003800da44a48c42b48466800f0004001800d015e180430486b108ca072c7078007086a14d4756816f1bb212943bc41cb8006072c00085790af61ac430485350c0202bc232800d0ebe1e643654217842e1e2a3ccc6090c0202bc23287798206037c358860b0bf21a741dd84b302861cdc43b877929ae53fc1cb839b0bc60084ab18331021d1de669b853f1a55040e35286010bf2163c08146cb8c021a942fc858f0d96040e1fc81170cfa040a365c00d0c12180405784650ebe1b2c3bc478b8d621a741dd84b30286559408747799d761a9430086b10d3a4984259887729d613b423b46cb9d8600343048601015e11943af800f07be1b2c0f182c31d760cc474394e92aa11b2e70c86b10c1214d430586b32e461b2a3afc6b10c1214d406f85910d3a0ef405680a9096601e403d83f927fa0084087962108ea1b2c70c447588ea33d429f8cee8d971b2c0a98ba28d973b0c2c785931a4a349c2dc85a11a56398c36581dc88eb14f42a08d2c8397000423a80010396182430080af08ca00342c8875f0ef20fdc1de84190f16372470c81870f2b0e34705478b8f163ab475a80cb2a9e1e0c41295608f1705bc6ed8dd901960f7c3bed1b92a9d1de634e86b109651d7e359869d0d4a1ac4b2f800101be18042fc8591093a))) (q (q (ReplayFast.packedGroup 6 0x473400080b500a60fdc2528003007e180430486b30d3a0bb407180e72dc61f6409d804b009e119408e81c91be636a46f48def08920b2c4d141c9800604960979573286d0476001813b0002014c24e8eb52a6e37d2073c00301c2039c09d8109810e09cc05c40e78002014c07180b5000604bc2c991cd094a54acab9810881c7000402984a50b26473408380e1016a0fdc001803f1bb60354071804b0282136c3ec807d1bb2374c0f1804707be04d40c940e38006000402984a51bb603542c991cd1b9a02d46e380e304de54ac6e987e903de373c179926481c7000c094800100a612946ed849d01c202d4163841907ee00fcb7187d9009e37641ef8124816b0004029849d094a000ca6680572dbe02d46ef81811ba902d60008053093a000c0bd81791d29015e0008053093a12943cc800280a7000428a80b50006163c2c9820701c6078c43b80531d7e039c0fa81f103d639cc73091cd023a296402b81da80a7038c10380530f26016e2c994fb239a4bc2029c0e300b607ac43b82070006014c3c98206823b53f4122887b1b99015e2c981bd048a54bc9f48b3680a7015c02981e30b26373c6c692f1298606f4161822d2b09016e43b80e300ae014c0f182070006164c6f1811d298606f416182dd045a3a6c0bc805b0612369202dc8771bc6000c28a820701c6000408e94c305ba3a6c0bc85930b2210d48e683bd29f60fc452c805b060e041208ec79325e1039e75f81f11c99038e00085150956038c6ee80032a3e081c38c877b0002145475980d507de20c470a80e703923672073c0e300060fbca8f8ddd1d66035410387190ef600cc3b48787288e51246fb80e72b25038e10383ef0e320ba400180e3083213dc08e877b026e0c4c401958a823b145400083ef040e1c642c880e3083212ac27b85bd077a01e403a877b05d2000c09b81c92ade02a4010876d006620c43b78e0f0976130c08e8de48edb04dc6ec8dc91b4e553c45a877e8b7b1dec001813710be376c019876e89ef000c09d956f2a09038e0008515000616f428a800107de081c174871909ee1dec00181370626038c3b68803118e1da402e92af104a207446484ab1bb1232625584451bb6372423c84490cde369c6e880dd2699231e3bd8003026e0c4c401805d104a23223b6c001095610d46ed8dd9089255bc6d340e38a2a00041f7820705d21c643bd8003026e00cc02e876d104a1e8c46388c9086a1dbc94c885f0dfa11e433085bf01c52326ac08d9a918f000c0bb819c903b0594abd4803806600d4018881d1b051dee106877b29b513de001813709ee200c42f8473104222d6415958890bf12ec001813700023aa402384c31bea04fca038e11106212ac6ed483182c620c2401c001000616f6061813b2a0a021cabf44f7826e13dc41488030b7a0354069813b1d5239c41e38a871a7116f627b882d0b7a001475447198002231c28a42e9800604dc000858f0b223ae406a82e9244a0fc49188445077a12ec20c85bc85d3000c09b80010a2a0ba46d28eb901aa0fbc758804700621da43c3820709561dbc6f184bb020a512409f80e702390ba675880470006000428a8eb901aa04dc1f784ab1bc600cc38c4207800214541f780030b22081c46488b505d23afc75c8da501aa12ac21a8de3077a00cc1f88eb1008e1c663b78769020a1e1c05392b71c3d0ba60008515119222d4001820707de164425582e91d0a3a0c6c88dd301aa10d401983bd07e23a04023876f0ed2130c3c38ded256e029c70342e98002145425582e9119222d4001820707de236438c483181d6547238cc515000212ac001883101aa04ec2a7956f1b350ba6352869d0e3218042fc858f0066041c6ee82e90e0a19ec42f48d98002145446488b50d4a1a7438c86010bf2163c02088d90e0a29f45488677053923666ce8dbf086a55ba418c515000600043b4805d0f0e20c4abe8ddd1b3a4adc0e48e14919323640fa81f703e2399c4648e4291b33a2c0f981ef1cf2394c464c4ab05d122d600180cd000214541f788b5119212acaa98de29193000c00081770956378a45ac5150006000445a88c902ee12ac6e948c98002145445a8003019a00c410383ef118e3a040238192916b000c10380010a2a0fbc46488b50956377245ac003019a00c400085910e0a22d42559299008e3762464c0030d4a1a7438c86010bf205dc33b8b36918f164445a4877800212ac28a485f951a0a7453c430183ea07b40f98e5329fe3a2a0eec30103b9145628a8002903b362ca7f8d908f331e6470c81631bbd1e660b4817b1b911e2675a817b1bb50c7e025831e8ef31b14b4d45bd87d611cc94984f68a2b06442c442f584be02c210bc137025237da106c047008a3972103c137026a3a1209dc0d52a5104966d38dd91bb6045e22492d0820f00cc01a8dcc820b3afca9a8eb081c7163c6858d0d0b863402004c1e10419001e0768d0e8007000c0008007001236b2007c20b24310026024803f0c1217e42c785930b2238c400780e307f20c2c00483bd1192140c28a8711094a12749188e291b9610fc7179209026203640438047282a01f401692b303c6039c71280d72a39038e0078e31009200fc35286010c1217e42c985910d3a38f409d86770cd612941fb849d1b960b1c21f80d9010e00b407380e31c4a5b8c714871502071c0460140e38832) (ReplayFast.packedGroup 6 0x8bc52681d30f161514533422f94f61b04390878f14ce120c8f08a350c8e151453d86c10b16188c20c803b003200f465386d1137206c42de87190e6a442c446822f18bd1e3e2ad90bc8f1b0d9c478478b8f062a9c28a977325fe25a4478974d06fa28023c1c5150f062874a52854f154e4c6cbb947838a2a1e0ca52854f26361e263a8874d15391e0e28a87510e9a2864a3c8a1e8ef71b4436689be8edb53048dd475f8a9e4c6a38cc03d007e10ac21491188b7b00e401e803f0b773cc479584231e5913c6241803b007e1b34278454386e61faa290c58b257d14760d895dc8a2b0e144a044f7846a4432278c54d096d136e8008f1b02d641fa24ec03b00724c9a23bc623110510d601d803f0da25ce41f8c6b5096d0fbe01d803f07c71a6435384b6876f1ad425a43998d4212d218ed4af0a410c26801965b21010c1e1b0815329cd0ba67728ffd02ca3faa16ec13520390b2e30e862512bd0b1e3128706851b026c793424587a613c2106ca390aba29aa103c09b11ed080637c86d1056259120eec28d2c69076e3a98aaa83a700ec01f84ff0961072615883252e7106ce48e855f1231065e3a88936832b0fc46c9414184c60a1209dc66f07da4d42092c07300ee53648f8411da4ba4e3c1eb4117892e129c35b41098de64c3a083c23f2729039e371943881c71a7c34c85450ace5664a3640c387f61d7a001c0030186015e02b80008187000c073800107661ac434e857d0969000e0738003020e17e430480010766030c07180210152153c21c40e382861acc2c9869d01c6043c08491cd07320b9a083c0e70006041c071839b021335146d980cb1ce1041ea7f80e70006030c3058021072e0e6c2f140e78006016406180e680af0ecc34e805681cf38c406580d71b5a042471240e38072164c2c887ac8007000c06780d100b238c41c98e7080ab00041d982008007366c0658d810006366407180550b1e164407380ff87e613fc1ea40e780020ecc6d18d850d621a746ce80e71b0e06cc25a40e78982001a071c0591b1200041d986b10d3a134c2bc84ae8007000c02c8d8900020ecc358869d016a15f425b40b5aa460002028c4c3076d000e6c280591b12000c26484c3016a368a001c001073e36146cd80cb1b0206cc6c380ed00a2368c223800280a301646c48051000215e46cf87ff016b15ec6ce4059aa0a03fc62a813a8007014402a800280af1ac425b400380060452029c39f0789000e3cb88050789000602c800100a6127425282c70c1217e421f8107022e04740018eb91cf202d40f98e8a8007047402c8057000607dc0fa8e6680af0fb41f180e71d51000e02b810701c6554c0014057822e041c2fc800100a6127425282c70c1210fc00180e3025e00cc02c841900ae1e240bd80a707da39d4a6a8df903ea11e40219290823b17e402c8117020e0004029849d094a0b1c304843f0006038c09780330832163c0928195016a0fb408e84ff02f648c4a6a877b252d02d6071800100a612740018ec3016a05ec02383df0281065602c858f0b26078c0ee94fa8283000c071812f10621e2c70f80a71bf9047608e86010bf2016408b867b166d02d6071800100a612741fb80031d863ac426d80b4824b047402986010bf2016408b867b0002127425280030f122cdc75c411d8a1e014a08bc0530002045c38895d0822f041c2fc800100a6127425282c70c1210fc00180e3025e00cc1fb858f024a1754bc985d90a060c740f182052462083408b811d00ae05ecacd8e871c9e398c756822d05920f7c94e411d8006038c097819d2aa61e841ef87870239045e071800100a6127425280030f123a0c72585bb022d049602c94f0823b038c0008053093a000c7568e491d0205ecadd4117820e000c071812f0002014c24e84a50f120672083c059000603fe06a80d31ce1039e00080530b1e039a071c00100a6163c07180e789fe48c2071c0030002014c25285f9093a0b1c3048dd9087e039c02b80a71b8e04a420c80591ba2034c6ed83df01c64b4c23c40e78002014c24e84a5058e106400180591ba2034c6ec8ddb07be038c23c88250f4e065a071c0590002014c25286711ba101660008053093a129416386090bf2016421f40b5aa6e37f202cc0e32dbe03842c991cd000202d4029849d094a0b1c20c83f7000600fc35886b300b2035409d8eb51bb6392c7088049010e2a1cb7192b7245e397c741878d0f1e03fc16487f70282150c03e851d04123adc75c84d703a60bc4090405981c65b7c00080b500a6127425282c70832000c0738ddb1b92041c6d381170f064ae4412879f032a016423984770892376208bc00100a612942c7954f284e50946ec41078b2647340008053094a039c6e68ddb01c65b7c083849d058e10641fb8003007e1ac43598049010e2a1cb71922f1b9e374c07f804503ca04d426d8dd907be5142073c0e10212038cb6f80e10b26473400080b500a60fdc001803f01ce1f640e4811701d637942c991cd0002014c25280e1007e0fdc3ec80e32dbe538470886b30d3a0bac30086090b1e050426d807d08ca08240fd8e031c1e387c2248c9081d703ac9104117800604bc000805307ee36d46d58dbd1b5e36a40f784db1b76011c1ef883081cf000c097804b009e0474092800100a6127425282c70832000c6f98da907be045a071c0e10b26)) (q (ReplayFast.packedGroup 6 0x594a3d0c22f023e1eec4b6877b14a21b743ff477b823e08bc2788a1f0f822a040ee898b0c921c843d0877b2bce23ca3ffc11f045e1d9c0ee898b0c921c842788a1f1502187c3e087bb12da0844432889b23c229ac2ad940e8f830ffc2008a3923c229aa3ddc11f045e0dd45298a9c8f5b19442b2947c8ecf162c54044f1823e08bc1ba875f153908be1ba822f28f2474c4b2437786b606c43b3945c845f0ddc117947914e90ddea529479143108be310858b09e21b341bb82110c921c84035806900da01bc11788eb11be4fbc937840111820d4c1b6886511a21fc443c422f8c42162c27886cd06ee08443248721045e1eb4200886510725d6c3dd89b5291a266a3ddd3ef0fee27f23d6ca6327de26aa117d4a509e2084432487210362579c1b091bf08021ed4b59822e86ef0774a3c898486eb047c0ee875106ea262c3c1898686eb0dd408f83770ea22a9c2a1c03b007e1c74287838f2b590dde08f8039007a00fc1bb8a1f0a8625b431982570c1e10f22a1c11f0ea22a9c1bb8a1f15021eb411682830a851eb601c803d04a625b414187ad0fee26fcbb791088f5b23cc01d8039002a004c501835b20263cf40b581592121150e08f85430f8226fa2a1c2c306f2047c479834b071a00ec2a7960a86ef047c1bb89bf0c3218ec39088f30a8625b4b1a8a8106a60dac2c58a03042a21e4afe87f114d621941ff91e11471150e08f88f3137e00e401e828301363c940d88a8086ef047c3a88aa7007600f43fb92e1066a280c15488f305ca0dc4aff896c86eb0dd43d683770da21d442a183730fee516c4b486571402287415495ff11e10dd63a8866103ba01a403682a706ea0f3c318973b14f6545429c85530a92162c30a821f143a23c45338a010802054caef47ad8ea21eec3d687510f0625a23ddc2830f0629ec4dc81b10f76529450e47bb807a00e4792809b11e11eb61ba96348f1b18cc21e45f582ca3f9a262c4292285108636891d0879f1b1c9ff411f8e9e047a1e0c039007a087c1b5949e841f2244b61419986d6094a08fc03b007e047c10783c1136a1b0c3a697730ffe1b2438e930905561e4c475847b0a72298c0cc973e8783083c3e09772841f047c10786d10e9a1f0453d87ad0f421e4c360878d149a1e3c533420f8e9a047c0ee803b007e0f3c107842112e225144c383630d9254e43c983c0841f1d34311872f0c5a017c4dc820f0a8223c2210c74d00d601a401d803f00da01bc210894913721b24a9c8793134e5db43c789aa88431d343118721007600fc210895f12d2162ca9c93090a1e1c744ab853927c622f423d86dd24d2252a210c6490e9a1c840358069007600fc036806f04220d8c20e8a7b0d9254e43c98a450f1e297a20ec3630c46162c0d88421237610749e2888d263e1314432441d883a10acbcf85f488430d8c311884710a220fc43087bb111608f421093c4898b107c11e43cf8d821b0c4d743c192f61e3c4be43158c9a491208fc11f0e5e1d3418a83cf00be207208fc11f062a1d343e0881c823f200c08f831594325dcc2a79308823f01b40ee801705e20764397806b007600e400a8019007a00fc03788312116017c3158979133e284c50a95390c920d8c0d881cf023e282c1ea8f232096402488184c5220a0e3418a83c1288e430a418c74d1039200e401874d2ee620763af8a1c90071cbc3ff805f0c561e644e347ff8f322752107c039007a0a7c3dc886d04ae0d4c500820f2ead1fae01d803d06a61fac95247f7807600f4368836923a10f3e315862d12a9066603681dd002e0bc40ec86df0e42222c0cc93c30a4215742ad87f70fb228d452683cf151d1fde0ee8017146229241e78a888fb3422c53847ad807200f460189690f4f0dc43dc45158556148224ed3c5259a46ea117c039007a283c4f9836d2bb907763d3822f0d9200fc01d953907021454984871d0f061e4c2a7853908f61ad4970849d13be29444df8a6b143e0aac200855b0a3e20f494087ad12da07741b58d0714051eb611792e1260626fa24ec22f0a1e1b2401f803b0e3a1ad497095ad0f2612743d347898d8242f224ec03b00720054009837d07120e440b08789093a4c347fe803b007258fa3c4c3670f111e9e11786c9007e00eca9c83810a2a1c84035806900da01bc46588dd2612143c38e87830f26153c29c847b0d6a1a9c47988df11aa4b84389874f0802156c46088eb0a3e0aac36185c7106e4f0c4724543807600f42a147998a1e4f8a3c4c35303ba4a944a847838aa24c223b9c6e90b8e1c4a38cc96521162582117c039007a1e0c38c8799045a08bc36887a70ef62a040d8837d14060d543b983791e511dce04d88f2845f1e243d087930f321c6428a822f0daa1c843d38a6b14a211f43d689bf0d7e2a042c593fb108e1dcca3482ad25fa277a3d6c51506fa280c00881c913bd1e9e117874d0a291e262da8719045e14543c482970cfd1e8601d803f090213fc25a47998e321454117879925fe1d344b647998e3208bc3c485148f2700ec01f84830a8a12da3c5c4830a8a14d238cc22f0a2a51e42a887192e761d444b247198a2a08bc3c1855128f25d743a88a75136a23ac0d8809b0b7908be3c185150e4208bca3c84f12a9648cc53d8c0314ce0d4c30986310b1618ec4b4836d11e2280410995fc845f1e0c28a8aa72ee64bfc14b89690f1a) (q (ReplayFast.packedGroup 6 0x1b4037820f14420f0421b896f0a720d8c10893c52bb64a3a107c11f005e0e84551890307d2074c08f8ab303ba26441b5896f11ee083cb9f43e9823e0e840e98ab3005e2a8c3a98aab0c2e1c7c0ee89910c7e240c01c803f0a8606644b78363042239a489c8f3d083e10ac430888527890e860ee83e9074251bc4c343e987420bdc48181d307d251bc55343e9a8de185c361837f14020ab41ac82152d764c3c29c83ee833300e401e81988743074c49d875305ef00bc496428d83a624ea140c6e328ad0836373930f00de006410383d300d600541c1856b0a0e524a103c1dd002e00640378383041a574a0d7c47d0a4900be0e9811f00d601a4036806f1206081c02f862b0c5a00bc178838305ee2acc4b7928f14421c7c108841d0c8a1b24a408a98805f081c0e9805f0c5a18ac481802f023e07740358069002e01b403781d921160de41bf8991156625bc9478a21035e2a62103c903005e01ac036820706d60a0419d837f023e01ac0348039007a01b40378aab13ca25bc47b928f0ebe0c5c0d8828d14410a06017820706d6240c1a981d3023e01ac034806d00de0bc41c182f7156625bc47b8211251e06c43af8a212e7e22448df4207924600bc0e98281040e0bdc481802f03a6047c5038379042a074c08f8ab30c3a0d4c01c803d0c5a0a7c47b82572eae074c08f8ab30a7215042208a2085ef047c0ee8991070625d2103c9030d8a00bc1a9811f03ba005c03682f1055607641038991130e193c18b82f7260257dc4a242f7823e07744c885b50b7258e44c04207920600bc1a981d3023e081c5558281a7ce0de2103c11f062e1b641038a0705ee1f3c54c8c1912dd081e0e9893b062e01b40ee801705e2076415586c50c3a4f9c10381b1260216d42dc95d72c724a8c5d542078c3a1b6418b806d03ba005c17881d905561b1401d803f12a249fc27892a32eae25843f785392c72212c9b784b082c34aec25b402f82c2240c0e9805f0c5600e401e87b9023e081c0178281156625b41bf835514050a0608f87eb06c625441bf896e840f00e401e87b9023e0e0c4b78a85144206c4aee88f6805f074c02f862b007200f43dc81dd002e01b40ec908b005e277c4ba894b139e271c4e881af8e3e0844322841c805f01b40ee801703b2422c01c803d0f72074c017898b12da2a0454a81cf25d900be155806d03ba005c0ec908b007e00e401e87b90cc2047c38f802f12de251438c895f06fe073c14091030b2a449a017c06d03ba005c0ec811f00d601a401c803d00de00bc94787d912fe0dfc0e789f71e6a440c1198266805f00f403681dd002e07640d89103008a00e4794803f222600ec80586c3055601ac034802f002a004c05c811b1f464c8482680c506260e4409393012d5a43241f481eb030a064a0b0c039007a1ee40e9811f03ba01ac00a801700da058455589b912d22a9c1c1836303b20cec4ec8a7b0362046c9904161920601b4035816107060cec0d78039007a1ee400a80130f26056c10383a1062e241a1d0c03b00723d2c80d909b02d622da103c1d3040e5dbc4b6420786c64cba0b0c039007a1ee408f896f07420dec08f8039007a1ee44b781d315660d8c01d8015002600fc47b8a85036257748438a212e5205820d7c039007a1ee43bd81af023e01ac034806d00de4a3c01c803d0f72047c4b781d315660d8c0d88f290ebe081c51043a183a6047c559836300d601a401e806d00de279419d8317221e06c494741af807200f43dc877b0d7201ac036838306fe0cec48681dd002e00e401e87b9070601ac00a811b00da07640e981af13be252c3129697139d06be00981dd00d202e418b86d911f60ab4392803b007200bc01e803f06aa51749908f4b22ae406c73d91211f6e415c3f781af04664af4022808101d244c41d0875d07261e14a2490e08ef71a640e9811f03ba005c00c806f138626fc4b889490c9e0e0c1bf899513364ef43f889af24fa57944d891d9261e0f44a50476782ee058c77e45c58b2a1712133c21504cd177e01d803921a116f636293e489e3077410a82131289074e3c181d286eb073c91c41d3a8f2074c47181dd12fe047c036806b00d201bc947803914ea529450992330aa20fbc318930f054e257c5168283013611b47a141d383ba01ac034806d00de074c4c388bf28f2177c1ba94a512f10dd60ee9479130a170c08f89912baa25f401c853d246615443188f7b013625120e9d47903a6162c60186150c7e047c55595d514ce1c8c47894a52466552c50e863106a61004a3a896883a7047ca3c8375294a074c55186cd2a965d742e193ff06a6270cb4f896e86eb51e447585c30d9a552cbae93ff06a62314b4f88bc83a7474c036806f28f2177c0ee8069054e0dd450c89550aa2170c14181d286eb0054aea801306fe0584036806f28f2177c1ba895112ca256c0a985c30a7a1544860437581361544bae85bd0362240a117c7232bf908369c7856b07a1074e01d80391e9240640c29152823f047c1178375153a07744c5803b007200f401f87a109e22944a9c81d30ef62a9c2a2896d0daa23cc535820d0f7221b41a98453140513c6117811f0f4228e42788a1f06ea2a74540861f0ece07744c58039007a157c3e0896d0f7221b41a9971514051f06117811f0f4228e42788a1f0ece07744c586490e420844b1287bb9136) (ReplayFast.packedGroup 6 0x1b449d245a78da24e62173c6d105cd0bb636882ec8473120411c4573853e0dacaf645438e4a58b2278c71f24d112160f6953e88e31014b3144418c724cd221ac6e324fd10b631e8470883b1c8469843e98d8a4c021e2c6bf27f10f0609695c287431a7c242436f8c3210b217fc01307f6082495441bb85c606ea17bc1f3299503a609380e90992002ca7c42eb86ce0d8c57942cb8902140c035428d8bee17f42324281867e0a5c2ff87448283079c9ae814084d33c7487b823b884e43ca11cc04f0096140c37584ec841f4d2c23195cd287d081e22f84590c21077636882ea81f7135c9d940f9827e03ec17f811b0242139407c41db87be0fac7b541d3a4b2117cad741c9856207220e6c01323cd072637c9400838f031c07540b380322d0c6ac853d1a29006600c85410a762c92005c781100a02cc00583c4836b00c4068876a83330f9401b80d5026a1da20b0c0890a52056a05ec4810179052603a80730bb9047e36b863d078616fc04fc5a310ae1142037c0130d4e1c4cad6820b029101b62af8bd680d71b24259406987fe18f4228405f8dd61b247d0403d898e169a01dc6d106de0b9a01cc12d025645c2017c62d0cfa19fc30385d10ae6096200ccb0b0a7e33f200bc5c90ced005601b842707ca2002009c01900260aa4b9c86d10712195a009c01903920a3400986c10c3a077402f803b002a25d410a96bb0032072400a805f002e0a341ae802f1295005601d805f051a004c360861d002a0d743834015802a00ec02f828d00261b0430e801903ba00e401e80690e6a22143a991dd254625143d3898480d3017c00b828d06be00bc45e403f8bee181c12d40158076017c00b8015051a004c360861d03ba261c10a96bb06ba00bc4b4403b851a1ccc29c801903920054146803b13b21d4c4ea931b138e1504465403b80be005c1898015023e077401d8aab130e027cba98a8e807714e41468753007614e414680190da207744c2931b0f2625e429d897c8077017c36c828d00261b042c5871f00321b4401d803f254605843f7405f802e0c4c00c81c9002a004c0ed811f03ba281c4bb89c514021b6404f927f1755005e00c81c9002a0a3400986c10c3a076c08f81dd007600f41728353002e281c4bb89c51402017c39a888d24fa579404f8baa80bf0b2c00c4017803200f401d82e506e20d4c14680130d8218742788016802b005400c803d00760cd4172837109e20d4c97082a9051a004c360861d002f0b2cb5d401580da077400b801925b6076414680130d8218740ed86d1023e00ec01e806f140e25dc4e286e7066a1c5417288d10b6a0d4c00a89fd2116017c5d5920b0ec627ac42a854127c100560ed811f140e01b403786610369004e0ed89f70032047c0ee806b00d200ec01c8017007a01b403782f700264a3c0e48371033207644e782e50f7209fc18983352bd229d4b1c863f050229c2009c2f7051a0064368811f00d601a4036806f00264a3c4af81c906ba273c95182af0fe21fbc93e87db002a29ec02f86e7066a1c540dac09f0bb1005600c81c9139e047c036806b00d201bc94796ab013e29c2009c95f051a0d741078013051a00640e480150ea629ea04fd471040d005617b8215051a00643688a7514f6273c31586bb055e284cb5d87930a762972009c11f150a1b9c00c828d06ba083c17b81db0da200ec00a8013007a0cd497082e50e2a0aa40ac838b071a16d498287f1263e48ac93e81d300da077400b801925b60764146835d05ee0854161803b0072273c3b187d914ea21a414181c7039a09a411d8239036a031404087ab0eee027c2ef87670be9074e17b828d06ba006497082a9260a1fc493e85b50dce4b6c0e9858d0c8a1d8cb52930f1395074e20c806d03ba005c00c92db03b2074c3ec863485ef07744bf42cb8a7210d2107c2cb0519076e3fb80188333066400c405f83a6017a0ccc3712c6900660e9893b03b600641bf82f703321d4c500419985ee083c00c83e903b6066448183ef0ea6081c547420f80320bdc0ee81d3041e262a106c6c30781006648183e90556076c1bf801903a6083498485450a9e283c1d08a1f13d6282c46a855923510fbe1ac93f104ce1fc433685ae87d3076c1bf838305ee240c0e981dd13be25d44e286c30c2e0ab41ac82152d761d4c29c930913b10f061ac96c0803300641d0c199122d083e3a98986805f00e401e8389071e094a00cc20f03b60bdc00c938f03b600bc0e9806d00de24ec3a989330bb24d8a00cc06f005e06640ed801900da15ac10383d11236248c49485d9078616dc8cd420f805e11b449641db823e00bc5518199147a083c442883303a6047c559803b007e0e8429c854514de59fc52b953903b50e860e9811f07422aca107c11f005e2a8c0e98ab312060f0410743a1a612076a107c1d3023e2acc30b937d11ed0666481802f03a6047c1d08ab31546083c4b78199278a0f063a9853926122aaa0ccc11f0742240c0178aa303ba2644107896f05060664503821503a62acc1ac888d263e4be4542420f8742047c47b81dd13220664503821503a62acc4818359041e28841e08885106647744d091e114dd0f060e9811f15665cfc47b420f807200fc202878c8333047c01783a11546083c08f81dd132209fc141819912dd083e0e9811f07422acc0ee8991120601ac0348039007e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143c03c83bb095e12c435686a72796556a183c50f27c600d401983070e360c4c19a83cf115222ac168c2ab05a10f3e2778588860f249c2da93650ec65c044e986e70e9e278a169c911070a18743c6883f1116211c49396cd05a616dc55083cf14c20c1c2808778860f5b3418343cfad9a224c1e796cd28f6291c2a3872b112600dc00092312ca628bc2b293d52cb24cdc21b43cfa8f6291cb1e9653145d0b4eb6683850c3a1e344238845079e2a8431c82d30aa629b4a3d8a550dc25c242d18a3b077e58f2169c2d311e9154e30e878d107e222c3bc853f11e90f3eb66861d0f1a20fc4458847108a1d3c43783bf060e1de41e78a610a0314fc47443cfa8f658f45238889145d0c1e474835f06fa27ea169c35f06fa28120c6c031006a00dc1698a79031a286c2a9862f23925cec4db835306da259c8dd89ff0c422144109979e831b0b4c53c861f031a29942a4973b12ce152436795d528f2552cbac83530bbe1e6a0c6ca790c3e1b34aa597592eba4ffc1a988ef031a259a169c2d3060e296c1838501079e1634a3c92332a965d64309835313ea257453988e1042618e411745018aaa2842183c3cf0aaa0c1c30f862112a50c1e16983cf006200dc183850111762564a05880d107e51e4bae87a68a030c1c16980332a960d4c1b9836d0c5206344d489f128f20ab42808a60831b00d401b853d23be20fc342859d031a2662314d4790f810c1e16983cf0aaa234c50689532a9600cc1b9836d133a0c1c4f442d3879e155436380330a92575436786292dca1cec2fe861306a60db495a82d30f3627a44ce8a110f72285a169c0350066251c4ae894f0d8a0ab416986848f3700cc3e087c50f561e6c4e08aa10f722a0a3e2c03313de290c4d287b9148d14062db85008f8300cc47488cf118623843dcc5b7055a14023d5c6410e42163401a879b042646fc3db87b5107e477443083ff0f561e9e34287a713651eae4d68a2b055a590cb2547a7806a00dc2db859a8f3726644fa89fb0d0a16dc423884523c222244f64685806a00dc362859c831b1a1c34280310066054c0c694d30f351e862b393468f2700c401b96288f1b00d401b86c10b3915c62b89270863f1b841e186430ab2100c23e881708a1004e009831e8f0b004caf8478180264e6a3bec013233d1a0600986808eef004c8d642278026089a386c013248d18d600994988a97004ca4a451980264e5a245c01309150a4e009829289df004c9b344c580264b6214dc01305350ebe00983ae88d7004c4fc440780261462194c013250d0c8e00992508637004c20342b7802613ba145c0131129076e00991fc805b004c016407d802601f20dbc1b703b64534213914483b710ac26241b79e8a3d0c2118f3e818b150429e8c42814315149c6402f8d521c5a00fc6d1071a0e4c1c8801f238e16bc17286a9056a0adc9e58715029608142e897410c5a00bcab18158805f004c03080df2c6606da00fc39301e2050c3be815b003e19fc0d080132be2478448c401f81e21df40ac837d06f60e341c8834d05ce5164845837f23f6056c92f814307261b44161801f2b3a037cb4e81b90a1e00bc2a58943120224ac485891d0103073c3bb401fa8b2527492f832902861a8c37e867f0102011c00f80a107be11247c18fad1d963e940ed81e906461f9c0da40a1808e1bf4738913520a644747a18fb10e1a07a409582f3006203148a583e1244d007e33080a106360a2c00f80c9019e3b4a145c1e703e6449200fc661003e3d3c8ad8e83006208d4386828b22da1f1c1f095c8803f004c37e866102560c8c3f287c9051608b4ba0801f034257c218dd0591dea41846fa81f30062033c11a870d051641ac31a87c68143011c37e80d707be1124050878108d63e147638da906361c3409c8f8a8f03079c0f98fa688d7076c02386fd063636047648ecd0e1a0bcc76a84c329590c6e01882352585076e096812b1f7a36d438640a19f0e3edc7678fa903e604ac01892aa81035164845844524be19fc2e883d7293a0ca435186fd0cc21e0405081db01ae0204747905f1eb244a48ac870d008600c4179812b110e45ea0edd17901423f2483280c91ed2459c11a812b27be0a2a040c44521161a8c37e866101ae19fc2e883d70636112c04090691de6413c294826320ce062455c40818142010406b80811b323d3479b870d02560bcc13181db12e64d42040c235010102860f381f32245020604080310082035c14587c70f8a4abc050954d08d60004ae492c30e1a04ac8b4431b9f563ee47688f8903ce0bcc11a831a8f03422c92f83290cfe1e142e8878107ae032c7d747858cfe451c2e883d68f03422c35186fd0cfe17441eb8e6f2266446c8288f410e1a07a402282f3025600c444391488efb0e441c9838d004602243c0862d0ef91e0e11a82311e591e0601180f104421df63be97410cfd1df69c9970084430964110821f02b11dee04a84168ef31b049424777a4724904b29476b83be4ebc0ff871a8ebf1ac435386ad0d3e5aba3aec3290e33120490e470787d64b5232bc15323d50c1e362830686ef084c1bb420d855a083231ac0470ef917d61ac97568bd71b742f545df8ac651522ecc6dd26fd16e639196468a0318843bc44718ca211c20e3c163038d01a6236806887bb189428043ab8c0a0eaa029c3dd00a500ee159803a8b5f) (ReplayFast.packedGroup 6 0x30ba46ed7032c3e357a0d4c1bf03522372465c8cb11f1049e0938fdb02563fea47dc3d52df5232e06988ca91f3232c06b80cf1e3123de019803500623b7247ac46307e623a2479c00104a6363c7358e790fd63902478c8f117ea16fc5f848f18b865c2a1f8c6a107e123be2ff972091d7164498348e98cb610362338463081a0f52472c44f22cd231606988c491b323647ff48e3916a2312463c12f118d23860f681f3218d22d606b88b49167082445948df9ffe128487b48dd8b261ada46dc23116ad23667fc866f200d0e9e0ca83a72425235e0208f8c91a75164469971e91ab0fe40ca843a85bb212c16e48d3856a0bb2093c131025e049c82142e583720cc417248d18cd64152467cf490cd63d0a465c8cb019a03547a148cb9e22034486d48c99f3619ac7cf48c7826a04a47ee48c5a8523e5c7d848c3a1b619ac86f48c1a03219ac80a48bf8d8259ea45dc8bb15521d4455a48bd90024b9a45dc6612ee61d4c55748b7816e0392455c12f11550896112932504f922d60648f9a91671774b27807c865700cc0fa80d3025e0caa3f3c2330fcd22c69c583d1115f0eb425b46cb80861b2a455c133024e411a454c129026e3f82453c6711ee52256338903091230e4438b48878bf2182421e48839e3605c483f487d90fa44dc0f6911090fb07bc0f9910a90f7434c0f490e48ebf137c3af47cb8f960f1a0ecc27103f6076243bc2e902fa21f2437c6f509d921b60b681711db50ba698682e890d33b2c7be816b1f2103a61ef844701d1219679d901102d6423a430c0111681202e589876315c501a6405806890bf0cd4b8043b9877200b242cc47d26be59fa42bc50725e52146368858f0dee517a16bc6d105ad213e1399258909704cc09b81391ff52116ad994608e331c6418247cd8f9a2e6241ec46d2dd917ae0a985ea8d8f56c4a4545bb813616ea1f4c2ad07d10e86aa583730aa2143c36383a10e360e5c2c4431d82a60c72418d0f108563c62160d03905820f5240ecbe9102f054c5d6481193262eca407c54d246a17f4abb480d804e043a401d5ad0969200636f86db0dba32ea363c6c70aa2143ca3343a1a94a552c1b9836d28f21b1c3939461074200a440085510a1e5c0425986e92966043a400c32f0e16150a1a0c401068113f61f584fc8ccb19947bc8eed02de3c22332c665217e06147f9466582d605cc81a4543876651840009306885f20e441e880f263e4a04217962b0cca150a3ffc04d03fe01f23fbc2ab01cd0bde09a82f68fab1284a32434182a60d5cafd83408387070ca3583370e351e0e3c187d489ef445c27b8231046e3d1a27bc4f71e651db61aa876c8fa716f43e991ba8fd708dc3f3c59516ad1f96375928a8fb31f64338866d216d1f66849866b21311f5688a82331eb51f26336914e845f0d6c11747c58dd659f438947c18dce1ee61c487168edb0ab4b4a945d0b6a1fc43f7871b25be1f44189876c84570094015822a858300a401582c0845f084c313822e8f570ecc23d84ae8f4f5d04173441588261054016479b8342067c3cd87850a2e1a023cdc1a1033e1e14a4b4793818202fc011807303b11e3e35b84af0766000239fc1bd06621cfa0fec1d903fa07fc38a478d86da4d02342c2050416077214cc299016e0a3433e428f816e0a3cb6c46398c5e0b9c15a81d88c6b19c406b84788c5f0ac4173413b83ea04ea314c4010a7a147a088c6df0dd6140c92f848100be0c4c2da82f9022247d21a3c2af02a60d1a1a0c1530681167637485cd10b10d0644e87f306821a542ce45ed8d2a0d022efc37315d9168632097548b3b0c741a1868d0bd9069e0fc81a683ab07542e592ea8b370ca433e43b1876243d40ba90e6876305a40b3917c856f0adc1d845559eda3ce42d08f7a8aa71b9c38b450181120562218c6e72e090eee2b397612ed50c1e15593c6831b063449042d38d861e3a168c8932dd1063649382d305a2187c0c68aa50f1a213c408850114ca478451987930a8223ba168c2d30c3e106449383070d821e34427885110221f543cc85010776143c36482d123c215149c681950862288c3c9854111b510c6375948885a300d40198a41139a4f7492f89a906260b421ddc61f0f1a213c4088847108a249c1dd87932e12222429c85410b6a143c38d8589073619fc47443bb8c3e1e3442788110a020eec4e691e113910eee30f878d109e249c1dd88110a02211c4498031006e154c5138a3b0c8215541fe84310a82235a2aad1e52615154e30f878d109e2044280850f23c229b4320861f0f1a213c40885011166211c449874f14c2479431a4501806200dc200853b08610eee30f878d108e2114a378915111216d49b14307831a0eec36d86e3060e2ac21ddc61f031a00d401b879913ba0eec36289bd066a4f7428796ef0e36293c55885b50c82166c4238893108a222428043bb8a1e187c01b80350b3a21443ea83bb108e2114449871b0b6a1d8c4c483851562497c320886f149e0f0c280d2e7146e156c8f08a68877700d40198313066a0b444de42d3924e063449882d312710c1e1c189dc85a70b4c488861d0f1a211c4228927006e00042a7850f27c60eec18385890342067c2a582391162229cbb288ab06ea22ba183c03700021874360878d108e153c1dd850f10a21f544228307114e260c1e797010dce1d3c4c743bb8d92)) (q (ReplayFast.packedGroup 6 0x143c1c28113056a0dfc2c2938f0cc215140ae85d501d510461bc839c856b196c47a80db0172009420896f88227143c08985dd00ae213c9c7891b09e615442868511118e090c22b8251053611b415a809b1ee23b4c2278f688bbb24e41c9811284872584aea896c8227015c9c7891b070a143c2798661048625241fd85dd02921ebc0ff80bf06fe16142a2815d022625824a4c243129203ac4aac37f0a8a05724a4c2431273015c2c2424380ae4e3c28784f30cc215f42ea8385271e229c44a8865030a0dfc1c88383071a552c121815d261618143a586a9242a25f2121c895114e21940c2976712c103ae12188951186232c07587d88ac319ac33891550ac23ed2405c80b15e9245e30b86191619044e4648671022524562278fce922325740b281631dc523264648fed12ce41f2464c8c912ce059477348c9922e3ffa459c5a702b9105e21484231e2d0ea60ca83a908c9090e12188c287631b3465342d5882e414a15acb5b0ea62d7202bc37f2646015a121c8a702ee22520c0c66b0ce245020bdc5292745015e33080570ada15ec2bb817b028e1d1c287818107f60c2c2ea8971086e22cc39484a7092e1adc48a82d905aa0e720c0d4a5094a129c24b8437077250cc39486b7028e245416c82bb05aa0ad40c092232c71060648d88f112da0ec44a484570892255446481811fb105ee28782430aee15ec0bd8056830f061c4bb816f20f505ee33094a50a221434488838b116605ec4b64911922225b20bdc17b0cd624e2121c5770af615b402b843727160fdc33094a50a1e56e4121896c92f71d4c567486d97162d2c1ae8b7a8ecf1d9c868486991861f644c1816310d9044e465897b10d2044c3b3844921b125f655d8abf157a2b4455c83ef159521fe43f830902d205fc76c495b830a061c780495382d605bc0b68f5e91c718cc12c48c5918a238a468c33505cd231e49b8753127922ce07088b280af15dc02b93410a1e25b428685110af615b42b3850f00ae4d0446388d1129e233a468d5010536583a463c0570e520e74468874707060c2ca6f845704a211b4463817a929f256c2a0895b0a7a2fb2488d60b0ce205ee0bd898691a3230c3ec816910c9233e4a8894f21d9231e16a811691830094b7b48b18ce2234222bcbd30ea62f4202bc38b00ae143c39485670ada15ec2bb88b107f60c2c253845684a309445e048b191861f644328169092e129c279895312c1229e467866d114d115e3a382d8882f19b483640578aee015a128c7531785090e184817b0cd6244202bc38b00ad049e1c193b280af143c02b880f0d9a0e3433084f30ada143445893892b721f6443288c302d2258202bc50f0cc2159c2b6857b0a1a0e143a48383024e25b402b80ad2c2a25f202bc0570e52198412882430c22022c22b80a9082e00acae9961511e2231a093c12712d92256460866d112925b6567875315a12586561896d158e2b1418f8aca91bf1b0c85e486591be21920bdc17b12c23ffa124c2492c1d237e33888de82f705ec4c3497f9f6219b47e848df8cd6454a432d14d0cda468a093d60b10ca19c409348658ce2237a093c17b12fe3ffa089c12702261d9c43290cf1de121b6460866f11290c264368308930f42d4817816321ed261655c8abf15a2083455d417b82f605a47f641138ece21a4820811320ed260e3ec88c312f6058c33690309303173c03e497f90fe25823cad4c70f2a19b4738497d918e19b4b05497ba12640540b190da92f340bc7b7816b2169230e87c88c292ef05ec0c081691fd525d62d3891492bf25d44af8ee102fa404a4bad0d71e22060c7fc49739ef605c48c5496f891e490a4afc17702f23cf24aacfc7089245fa114c2b3045125464a889551ebe0594854418982ea062477c495182ce06044a8495b978614fc5dc490d921a40dc0bb8f7a9243256c490495992b225bc7fa476792be1d9c0b28ee092e34e2c9c4496f82ee3c2a4b6cac308da2b024b4c5b32ba606ac8fc48df91be259c77381651fd9259e0b181771e05237e83e8f1902d6237a1dcc5f90c1210e218dc31b077200b24b2c16d210125860b7907c91f7196cab588fa90ef011c021904490db21fc7f881651dd50ba643b82e910da59c47f1495f8ece3f9a4aeceff02ee3fa24add6171ec605dc815495982c605947774957988e3624bcc8d8302c6361a4aac17f02d23c0216cc2d9022d254e394858f0dde47e416cc2d9122925460be8f06929f3c740b8908084b717e4305825a9297120c2479347181d252685b918302ea468a125c23f049618424a3c5f90c1609621d8c3b12165251600d815892835654054493ba046058c8524939927224ec0bc8181206d24ee8c5817b205524e68779007030e4402499c5fd277124b62fb9690925324cc494892d1db606248014933926605f40bc81811dd524ceb13817b02fe3b92496c1872c463c72494cf152c463ff2490d0ef200e060c79045bf8b8616fc68048d98cc22482463c8c711b243040b1903691b305ec0b48ff4918f2364842816f2201049e463812692232444491d0071e4205ac842492196562cba48dc3f307ad245e0b58f18922b051c9a9491190fe40dc486c17b02fe3bba483c1851e410c8e2c5858d1ac1093e19184648483093c12043ad875a23aa481c6c50b2e5acc42342b7969e0d645ae402d856e00b247cc6170c36) (ReplayFast.packedGroup 6 0x18a20ebc22303ad199e46e8d6e8be331ec639875118ed17061ab835b183516e63fa93448a4b17bc3bc44cd8d221a2434985f10a49132e3a68c2488df1b0422ac35f0a822772216d1dd276d086690383d681630f0c32186e10b1a11f42ac840313ca20e441b881924fa209c22a8451085a222426584cd0cce11bc2e095c90b7224343bf8219016117b60a9883323ba17b24fac16f20510d1e1a387f513cb15644f245ef910a20cc445871f08fa14fc2f749f388fa054c2ac89e713c921e61ab887893e3355c3a98d5a8d7f1ba442f45278d7e0ab429349ef855a17c225fc4c1097e419a2f6c5ed2c81216623e86d70ab20f0c96b8859107249f437f88888a4f17c429349ed8dca13c24f5d1d70b4127a636184768a9b1b342a6938c813f0f0c04f49e7855a1afc2f8c7250be127960a98d7893c711f49a2486d8d4a21b24efc6c110921d842cb96f50e692446bc881db08c514de488853693bb5d2c9b849d98d764b2a4ead0f7216a05947b749758e5a25d24aad5071c5521e64aa88788a6f3fec789816b20f106ae0d581fc848f0384123979c811b4d1ca1a80a9011a14da4e9c2af235127463288961139a55ac34049cfa31a1c048b049cd8bfa181433b49cb8daa114a4e4d6551a6922beb7b9231115d055e0ab9222938f22a44559000938b0a7cb5e49278da2249cb57488780020ecc44342c9a1ca400c16490ca90db1a7435986b10f1d0ade15b886c93871bb438b86a1062127061fc87fe937f117c13649bda27e3f14131912c93730a5cade49b78e1e1c2c35b43559e0a429c11a9094856f0adc1aa8363176126d610f96f293670a7ca30867e93631934acb867e935f03c42ee49ad9e2a05cc83d49ab825a04e482149a98d4e12ba4d3cb01167e0d7456d49a5968e0bac57047558eaa321c1af8cb693474ec45768b3f06b22c024cfc48300d5267603a9614924f1b44a2f455580621554493499ba7961aa48e349998eaa2bca0ebc1d704f926561b38c12932317fc13e4987930e302233dd4610cf5263e364938c9317084c9f9423fa53659cc303823f2be9262639592528e871d9c3a181f31221261e5d8801117390c6e18d8c02930738e40b28da090c325fc250818686372c044308afa8147028c18d497f92fe401478f816b210525fe4bf8ff302ca3bb24bfc17702c63c22215c0010856108c6cd497d8c0217e4185867692ef193cafa497187be0f948c740d381a643740678f1c81a7034c0668f4492cf0fec33f44438c56110a4b2c01d0036056c4ab88b892c30124027846292bb17f4302867c8887110c33e495b8802195a4aad1c3281d252601193d8928b00041d995091c7a3ae46d28e1f2abe37f2458c4050fad0d261a4838685ab22c416a493981ee504a48acacf15a62afc0088abc85b3045c35082d885bb04bc16e490d8e46599214cc6530531241e047971280db157403648b581a622d2172c37105c922a609788a8908b08144224141808a05023abc6c30ead027e321809e802b034400a413b81ae04ea47ac16902ca367a478d4032dd5238602380411f99236681690b102d63db2357c6090c02119a16cc6af0d660b621d8d4a507611f268aa87c92349031e06380d31f6520c621491a11ef2109c8c9474391c243140f790d48b7f09348fb80730379015e2df8056882f50cca8d956f266e10143a14269882e09a23ecd56f24da4cda337c66f216910a62148f6708463dc2214c4290856464220bc4171061061e3ec818702d205fc7844187a10605cc78f417591b2061c0ba900302ce3fc20bac97702ea3f8a0c3c8d9030e05e44b248d991b23ff44bb902691b3061c8768163215121fe09a812920b51f667bc90bf02ca43fa337d0970cde43023d7d5bf12511df6097901e882b1054abb423b84763c72184c30910fe1df477c81851fc51df60b9816f1db515861af849186b62d7215acf811dae05ac7ca40eb82de256a02bd50d1a090026075800900ae4e3c1c282b4801303ac1c98008889f03c4a0940eb81d6128449c400980ae03ac2508585092250cc07584a10a1e015c9c7891b028e1d0433083850a1a00242ea94a5268e21941bf815d0fb2158422b88f112fe466c22791a48013037c054941b00460084ab1810f066217541c181b90011124607584a1094a10dc02b850f271e19842ea805701d61284279938f092203c41bf85dd928a1df2248c8a710ca55a43ec817312c1090e48a919682b30cd41ce40eb81d6153c24840eb81d605640709501015a1444286829a82b303ac02b938f0e52056492e86a5287a23d20acc4910a9e12444aa81590a1e198402b938f09e617544348242892324e40acc3930bba03ac02b857d0f5e02241bf815d02b2102424847af8cc2049c02b938f0baa15f44328385056a246c075951b0e821f64089856115962b1456188d90786466a2eec057271e049c33085d501d6037ca1a8057015202342be8533271e0e1415a84f302262582093c391253d03a606580e882272254432816f0fb103ae075854f024e03ac330850f00ae4e3c2ea94a512da23c4089412781d6529402b83850cc2143c9c785d5287e1d2c35486f306fe0e4c1c8838d114e22544329215030a25f2089c90d2202241c80340eb824e015c1c2938f0e52044c92e865b0d4a03ac2ee80dd2b5e02e42fe80252df1177602b8113271e23d2075c057271e))) (q (q (ReplayFast.packedGroup 6 0x1a9435886ab0b261a7455681a881c3143c07047e784b61fac00047a38002365472287e71d351dd62c9942c81c31a9434e80e10e2d1da600080370ed2064c9578e311bfe50ac6c441e580020ecc715952d1b2a1dd470541739c42079471140e182e60f9c19a94ff0dfa000401b858f0b2653ac001821727c6529c3dc80e11c6638844ee8e2281c3038437e8001006e06740c987a310564b1c72681e51cc1085e10b886c87cf00041f283e71d65286600083b301e212841dc94b692ab08141734891866a48023f5ce211c5636243f58e3c8f1f1e3c71940e18a1e038434e86a511210386070858690db38cc0968de68f7301140218dea81c303842bb886c81c31a9434e871702e6051407093cb24051e3e6ce817d1d2512f672f81e51c9505ce00083b30d621c72070c60b01c21acc1a8869d0d4a1ee2070c6a50d3a05cc43685770e261c5c2a780b529fe1e3c4aa80e1279612f24aac6010c1617e433e82552f2602b23c7c2df2c0e5e4c25e44c592aa541c6ff816d1b9505ce3c78a6102e615dc0bf89570d4a17e434e87130e2e082c91982df072a13141bc417faa3228646c481711bfd05ce0bf8d891c6e05cc6ff4a61a63a21b6355850f10d91e3e35286b10d661aac34e85790af61e3a30dc35b0c350906afc877b0481297e36893b51411041e07081072b1929565e88a55172529761ad83671761296e192862e91eb019c032974882ff23d470c817f1b0d29664ae8d3484db1164328826d0cf919ce339970694af261c6064a55974600445ea4a51804a2676404867e90d326744344a4f82ca3ce22f3cf750bce42e20b1c67102c529361b08b8a949356fcb68959a93ff12b49a94935837e094a484c9ff2db524164848905062e24d2513ca270db21b7c6054a2797361b545cf4877808e010c513887694631c0c518452da9fa362471581831b95025604a852d02b5291e1b2836716952916621828318cd290e84d870121592906316864f0542584a51fc153175d0036336800c947b28ec381916294771c0437f915c867701e403d833a940f281c7cc4a3996ea2ddc3a68b72825f04bca6e4a23944643ea51bc4ad11d528d62ed867e94670d941af8b7a81d703ac77281731fd526ae315966882cf19fc32685da82c7058c4d5816702f23f9a0b1d0d72026058c8484a2d9eb60594852450181e2140250bca2d175d220e50b888302fa059c782480d87262032518c701213a3ddc0b290fc945f2d3c5af8b4d00222d6a516c15317d51c163828c0284ef09dc1034a1b978a2f045d0801117211f166018b99180e00445d644eb8a7e42a20c0c181230619b489d406f8dd613a44a884eb009e1f1403749759a225dcc6894289ab6a0a22253c4a712e911fe02f85c70dd61204a9c850308fd28369a795f889a313440ed871a92b31c0437f8a0c82ef408c7ad817721d120361c582e889b7286c26d407783be078403b880c924725644914a2b8bfe4bda514c6512b8e19f2513cfdf02c640f2512c6cd2d0d288e0b28f74944352944fc4a1f8d92523a50ec5ad23791df681a81831ef104c609881350ef904c687281312005122e27589510d6a122a509d15f213e05c47a949ff942627fc7894a1382ce05f477f49ff82e241e24d6c1452e8922ae0f989fe915322a4455487394263c3a3ecc4372c1a1f6443949518d321a7c275416b9ebe05ac85448cfac12233c0b9816f1dc5233e77f81851fd106264678951031226b24e3c3eb07be4672121c243088e112c7e648ab9156271c0968fda9437286c77481651fdd286e0bb81631e09284e5098edf02ca3f92509c17702c63bea4ffc1e7201926ae50990769097283c49d42dd85ba212c50e4995943643aa2e0c5c113fe265209bc1371355285e8758a17214d28768718131026a4002285c44b1f951426285850900f926062e68980826728747fe813321d5287609b812f204924ee49d90e894375a048534a19aa3238aa50bc1651eb928567ad90a502ca43a2509c16d1ff128460b3817d1e0528169fe8a04941f283c0b381791fd9283e83e816d1ffd2836871901d02ee3d42505c3eb0edd281e7bf81631f250506a9c9225017903260648140863b0abc18e4a05843e18c449689330c2110ce24184b2820f0384083843282d705ac8134a0382864d4a11ec1b10c4208f22f3c16b20650c7623e831c87b3246c1ec403d8bce46ac42a803c94030d5c9e9499586be26522e0c9ff0b8232124ffc36106ae0d9461349a193420bac1b28c1c93fb31a46a981cf197d27ee8108f55030a45d22afc55f0aba156c68f455f9a52157c69d49f981565adc056416993f227ec0bf81691df927ee84b81651e8927e683b90dd02e63c424fbd61913ee05fc0b48efe93ef41e40b98f1293e75b5465943d580560f524f3cc932e7d279623e86c78dca14521ecd28307b11a2e68887511a291a261e186c68b07084420187230b061a2c34891b72dd1160e201872325ae160c41c8689247527760f29298852b192415593c3052910fe315843e934332dc1b08c52921b0d9c1b28c1691bb1aec65a86c31af91a3e108868f01cd209e20082110f791ed63a88cd28c37084cb1587b5106647744d0442f8c36084c0a989e30a7a100404d842e899b1004117835b09991a0e1ab86828eff279c4f1469382a6100429e84cd2bbd1a0e36b89f2899b1a0c2664223a6f6) (ReplayFast.packedGroup 6 0x212023c003050e011a02bc0e10029011e009858f0b2203fc04e8047000600041d983b90c0217e402c8e3d1c62108c33b80e10b1e015c681829d1a150166001858500b20274023800300020ecc1dc801301c2180435885f90b1e164434e8677014e13fc653805b012e10ac21182491d72017474840978c0217e433b80010766542400183b909e60384352858f002a0214987800919e2025c67d8d0b063e33da02dc00300020ecc1dc80e10b1e159c93980a5010a286402d842b00ad029e04e86010bf219dc00083b32a12011c00183b901c2163c3ca8c03012e3ae433387010e663a0c1c48e90812f0384000858f0846025c6818d0b10420a743fe84691d61029630085f90cee000c00083b3077203842b39273143210ac4ba409d8186004a023c003002616140018e3701863b0c0008eb507ca016407080370c0217e42c984d30cee0154756866b010a011c601856b0e023a1ca10838507060e241c78df902ae1aac73a812929f6530c39f822d2585025e211847880bb1ccc333405581c2163c2ea800300ba3b0a009c0550007025c2be8551012e000c03380e10d4a18042bc874b12fa22ec00940978aa2000c04b8587094215142a7950112c9025e070800300ce15dc4be801301c2231a009c84301c223d4027804b0b1e292c53b8a8b053a0412006cbab15b20d7459c40038006128400686a50c02000c902808501c217e42c7869d00265e6c33b838b0e72016c02ed7730ccd016e30085f90cee221c07080011d7236942138015aee61a2a009c00d0d4a18040019205010a15f42fc867d002a14b40094015871203842c785d50f2a02142c9805b0352078c00a93fd06e6070200ac0e1010a5dcc2c785d5110e00041d9832d12ea199c54f94e5076a38f475c8da5026a0052009c0e12ee6004a02dc0e10c161acc2fc825703ba5dcc009895706964e8c2a48378802703842c785d50f2a154459f400d8006128400185f90d3a004c39c86a50c02481404280e10d66164c00691cd2f360bb433b805b2a565dcc4f9405b871e003600980030afa1a9430092050bf219f41ce80e10b1e17543ca869d0e72021430586b300b61dd4176800d13460d441bd8a4880b7000c009857d0d4a180490285f90cfa0e740a680e10b1e17543ca80850aee182c2c9859104aa530c10182c3064a529c02e80a7013a1ee402d956f286a1abc03a84ff0a8a157c1e9832b0cf238ec0bc8e9880b703842c786010bf219f42ea805b045a1e5400083b32a121a9490280850aee15f401b86090a8e0294ab287810a0a55ac699855f1c7604bc73b405d81c2182c3598351098a0c6a009c00309420e2c00186a50c02481404285770afa1acc2fc85930cfa004c3ca838900ba025c5068089069616fc0ee8378812f000c2bb86a50c02481404285f90cfa004c3ca838900ba4cdc357857d01c21ac4359869d2cbe13fc2a8855f039619e471d81c71c390176070858f27fa09341b897730cce2cf4657401381c218042fc858f01dd000e2a88002801b03842ca832c8007000c1c883930fd5000e0018097016a4f2400694eb02e65e3c52d400d8b0e000c04b80bf016a4f244a3801306f64c72001c0bf110e025c07080010c0217e402e80b5001a000cbc7819303ca19dc59b817f1d7236947298237084e2b520f2c00d2f1e038435981e483270034bc7821701c21acc3c7819303cb0c2c03c9203033b0e3c1734193800218042fc86770fce05fc0be8d9b1b4a362c0f885c482ff221c07080010766163ca9685951d36015c6814003801a085c00183e701c2000401b86010c1617e42c7859304b653fca9987b9032605fc33b94d703d62cdc94c8ebe83271ee410b800307ce000401b878f02fe535c0f5929882ff0384300858f2bee1752006c21700060f9c0708001006e180430585f90b1e19f412c87eb0baa53fc3ca87e711e61e8c180800d11da064a006c0e10b1e17543c7817d001a369202ec217000602fc04b83e701c200041d9860b0d66163c2c9817f06a207940ce84bd04de1fa43dc87a50baa1984403974100ba1da4a7281ef2f29201e070858f017e025c0bf8217097a182c359835103ca067413787e90f4a175430095f68f4b038430085f90cee07ac59b8944897b05fc30586b306a207941c7819c84e75dcc3a88b42833b0384300860b0bf2163c33e82590baa09ca05fc097016a164c05f94eb279205cc8e68a5a82e753ac19287ea817f02d4a5c80970c021acc2fc85930006085c0b991cd097a09bc17387e90f72067433b80be833b03842c7830b0baa01e40ce810f0a9e0084a2544bd812e02d4a5c838f02e5067630085f90a9e5a220b9c60b0d660d4407086010bf2163c33e87eb0baa53fc3ca825502e62cdc4d38e9a82e703842c785d516b22fcc52e859480bb01740b9819d0f4a201c23c84bc80bb000401b805d0326209423c8e3084e71e544d340bf87ce038400080370b1e1754a6b92f118064a64759866b1d7d025e1c5886c802718243058013012e037413996f1017d21b61c487eb81c218042fc858f0cfa17543ca977e858f0d7416340e18a1e1a9434e8717072203822cac0011c8a165474d41eb8fd607dc0f58e568fd73a2c0f48e648d57182c2fc825500020ecc74a8e751d86393cbc488da8cf317e430086791ba2378c6f0866d0abd0cae7628e3b1cee3abc1958de08353)) (q (ReplayFast.packedGroup 6 0x31bc5c58bed17862fdc5ae977116e9075e00086a303ae0ce41ca871d2ab61c2c33f429da5de35246ae8d6b1aee333c63d8cb708fa1b143fb41378dfa198428c871d13f2220c3ad88a11056051409b84fd258e285450890f0828b000435181452ab61c2cb8b424f8ca21b243b993592486093c900871d0d4e121c1d793612822560c69a424f8e36000cac180f12822093a126c0970b0e15141264287917a16843248b6e84a3025c2c385450aea0944139c273050d0a56182875f0e390a1e32886c90ee657dc9f1828386f20e1c35182970cfe0e742e8870b039a0b0414c42738b0e15d49f68651066a1c6c00185d1021a152c1948a2b070e0a6405b91ff04f909463cc80970b0e15142ba86510d921dcc2ab853904a209340e1d5f706fa070c3b58bb9121a09cc143888511260a0a143d73f0ef23272141c5a1117a192463142738c461c7c1918d531a9e32946228c6913fa06c424e87790c8a0844883841b2491094604b85450a72161c2ba86510d921dcc2ab825104dd083610686c30d8232a2137d5f706fa09bc5e282730d861b04644427390021c7c5de8b7d16ca2e445db847d052909be13786c30d822e12137c25b148e188c85e8735110a2f6c44985a084b7268410642518b0e09362ba8651014d083685e8be2814f57dc1b493cb066a576402c93928023355c65e801119b5025e04b80a7180905e61c08b98814f025c56680970a8a2fa4053809718061aec0bc8bbf041a161c2ab856b217a2f72106c35f2ec505f61af847682f3029c0e34097814e25b405381790a8a2fb42c380970ad6071a04bc5870aae151429c81c70ada08340ae8c0908ae09445d88be10186186404b81530d0611f483e91b316ba2e2c04c817d06e228b2106c37f038f071c0704179814e05e42a2817f8ea62faa0bcc74f0b0e029c0bc856b01c105e605385450a720934070837f02ba161c2b686170aae1d4c0bc838502fe316c669820d191905fe30b84010cae05fc66c8cd71906283c361967a82f3161c2b6855702f109362c38557014e1514256849b01c215b41bf815d00021ca40bc824d0dde19541c191f901e627fc51b94ab00f25d3a0bcc2510ea62f7c22b8baf02f211f441e835f02a642941b88b5a849b1d4c5e08753080209349968bde849b1d4c30b871f10721d94447973f192a32ac64d80b58dc21a22053c0a7159a02d412685870d92282412d424d816a161c38e847b0a8a301ca3793cd17d2155c29c93bf0a3e1d944478c05177e5cfc5c340b5959a02d4375849b0d9215142c3925f0aae0514126820ba7c64f3c5cc93bb17d2082c60240b58b0e126c05a8c0704b730142a2812e841746a45d6412f8aae2fa45df8bdd265a1d94447889d2e7e2e1c9e885a117f5029e097849b014e02d636487290dce4d8c12b929e814f029c05a41cb8e5a4f3c105874f15a1029e097849b0d9215140e592e50dd6497c42b82570d92126c375925f028a09340ae825b0e9e029c5d88bed02a6384a12dc15d17aa2f145d9846d1326384a12cc46d1c25095e0008145270226da126c0010e5a169c9a941cb8a8a14e40e5824d0c761d3c5d88bed17c2054c2ec424d8b0e155c60686170a8a2fbc5e2895b1765072e00085450b0e15d4097855709361b24a0181cb049a03c492180952822224438d87170b6a1ba4ac195c5181a2fbc5f18b9f178a30045bb97332659093660680010d92126ca0185870aae151429c82378c2e2fbc5f18b9f178a4cb441c87652456223c9be8b8d0d7e0df4b108c0116ee59345af422397da17645f041cb8e9e18ec2ab80a517da2f8423e81ca82ef2d1c5878b211652266446f8af2825f04bc2a2853902ed08661c7838906fa24d455c863f042e2d1c5878b2915e62b8417589e8842f1d3c59385d9163d05de3648a090b0e155c38e86a70e2616d40bb420b968e2c3c5948af3160626644c989e882ef245c5638ac115a22b14996874f10722b4c93e946f1586222456593d1070a0dfc4c2412f8e3a1a9c3648545025e5c042c3871304164f2c0bb933902c505de243816326b205841c7838912be24d433889a102ed07c65f78bc513ce2e320f5d37d0ef22e120b1c38f0712058c42541e597de18a45e2412f8b0e1c7435386c91412151429c97010e264f2c09781e38e9e2fb45f08b8b14022ec2097c74f0416121c29c81d726b205849d1838f06fa078c4af8935025d078e9ac81510c764e8c1c7837d0bb2257c49a8a4483af0e2428c41cb8dba088a0e3d773180a1d4460441a986d205620c9cb8d18160c5c5cf417f99ae11b46694179978211b45e8417382e6300c5a0874d167d05ce139977682af1b5436e8b1c826b2b3c5688753159904be63082831875041636a86dd17bd03fe5e2846d17a903beb10822881c3302c2268c0c81872f4c2368bc2814f1d3c05380a4805f1a8401740bf97a62f845ba8b9d01022ffa05acad101671d3c56940a788da2f4a052cbbf0e9e2f0a04ec0010e1e03e204bc35b085d02162eb821880bb19640eb405b86d626d202cc73f0381015e1f086ca80ab0d943ab40478f5e05d2009c5510761000e36488028003004c001800107660ee2009c055008e000c07080010d4a180430486b10bf2163c009857b018614bc3a582870cee02cc042805708463ae43a6866680ab0274009804700061a9430085f90af61d2c143867700aa) (q (ReplayFast.packedGroup 6 0x88c0e3872d0aae0ecc29c8545093212a41da82370aae14e4052812f180a2f845f68b5d11f211f4200809b0fda18a211bc799180e08dc6064223812a088c14a430b876a294c2ba42238a52490c4d9883b0a5205440e384a9093212ac29c83b507620c2c0978c050c76088a14ad5f90a52490c9ac931d012a12a424c84ab0772104c23c842f2746000415c946100b20ef4490829506762562217c195085e15d223cc36900b21082209c83b076a1dcc2ba9231085d0ee629481510e5a12a424c84ab076614e40e383b507620c2c052812f180a2f845f68b5d11f20ee4435412f8e9e04ba145c0250056104c14541f78586136c19282b103ba14dc4228a312aa207dc49144698ca255bcb44819505190ea6426826d075111361e686f5077a0654015972c885f490ca30867f13722722215d5f7053e26c42b943e786d203bc174426f9882328463296fd2789070e32887730f32025c13781c28773026cb5c43b580021bac92f80f9032a13b21d8c3350e364f2c19a899b0d520dc442281dc875f0da42d7409d8ea6345a04bc3691335025604e8ad1013a025404b85870ace155c8ec8ac5158e2b0499684011072161c2b68ac30e3e4f9c55b838515725c645644399a8c62b5a006c6bb2cf62164006409d813a2f0c04e8095012e161c2b3856d23b214e45f08bed17a659fc20088390b0e159c5f687230ada2f4c9f3838516ba2dd4b8c8bf686c7188c5f5895b175d027604e80950b0e159c2ab838306fe2e845dc89d317210c7e000864f0e52041cac6830380ea01cc51a409d812e02541bf93e7013a09461b3831e813b025c04a8385013a161c2b3855723b2094418183630d7611545d290bd174d0e5610a8211169d0d8e1608bea86570ba4ab78a0686471c0c94c409d812a027404b430396d62da445f8b6c84a315b42b385572b522f2c3c48bc8813b00042c38567253e1ca49b1809d0dce1b2437e87410cc20dfc9f387c1279a0ce40ae85c113fe1d644ca893b1152094445040958a8a02542c340a7958a156c5634095812a025c29c80a705d7093c56842e18c8e160a141c2830e9a055c5928b1d2da62c5a141cb45161e2ca45908b1b16061aec85e835d10b25c72127cad30e9a2b3a117c6250c462b520f2c74d03af2b741b18aee83a70df455c86491179029e36486a3014e1204375953924be095c02f40a7814e075a0a2d5f70505029e00086a30d92029c24086eb2a72521492f40a78d921dcc2ab80a7168e2c345938b39163e100423e813793d6147a053c0010aea194458486c90ee61a8c2ab93e32bee029c1be824f157204dc32488bd112e1d840b083530a321c740a2871b005e0e742da867506a2074c30791f3159505863bc87350d862ba209bcb0f16522ccc5908ae10d820bac85e4095812a04dc04b85390b0e155c2b18569090207941a98161045e18b4afb829f19f20cfc326867f073a16d4191838705c21be4181832b23ea2ffa117c22f17a62d745e18bed0c8e0d6c3138583227908be1b3874d16b50586606836706be0d945af8bb3171a016c8e781612c4107962ab81e5045e18b4afb829f067e193433f8323065a2fb46048b7513962ec2196c74d17822fac5b98baf0c461a4a191c29f0ae60dac1ce82e1064508be1968bd316ba2f0c5f68647072a2dd45fb858b045e0df45d843958c4e191c2c18bec865b1d345ad8bc117d62f443128647065a2fd42c5822f06fa2eba196c64717d6160c5b941e5a5de2f546068c0b17de2f1435d84030c461cd423b888d110a0544408883303ca1a441be8b7724762d7c14f96210ae60dac33f832307390cae1af83650e9a320a191d5d92b950b861708a5e863f0d7c5a7431b86e24fd41c3419d86d20acc15e819d06a10c2e5f18c0d17de11f40f841eb97c2156c5f640958a8a025c2c385750ca257dc2a281370a7202542c381eb06162fb45f08b5d176229749e9430b8aae0a74180c0830e9a0b065fa8bc10f122f7a14ec36706be132a0f5c55703d634646a48d5d18a633ac200847d10220d6c10991e283d7155c14e81eb110a20cc0f28bef08fa2f8a0f5c77903d62d5c3138d08853b0d9cbd04251905613f20f5c7350ef21aec6b440958b0e155c2a292ef026e025c0f5809504a230345f68bc317ee2f845c5810508fa18a441b851504e70dec5ce409583d6025c09b85450b0e15d422285570cc214e49ac95f9012a07045f68bc317ee2f845ae8b8b0136187c23e81b123663c343838f2e841b28ec51e918683d7025c09b85450b0e15d42ab853904e6094414e8353041a07ac04b81370a8a09cc1c5829c841b2fbc1068bc4853b0944aec851900b20dec14e8a2b0cfe0e741a889ad07310a76152960f05d2220c14a870312120cecb5a4273812e04dc2a285870aae05449ac95f9012a070413993a3053907ae33f93150b6a184c0f5888d25be1d345ad8bf527f62e2214ec74d052b2d6c5e08bf50a3a2e22139cbef178a268446e847684a30acc1b483512bb2067602c819d1455025600093590aea473c159837b06d20254a0880591a6a1084173849b11660e3c37d85ab0cfd04de04b86a3026e1bac9b097010d921204126c2572a7104de04b8587026e15140ebc2730ae902fe05f8c0c826f025c2c385450aea1944afb80970a8a094412685870aea093c364877325de4f8c1be8295026e075c38d85b5053a) (ReplayFast.packedGroup 6 0xc2e240966c813f1b8404f428bac660a2a183c29f243d0c0e0368bc88107020c5f74301aee627c217ec34b07390bd62c682152d910bae0a98bb084ef42ec38190a08003000413b426d800209b2174c0010ce50b760008a408483000412042d98002129a16bc00114050b56000935285a700044df423f800208fa125c00104950ae60008988852b000416c426f8002598212cc001074d08960008224846f000438c40f9800203e20e4c001039108be000875c840f000410341178002045a100c0010401088e00085a68117000404542198002556a10bc00128790796000943a83c700047fb41d78002219a079c00101e5074e00088a28397000426e417f8002133a0bdc0010c2105de00086b6827f0004240872d0d92497c3f2813f11e1058e39a9343110a10b462b41618a362f445e0855d06c5053e3a68bae828b1d345e0400d8a9e0032061c317060d02960088c02812f1d3c5f440958c565242006c097023e025404b80a5018605142c38ad10ada4e2c25484990a8a14e40a793e707060ae4562856d159e1aec0b0800d1581058657b839915fd00360068ac2829f25ec56641458002025c94f8729012a12a437393630186126425582fd0762150a061c37f012f02941758097012a029406185870a8a155c2b481e30d4605140a781cb167d053e351814e828b05745878b031636264c12c8b40818702945688587012a02942a284ab0952025c061877307621e642ba86510289030e2a284ab0186053e3a78acc8187161c2ab83b102ed025e04a80a5012e030c2c38ad10a7215142ab814f15a605cc2b4855708560df41178ab90c921d345928add0b062c5a0a7c14f02c22c345938b1f168611f4995883925be1d4459f83b30856067456f8af123762cc20b0c14f02e610ac0ce874d164a2c2c58e8aef03ae237a0a7cb21168e2c3c5948b450d7605cc85e842b033a2692061c587014a2b440528095012e00042a284a90932500c2ab872d076a12ac1d880c303c60ecc29c874f159a0c2c3b98163045e0df42ff81d31572226c44b92df24fa1d84565816106a61cc41a886a926c216d43b1859715f1030e9778b21168e2c3c5948afd15e61b9423e932d055620dc2908b32812f025c2c340a7814e2b4a04bc001029e025c2a292430aae0544396809509521264052853906f60df41a6834f15721adc369817b0ad21394270886f0ef605cc215817f0cfe09fc061864925ce225c41a8761042e08bc0f24217964e208c58c41e583ca0582061d2ef168e08bc061417f80021cb42da88090ce619f431b8ad325ce226c44b927d106a202c4118b270e9a09ba0bdc545085e05ca0a7c0970e5a025425484990a8a02941da8413159a000425484992806155c39684ab0a7205ec1a688ff24aa22a49ac817f029e0cdc385838f1186225416a8935286e55bc3c388c52ae1053e38d839d029e0fe414d417f8dd20df455c81512bf205fc19b821882ff18fc48b92ef073a09fc10b80c3961e2ca457e8ae1104e2cea04bc5452486025405284ab012e0ebca30838f0cfe05ca052c0a50186047e2b585868187030c2c3410782fe2fa2061c0a5070608dc11180a5012a4c742b6938b093212ac06193e7020e0b4a061c499095215b49c582b90aae15140618499095215b49c582b90a8a1bf40c68bed180a2ec45f08bd301622ffa061cbed17fe30140618be117a63024201811e8447029404a82370445041e000864f0e522904b44810714a202aa111c383052a4c742b6938b0952126425582b904464f9c18f82d385d20de400088c909b60fac17487290e8e20341c482d7124e232c3a182dd0a6e23dc43b832285731bbc32a91f90b6652f41c2938484470a542b685450a72088c3a98457175e06345f58bdf01622ff214ac4a909321ca4373936327c64f342a1423786fe0292111cbe918062f745e7885917f5029605285868417054c266413397822e245f582d317bd04be5238a4d16b9029604a8223014a04cc097820b0aae14e42a284ab093212a40e1d6c72bee0a7c30181f706360d4c0e1832d17da2f0c5c583411761082e0528095044604cc097862d0d46058c0f1c545093212a41da857482c700043518651075104be0e384ab0a8a155c1d881c3025e497c0b1820a825f14e409781e31809070e5e28c0d17de1d545c6881113d104ce0528095026610ac0e341338446029404a81330e5a151424c84a90615030e0618c0481ff03fc60341338e5a12ac24c84a9076a151410f85570a720dac11b8351005e04bc0b18c04814b088c04a80a50266155c2a284ab038602ac0568025275507de000839d05fa0e1a0e1c2e91192136c1a9837907d607dc0e1825b978a30345f78c0b0d76204423b41c3930e1d341b18bc0814b00040e180a5044602542a284ab093212a41f3825b09760ae41be844d052a02b4b078302852b0ba446484db07d620341c4867f0ece232c16e8537108a5a8c4558703120a23dca04425b87ce155c2ba846905d2136c1a9825b06f6155c1d9830116ba2e745c58c0917ee0aac38187d284b72f146068bef11ba096a0e1c72d014a088c2ab80950a720dec2558545093212a41da87730aea11a41be81c30ed62e745ff8b75039e21ca052c223012a02940e381338dfa12ac3cc83b1056e0de4174884b0656265409980ab019613f403f8829070e4ae417a40a5812a))))) (q (q (q (ReplayFast.packedGroup 6 0x301414d826706ba2d621b9c25109210a2e145834f854e0e4c0fd834e85171d1c3a4815700aa0a9c1c583930ad60dcc2ab82af2a960a2a1b9c009069f0c8c2c4428b980a51b45f491a9159907ee288850d0651041e2b584ff063d0156083834f02ae0a9c1c1839303f60a7c8ec805505060dcc2ab8b9517262d3420186250cae2af2122c4ff001107ee1c1834f03f62e643a98b9a83f70a9c1c78383072607ec5cc822b06821622083c567271e0d3c153838f07160e0c1bf8393020e0dcc378968309120e4c18f850525820a2c122437381c21612083c65b2c3a103c0838466869f0e0c1c5954b17390ba613a856d05d1055e1c1837f02ae2e3a174c009063d0a0e2b685848457141c004415782ae0e3c94f41fb8dce0d3a0abc37f06ea2eac9c781fb053e0dcc38f872f071e0e2c1c2838307262ebc5b1839523b251c42b38ba517462e9c325847d045607140ab828316f60adc3df83171cf60f12115c6ef0c9e1ca4b1c85b3075617241e8822b05d10dd61c9837f070a0e2c1c781fb053e0ddc3a38b63072a073c32282830f7e4c3c8ec923d17460dd45d2437783f60dcc1538383072651dc02a858483f70dcc1bf8baf0ea62eb20abc1fb02ad0dce1bf838b2a962ec21b1c37f17610a9e1bf890f071e0e2c1c2838307260d8c1b982a7074227841af88cc854f0dcc1bb89e11866018403291d3054d0dde4ed835906ba265c4a683070ea6275a1b9d64f04fe0dcc1bb835906ba0d7c55c821506f22a4c4dd896b060e300c2208a7e86f30ddc13f8399053e0de21ccc21512c631c40e7864505061efc380964886f31d4c497437780c201941cc837706f226321ccc06100ca2a5c1bcc6cd24de50141534377842a073c32282830f7e48f449b95e512490dce1d0893d06be2ae41af86e7042a0dcc37181cf0c8a0a0c3df923d0b4a16d49884373ac9e239a1b1c38504fe0dcc1b1890086e70e0c4854363ac9e099c495434fa542144c194434581e61f5218fc3230b01014e1ef84270ff2014a160c5790aee003214ec6bb0a8231aa141d317073909f602592dc84b700249e642598e4a47520bdc6ef2e0903061af85e504264bd41a287652e690246048817b0181092605385512a960e342c4420f839e1a3a0f8c37f157d07562b3976701c615140e1c9af0865055ea2c8638820b0d3c60340a789fe143c2a894a50d9a1cec1a987370c2618c4053975906e614442fe815728f2070c082815d03e207545f784ff0a1e1544a5286cd0e760d4c39b86130c62029cbac83730a2217f40ab9479038604140ae81f103aa1d445f541d583aa09241078c250ea230a2124c7b519a9083e0ae853d01363c1c51f8751102107c612489f9015a506c43441d583aa07c429e831e83e307c43a88bc083e3323c68b81f11a1107565a8853d03aa054c61e8c1d18a211f436b877e83ab1d449e98c38820b05740ea81051856313461b8c230a7a4f4a082c817020a32046688cdf0a7a026c0d890891e0e07de0e08023015504166018c0717ba2efc5f98b87020a11f44f186bd13dd07c610981b1055a575c9ce41d599b633ec61f8c9f06ee352a0e1c0090706300c5cc81c319b630fc64f87cf1a95070e40b8bad16b21c8c10988530fe21fbc3f9931f0eca070c67b8d0313ca322a0e1c21313c6026c69f823d1931029ea3c84ff014e002456640a78a1e2b3c05385510d9a1cdc318873b28f25d643a885df15b62cb4b4c8b0082af1b342a884830f1656849018ca6814f13fc28781570aa21b3439b85fd0e760d4ca528511168a2c3cbac837315e6029cad084830f16480c00940a796062c840538b2908fa100429389931605055e0ab8b210dae2d120cec54f080a083c23395c7240e180c30382592c19064e2f8977318ea1d4c63c416386be054c275400b819611240054161864613fc0704133945609f2070c0e1070604ca09ac577064504ce191857701c20d0439785390a8a153c24f84a10926071c1bd85110a1a0ca43978133145201b414181c304a2096c3a6816117d504ce288850d06522574340872f2ade0b0432893152e3657dc2fd813300e622dc2ed81f710a20de2099c07d026607544604133870202e2070c0e100aa0d041bf872f038d041e61a839c81c3015419183410a7215142a797730e5e03840048385020e04d45df8c03175a2dc440b89d880ab0c8c0b1837f0a8a0d0429c85110a9e1284249850d06521a0414e8055026658840ce4133a9be0e741a9813280ab0dfc5cf8ad3178a2f8c5f783e70c4611f4a6f81f1171a064c15589ed00aa389a14ed35905fa537c1b4842104461bec60c805882c71514191857706821cbc29c85110a9e128428683290d020a741cc816324b64e3c9f386a906c65564342841082c7302c5698bc517661aec1af86231326058a1ccd6c7070a302c5cf8ad317c62ecc5f78a2f144e1aec15785ef07b90b060ae806d10c20a0a14ec741070e1d04b638915053a1d345f582c10ab62f7a049c0b9004a024c47d41338e9a04ca1b1c96714690d3e5ee855b17d10c0e328840c80db56ac03683028683143c191406dab5601b42ad8bc686771ef433682f4865b1634acf432ba7a2300204ecd19013a344a0bdc09302f50b7632782dd2d110c8e2a8800c863f082c331861a86372b445658abf158a2b0c5608abd15721c7c2c68643042a188c1ff921b06e9) (ReplayFast.packedGroup 6 0x267a086c3350a1e5c0435f854f13361c6c9c9824b021a5e4410281968037006c0b39674836b07443d981b4860b5d1c9e2419d8aae0674036429b8efa4622099c56b2519048e14d80b7053247fc0994121860a4ecc0918121096200a403c83bc851f141c18f42578cbe0a3a127c56909cd091e19381b90c5d07c60708588802f005c32683a8802f193400b40b383e202cc56841f1874207c4a3c8acc83fb143c374859d05fe5c0209ac50f0a8a15fa059c0b3159a1cbc09a83290283143c00641358056093a059c0b3005704d42b68ac3026a0924568802b159e159c56384030ea62b348ec8ac508fa1b5c1c18abd0c9e1aec38f838506fe2ae402a8abf0c9659d415782151582188cb73869680572b0c09a87290dce1b240a08acd0056120492f805f01f2095c23f402b958600ac565864302822b3409a855704922b4456286e107864d8c2da85a310aa20d42b38247158e4cb4560402b9586050456686c90dce520418a908b0b8e1dcc02f957500560e140fe4141826a09245688617045618f42b393e32dde0e145638abd15762ae4201837f15922afc2c5835904b104d60a081350dce4a3456680092dfe15fc1c88340826b04d40f88acd24b61bcc3278141271e09241c2837f00aa59d418d413583e22b3492d86f3157a09245688acf0d764e3c5658141158a1b8438f8385026a01548f08ab9158e2574b8d8645039e11f41df955c83e309244b64141a8ee2b3413a86f1271e0924568872924ae08dc0a0897a826b0e0c55e82af03e10126024813482af01240ab41fb809207ea18fc049063d0036024800c8117012404542e980920ba2160c049058105860248160868301241a043a98092166a191c0490645038602480e0874f01244c04399809214221b9c0490915028e02480a28697012420a402d809200b2194c0490f350bfe02483ce854f012417f400f8092003a14dc0490f090a4e024868084fb01243bb42278092089a12ec0490e190736024825c832f0124935407d80920a4a033c04909dd0196024829a80c7012423540618092101a027c04906510136024807c80970734024c049009e0d2c231891900c2593c153804b009a22e4aea892f114a2474495827d123d0186031806100ca019c0cb8942854f0dcc1d8804b07320a9c48e43998092013c1a5846312310a9e1b9804b0012593c1a5804f009224f449582a70786090c1cc919908da153c4894399809e01241cc84c1074d0dce026892e8697012c02688b900c601840328067032e24bc452891d1286593c2b383a91256247c48c827d81620dfc4874197809a24bc3a783731279012e026806300c2013c025806500ce24bc13e8943032e13a41a583738ea20eaa0cbc06300ca0184033827d128601344978507032d09f62b5827c869715ac1d842a791720f542a08863268e244a060c15301810a46184834b125106ce1a88391005d01361da850f076a0134153806300c2019403381b312850a0608b9214841f088c1bd86fa83670ee438f804f0092242c3a68937062a006c00f892b122624743208623036619443d684652bee2724140891f124a0ff447e85b5120211f4360820e83670ee4311858d123a1cbc45c891903660204480829106fa23f4487837313150f5645c85410a7e244c8d8891e876b0a9c1dc806300c2019403383b512850a9e15385570c9e0ee445c856706fe243c48f853f02a60304afb88fc854f0dfc45c804f009241d4946864f0772246449b890f070a0a9c35d89012cea115448943c58b6a4ac21dcd47912790ed63a689368523086c14886530e890ec6031806100ca019c4a1874f12790eae1d08936875315b44b043a78a1646521cdc65302650e660278049009641942258f8884fb13fc13e438fa88212c40ca84e68487090c7eb437997f22fd43a68bf686ef2fa45f585c317c90dd63778968869f0d74ba9432f8ace14cc29886050d4e51b209ac57902690a2e2748951090258dc9c3427f89b20a52105c53d0415099e1b482b311a103de07b93a0849b04f49e495870235092e34c89a8847f0faca2742398b52116ca2241078982046205ec3f5143a16b41ea4095812a3f048b7844922d5025604a8fb9088e3eea04ac44b11c9022e0d0819f00f9007e00f867f0116141c00f86eb25ca1a7c3f0832304cd022e283801f0e360e6c33f801f8dd6141c00d86a30d925c04240801f032a0ed405e401f89021b24375824c803b1b8c083401b848e08e400e86a3012a1bac384801f0036161c2c485470ae9006e00d879a803f18ac2028651267e022c12594a2803708e406f801d048e025435386eb0e121a6400d976523e257dc302823f0a8e5c3c219801f2d9d08fe2ba936c812b0254287848104fd02562a7862b012a143c2bf88810d460a2c11f84708517143c2bf82470aea10243c582470a1e15fc2ba852b04ff08e400e86a30d925c0412b948e8473153c21f895d00aa153c287857f135618acb17827f047215d213fc50f0f3648b2123c64f00aa59d2006c00d0b110136197804b009a270a00ec27f0f3619fc4e6854f087e0074031824726c2143ca2086a90e36043caab88d0848f018c0328067048d09fe2a7933a84cf1c6c1cd858882af0feca41807c820f19140e7923e80ab0a9c1c98107069e0a2c9c7805502ae0a9c1c58385072609fcaa5831f001214442868b7117f6)) (q (ReplayFast.packedGroup 6 0x40e30e89de81e70e6426840eda9662442075d3f511a5018e1c982a50546018a06ec3230b11036e1d3871a81ab0a9c2bf40cf8b82506c066c0eb02d502f64d187552ee61d445c4835719cd02ee1938753142d00c64088031064d02e652e8b5c81471a841db4091a75a26843a8874f17120d84627407180e20d7c1ad8c4a80e3308c1b38ce280af1b9417d40518ad60c52022c7270d361cb4394872b1c362044193874f05d61a8c40e403781e6028a003c007000255bc10b951b082e50cc39687290e56204419396a100631d3c40e40078002386c10b400589fe0a2a000c0011e0e00c470d8319046e40fc021800501b6050c003908d006e425c06781e707220e3484f90a902560bcc11a82c52112011412f80b9004242d4087867105864e9a022d4c9050a0f6c3e3808b0fc608141908701218100de1c98004800f0e4c06d81431c3608dc81f80431e0e00c484b80cf216a00dc85c83a921820fb4003812b0722427a01bc0311c3608dc81f80db0286425c06790b5008604b41f580070ffe27041fa90af2162109c1cf8050800f42d484b90c10cde07d409d92cf04be1114a0b400580020c6470d8237207e3c1c8408189000a0b0c17182df2112427c022800704f21e4c17890b503de033409480430062386ca9e83eb00ad001e02280010632062400282df213e0b8c84481ef0586420470d8237207e3c1c85a8007006e015e85c829503de03340948043006254f41ef83ed2162430413c84d90179001e00090b5008a0c640c4800505be427c171908903de0b0c7839081019a386c11b903f0252010c01882f104f2015c01181a3017203740b48233000e12e485c87a9094a06648574057800242d48408f07006207649c18169218219bc11983ed2ebd011600083190312001416f909f05c642241618f072102386c11b903f0252010c84682f3008a42e485a805707ca1294857405783de0334018953c808b40fc84682f303de3c1c84080cd0252010c01b90b5034a07bc1f581b5090a097c92c9096806f3c1c84080cd207e04a40218031088a0f04858845d216a42fc06a8106800b00047839081019a062418c8e1b046e40fc0188005004a00849ad810f213e01e40a390b9008a00dc70d8237207e04a402190b51416015c25d83d1216101160f481ef03e6423484481bb212d00160008f072102033418c8e1b046e40fc018800526b6043c84f8071028e02ec05c90b9006e07a40f9908d04e2425a01bd0b5000f04a402183eb00ae1dbc85884c108ba42fa002c5890002161485a80291e0e420406681891c360c6414a84d5094a42bc1f28427000a42c4ac787fb103e18d42399097088a49d2002c3f32a75000600381890712001c4fb898303120c6400085fd046e0ec4076812b006e213c0b480d303e627540228589092e0a5429a81030976135426c81870122111c08a83df000a1e5a081c06d0aea061a01bc0070632260c00085fd0bee062401b85690b0209fc2304037800e00dc22e8584806f001c00089f70632260c11b83b102562754081964b088a010c2fe85f703121184048855707be04dc2618a23094a05240b28f65006e0bdc1c58168829327dc0c48f1d0062034411d9611047e21ea09bc0070632260c11b83b1025603b41ef8be317ae04543cb88052af20f1c1d183a5026d040e00389830312011418c4091a1ea05947b64001800e260c0c48319000201162c28747052a1622000c0070b0a001c4fb80010b12001c4ea884f02d20c644c182370762062424b829509aa15d429a86710c0a2574048827907720bcc0bc4001800e27dc4c18189008a0a0c08180010692081a022c0070b121114003898303120c6414a830d0dda1bdc18783b9076201140f4812b094a2754081845908ba117c000826d05a625c40f1816901a605243388555259d040e2c2800786320d041c8838d1426001c0d38143071a0f5411b83930722505cb46838504f600940108225021e0b0c36881030af613fc0b84103871e04ac081828b02e301b47bc81712311040e1d585750976497c9c3899d0206544c43e8703044720bc27a410392e62194382400787220c641c68a1307aa08dc1c7834102060eac2bf845d000d040e06d8143071a0f5411181170d3215ec1c983910a1e14340458103040a0b9c087802101720df41c282ea820725cc4e888650205088e1c683d50d421aa435a82d710be4c3c11182ea800f0f741f084c3000d069e06d8143071a0f5411b838f072209e4a0b80b90046008408781a70d520aec159930f070d069e222838d07aa0b9cba181f9034e0bc4186808b0b3e0f2c14083db07560ed41eed17d02e23db21dac4c30f96573a11fc1ef03e60ed40dd816881ab0fac3cb879124ce08fc06a8f1c87ab36840b88e96879f2d3c0a98b548773293c86943b5a196059479843b19dee059482442eb85d620421d5cf7502e246121c7c38f1ded0ea61fd87fe871f05c4831434181b6592c3eb878a85d7285c3a8874d0682205cb4382ea86832fb4b438be8864f0bac5f6431986120c641c6816b12a605c477543199fe23c1c0808099030605ac1c68308858b07a40d282c509725c3418c41c192920702005c3df00150c6e06f956c862b1bc492b421989020e3a07cc6c901f2497a0e8c4ff063d059e28786e927a2059a031c0610646018a0b3c72b2e02143c2a283390432) (ReplayFast.packedGroup 6 0x872007c04d001e255209ac5ab07b103ae33f85752486513452c4059856604b433f8a2b06a22574368872d01d6016498585850926490ca26817680b3018c1599215025a19fc075837f09fe0534176804904720564afb84832bb20162075c37d01d604b4515837f09fe0acc33f868512ce48540a6804d05da018c1a881350092056435384830aea19442d98a3482b30acc34282ed0da2083c25b8017183256cc404413586fa13fc4ae872d26161614b8d84930a9e4d5c921820f01ca1934120412d83f60372095c33306620132085c10b094a00b203ac3d107ae123c9c7806c802701d40958013294a2f02095c55100eb2e24604853f0e82146c0e38047025601d4096868d144e0dec8d48bae825b30241b2853f0e82071c023812b17a20b44442877917e904ae32895f50cfe2d6c0b58bf481eb151439584ff0ac603d40028219045e160207ed38f04ea23a2076c29b205206147b040c98bee2642051c895114e060c0c0409182ba569404780fd2389009680b900f04c63e02001c003043e00ec01281b32d3a0e4418d95ad143d009601d800301be087c39680912c420d4435086a905ae03b40548025019201ec10f8351077a028a064c00301be03b405480250076087c04883510d520dec15f93a106e6588439686a105ae089c1c8837f06fa546c15e81bf2bd657b40519461032a0a3403680c881db00ec10f809106a21aa4b10872d0d420b5c35a948f0005024600180df043e559c048820506fe5d6433f81c68123000c06f821f2ace0e4418d83af0122009c0df40c9a2ee1f2460140918006037c044808d02b500ee1c8814b0006037c10f80912bd600ec2f195670c66009401083511946043c2be83f08123000c04a867f0afa5cec1bf8090812b08140e640038006143c0964003863e0e441ce821f025a00bc1a882530e360814029819f03425b3c0cb800280a704b40ac812d066a0acc368872d00a60a0438b4053ac420df4a4e812d2b4e050c1bd93c904a605c419a81b905860dfc10f968f11c624b411686e924be1bf499981a10116143c09a818d11aa178407683db00da032404a916b22de459482e8f5522e6130c02940c982ea5544838912f1faa454409580c882eb07cc0f4911e826304c45e2415582aa04120b8c37b06fa5162096c37f025a087cb4781c6817b4c2c4a7404f8c5610f2023c38b023a0e4c14f80bd008e051c286804e823b0e4c2c480bd872607ec19140a783d6303204ec0f10a020882018c38d02e212c428684ff0a1e15ec05383e307e202743a5860523b64ce4018409d813a05c4258850d09fe143c2bd814b0726029c1f183f10cfe257451591db006205740d0804d07220df41bd82050b9652742b99567060610dc036883109ee27ec60f8c15062e30b204ec4b1014e024628781c6802b005404e40318af60e4c018872d06a217fc3038a2b11de087c3a5826f01220332018c57b029604740d0804d00621f640678a53038d00c61c9857b034201b43328175006257dcb3a941a806302f401890aa82eb0e4c2fb86070c0a58344a080cf004256dc906960504060814188867f02261f1208ed25b261e00243a5811d27622074b0690ab21524294851844708e905c6258850d07c60fc436884b70d5a052c0d0804d06620e3414040a7814e12c2098cbb70ab62ee2070c32901b9010e02188d6815b03842c2407f96be2d542ad8b5280f31d345c44075981659445f540418b6657842d84035907e1f449fd87010b79004eb9d80130322029c2c4401388321b3c009853d074228949a0835306da00d45aa8b83174e2f941bb809b04264fec97d823c806b029c367880f0a9a5684020401380260e349a040138f1a00d43678013013210640ae963304d201061de86cd00f20fdc9018432806b004c04d9081101e0f3a009c4190d9e1c9c0bc80131e3a38d40c38189042e57e40568a2101565b2c0d68035116a3e740ba90f700ea009403f81ed00820d4c1de81710f86106c21283e504ca09641c48131059254f487240138d9e0cf41d0941b033215ec7ba801302ba3c1c0a983cf142e2f945c1835b0e061bfc1f44013901e1b3c19e81992b425b3c29580128333029c2bf417988321b3c51281790312506c1c98f450ce23dba0c4cf1d2d9619c487b41879e3a07dc86541798f1a10643678c231902337c0d886cd0e6e17f40bc8cdb2b4205542419577194e0704b6790cc82f3146c40b815d1e0e506c8404171a1e6506c7b2416b8b6a0c12031c063035104ce194816b0dce496c2ab838306fe0e141d0817102f2061c2188189055e04cc0d2819917862d940d18bba834b2f645f08b6903471b04b5f419987420dfc373925b0aae05ac0b88187086206241c2838302f206645ba8bed254611f43fa932a83330e841c2837f0dce496c1c1816b02e205e42ab81870862062415781990d822f9418e802a8333188cb5d90bd042a2daa0c4cba117622e9c8ec8ba90f122e920c3c539267505e62ab86e7173a2d845c88b8f172e08540bc853b0ace2e520bcc6c10c461de4b5d88850d2a0aa4419932b03ae2e520b8c37f00c60e841a9815912ee0ada0b5c64f00c659d20b4cb7916f62d2ca318b8a82cb1a840d540d18caa0dd2029c0d100a5052639482dc827704e427d4137800e0ad2060c53f018104b63968a04822b125c16c41078c9e271201ec6e10079))) (q (q (ReplayFast.packedGroup 6 0x21040df803f056d01be0c0820d180501160a583a88087193cb3a82092e6d00e69bb8006803f2d6c3a68b5e8033111400c801f23b2197401c802b0706010a01cc24917d2301440e8bad00722dc200fc24900320574222800b003e010c01990bf03a215f41bc805901061874201804518162ecc13b835f072e42aa02cc24914ad010e00585070dd60a3c0cf81a10722123403780f30e360fd408d85cf26d1007e9f582490032057400581c7008e007c27f80330cfe16d41bc804302ea3022021c03301061b0430e84030a4620e43b292df111e57cc39a81ad06a6296c519403384922044193874d142d00661bf8019001600cc283828f033e06841c880da806709240e38047079a007c04585cb0cfd00661be837f088a0dec124800b0032007c1c9803305664f741b481c72bb2000c33f83910f4d00ce1249417001600cc09f8a38806709241c9838d137a000c097401f8016074200cc1e103be008caec935900e60e341b4836b00ee47c44bf400d8492586a005c019003e00cc2b5856900162f443a68bd48017092401985630ad6006400f80cb001602bc00984ff001900e61af82150bca0d0a016c36900b1004e1248083080614fc51c80470582155c2bd819f03420e3433f83790c3a195c01c874d00260b845d782b300c600b45ad4039808e257433f8bb32bb20dec9c1912b06ce0d945af8b8d00b610acb1080891281002e00c801f019600cc005856b0ad2158c25d8249008e19841608557010614fc0c280431f6637040c380391f3a02ec094819b0f3e1e4408c87b110ea0bc47ca8f81070e4e8c17e8059240100e612482c1032215ec1c683911fa63f3c01c8fc31f7e0fac06b83670e0607cc49892c281ef5dcc1c6837d02c63392065c56b019605fc1c082490a0e0b040cc4097812e2fba065c0330ad615a42b18557003e5b341c0837d14aa286c1ff862301060114605881117661aec0be40458e9a195c5d7403384920b040ca84ff0b1100662b581a302fd002e12482c10ac612ec26b800b046e53ac9e4872d10764fb4022802b003214fc1938e170066300c1928176806720ec70b82c3064a04747048e050e0604e40f982228033092400594eb09ae4f249f68237058220ec02286030ad6158c5f6854106020474b3a80190e9a33fa005c00b0ad6158c019806b0e9a2fba035c24917d900ce005856317d6092426b84df058201aa012c1451789002e12484d7001a092426b82c109620ecc26f84b30d720b2c2b4800b2866138c07b88e10ac624e42b584bb027a037c1c88393006606540e383790cfe18742da89c10b2e0e6c41f8a39111600940b68734806742e47ca8ff1216a427c84b8139019600cc0f98a0a81ef14fc0ca824909ae0032005c2490ac60b04005830905220572005c391049203dc16088cf049203dc27184d7058212ec0ca853f12f204dc46c85e70016271c416813a81ef158c0ae837b01ed068e12482c10a0e4f8c0ccd25f26e60bfa0cac2490af60654602802b0dd60e44b7f4195849215ac606801f18121b541c9867f0b6a2fdc0cf856317da15a45e9855703322d7431695f72d8e005c3018a392dd22ffc44d927d032a1d8c5c581c917390666124801f181215ac1bc86bd072619fc2da856317da15a45e98c0d0af60b042ab81990da24e1c1d9826b2dd106661248bed171609246068393038e19fc2da8379033e065444d96e8832b09240e38c0d25be49f49fd8b5d0c5a5b1c00b8a3917fe21e43b182731761060e5ca91e1172503a68c08fc3204e418c074917c82d700ac601415fadfe1c6c697824a81ab16144ae80d51399051e5f6815f1819034e2608bb6818f0e4492f40bb818e085c069402b8176060c0a384bb001200ac5f5837f03a900ae05d818300560e0c5cd402b817606540c181470c2e00ac5e884030ab20dfc5d786570165015e8d480b28057146c0b580bb032a060c5b9814709760024a3882e917fa0dfc1c681cf175e057401582af042a054c1af91a900ae1304853416b870a060a0a3c183070a02ec5b981830176051c5e8827517bd051e0c180bb07062e6c0ca81830332068c0a394730c7e185c38f80bb175e2fac0b58bfc834702ec5ef419986fe060a0cac0bb031b09246044189840200120c3cf8f00923e320c2d357000d060e330817f8492071a05dc7510ea6092405d8c0c82f3153c2f441778e0638220bac39104ed02ee05d856b02ed02ee124875302ea0cf41c18245173a4e3c1c28bff16ea5aa401581d5017505de3a9824917c205d41c18b9d0ace15b45f68bd3070a2dd410a8347016505d63a9817184920d8a0b5c403042a0cea0adccc91af5056614981ff0735051e27f85450ac615fa002c56328f61cac27f91e10a8a051c002414d8ace070cbb34147846e08640904135826a47bc19282ee826b172409582ee825b20748554117a7424dac1ce410b883e08f2075c2ed072e0772047c50f063d00b61598a2b06a219fc4ae862d2bea325c496821d0c9a565c04485db239e0fd4016405980b20372031c07b00e6003c342405980c604b433f82b30da2259c02c8147092e003c039808f23f228d2047c2b3025a0164515835101e203ac047815b23c20df49ab40eb856604b433f896700b2051c00784a101ca16141598a2b06a202243968117094a128433f895d0da205fc07595ef2e5204d4114810b0c5a) (ReplayFast.packedGroup 6 0x76034808900561b9c1c280f3003a1c4c38a92e300120c4c06d8041015e31c40b840418dce1ca4b1c94bd271e05940e5401d8b6a01a4044802b0dce0e14079863f0e520dfc987822b00a60e0c05d93cd0aa6046406d811b042a0c4c1c8801d0dca1f7418f80af038a1d242d983ad008101a6099806f29364784028837f00d101be1bf91d9023201ac23e80b30c9e02ec0c28383070a015406d80f32cea48dc2dc805080d301d40148385017603cc10a87250c96187c1ff858b031a1af401580890706036c36c82af04b21a5c034806b08fa476408c40698c3e00ac044806f00d20512037c02b011202cc023861f0b1606341ff8445009a02ec0378383070a036c079864b2d4e0964423835302fa33e4166810680df02ec0c6844501ae01640c486d5032601b41c080f280db227c44d940e809b00ac04482b306f60da41be802d06fe19fc0c4819f034202fc03185c9009901a61ff837f07060e1408380bb01b603cc2da87250c960bd40bd80ae80cf497c27f84810dd6093c1e4856900ce0a3a008c02b00ea004408c80d7032601a4028846d07fe1864390806d26c21ba405780b50f7501b6287807500a20ffc06b8193023216d404f80af0dd21674b808067063e059c2ba4069805601a400886610a1e046406b807527da4f4405f80db021a097c1a98371027200fc109806e80d3153c00880d702321b74390807500ee00ac364850f27c607f406d80af0556163401486c52e12215442488710f562172008c74f0022153c30b80750cc22f8c034872d02fe1b2428781fd18022fe4360970910aa212442e815f07660cd419c84b104960b52034cbe3002201d45d980b306be24fc2a7866102fe1b2428781fd180202c404b848317f25c242db810310a9004603a874f178a0ffc33080ff010a185c31e80b30a8200440368bef2cfe1d4c41c876502d62064447850f08a24df41e1832b171900463a78bc501661504330808500ea15140bf86c90a1e1e640b3898f024230041ec83b3078600441b7855700d102163a78be280eb045c03a8bd50e9a1d3c5e88bcf00ff0ca40a04075870601d403f8bcf249e2f1c5c981170e3e0e1402a837f02662d9cb3a8ba317a22ed415782150d76188c042938f179a19140438bc92ece4c2c0a883c52dad021e23e84010659021608b85570ace015c5e4407f972601d4927811700560e141bf934904b62d9c5d1804916fe0fbc0fe8bcc80eb193c3a48bcf005608ac093831e804f15ac27f8027063d01beba8927880a7141c01140458c5a0a7c98a821b0ca6353439e93e9054204d4b45403797d214ec5df4023804e047a00ac34509690046008906f097e41ca008c011234e13248ce4011897e4ea2003c1a1016615f41c9800700221294043401182860e341c88393000e125c2bd93290afa0044286804d094a143c21b960d11de56740929675002a025416d835100461f24004819c804701c440e8a43180500562be838d02860e4c00383910022143402684a5086e47c420584392c1a59d4092959d0af61f6424b932914b64e4c08a874b070e01b406480450f9201c4096401182860044286804c80230e341c980070c6615f400a80110e7a07e4252960d2db100561c68393000e18cc2bd803b013a550c24b93290afa0e0c12384a5033a10dcb0688ef2cea178c04a87c9103a04dc8554011872618cc2bd803b013a0e4424b93290afa0e1c3948009271e0654a218085103a004409b850f034e426a008c6330da208740dc8253272600da003c0072d3a0e340a180a90042043c07784a100460d2ca0d857b0a1a143c026812b005606e41238cf92b6e4e4c601874b02b6004407b8386800f0e3424b8143072215f42bd84a50a1a013400a8a2b12ba5bcc33f852f07520814029800709ee2d42003c4970af625742978131017a0dfc92d838502ba4e4c003814522562d92029c831036e014c03f80c506fe496c0ae83cf272605148544015828615f4286804d0a1e12941c68015040a094c0158bbf036e2d64029c09b0b761e0c1188f5f08463d5a00ac50f005615f4287850d094a15ec1c8838d092e300c00a96cf01e2177419e837f00a6055441889cf00de0d9c61540158af615f42988015000e01d49c783850126505a00ac13b002901d6082842902e9005600a80fd020a20c45df4015979e090c48d8075271e20c400a4087916210dc043959480f700ac180807a834f1f345c341a58bf6183412a40b984a202e20cccb9f01b61d345cd41958c9e015433e415b8492056a0a3c249028d029e12480a6828309240a04015849200520c9c2492625061e1248a38817b092405e40cf8492033a097c249025d0616124832680e309240384169849205a205cc249017106061248378817f092405f417d849215820bbc24903d505ce124817282eb09244ba416d8492064a0a2c249056d04f612489a2827709244a740c58492031209cc249227904de12493b0825309249d6411d8492337208dc24918f904661248be0822f09245e940f384922dd206dc2491739035e1248c0c817709245d840af84922ffa044c249180901ee1248d5480ef09245c5406f84923442028c249178500fe1248b5c805309245fb4027849201442b5938f04ea13fc1859225249e4764378839306fe0e341c88383022e0934b8093c90052009c01084b107a617542a7807b00de)) (q (ReplayFast.packedGroup 6 0x14e4b88402d8076005cb6380b3115a01d400e93e70042061c01480250302192c36186230a820ffc2c5924a805301e45c6401780760dc40148017060e57dc19280450c9e0e1a00bc03b005218b41b888ad00ea0074b638017005a28acb794017807618b41b8819f002e02cc014801d0b6a4f9cb3a802103021814adb835f0c3a1b040d695970b325c9cb888847010614e42f6402d816605240108181030e11bc012402986e218b4016805b2c42000c33e842b2d3a0124b06401d8076003400e88ad00520dc4017802d00b6013415996210722113c90a402f8012003400e80290302035c01d88ad00820dc403a86470c5a063436a85b500b202ec1c08325048e02cc0c3830725ce00bc0cf81a1113659d400b819724fa02bcb069727111214e400c8118805300a405d8009001a016403b803b003a22b406b818d0daa06041c08187005e02cc43c819328f6051a017c0510c3e01d41ff858b0012035c036819301ea051a014c077003a0024006818d0b6a0dec1be8199030e030c60c80ae803b007401780f2803b00fc00480d7001a063436a803b0b6a097c3248211005201dc01a80bb016605f4025940f08a6226c44b806b24fa47040c4965d023200743268651015e222403a401d8012035cb3a8051083a01d42b2801c8097002406b85570082194400e4041832606240a3401d92ba59d4028820b261601aa000c5b50002061c020802d29be0e741b5804b01ae192400e404b873a0dac1a982fd016605842c2800b005a25740c0878b0d82155c04185750a7e4cfc3bc8025111a42f496f8b8127f62d4a020c3870003143cb66837d00b2286c0008541016500860a78bb28003143c02582970cfe0df402c81610b0a0cfc0c086c112ce010403985db2d9a5b1c51785b5060a05a400080c901ca01749318299016657e405580cb00420d2c2ba4001816e036436880b3019600042ba9633120e14ac653404b852e25744b396cd2d8e067ca0d808b0afa15ec0598159017a00041be809080830a5c06e867f070a01042e9806080830a5c33f80dd12ce01041be833f0c5617ecb63866104be01645178a1b02c2161407d80b303a6150404d88cb1e3a3d147a9887f033607cc14440418256537a017c00d00120df41c08058805300340c6803f003a00240c0837b2d3202ea00ec03f01e6003400480db00b200bc020803500ee00740144035801a0da4159802d033e068433f8a2b0722018c1a882e703b652740de8a59009a5762014c00d0422063418b82ab006a02bc21a8028806b00240c680d70e421934b3a818100a2162c31087d3006a1edc0858770808300bc01dc047016500be004800d02fd007609780b2802b0dac2bd803a801b143c006871b07220372006c01d035a02cc9f180db001a174404480290c2a16d400480d7002a02bc9b98119005e01ac0bb85a111364b7c93e85990ec61a1c2f58138803b02cc9f180db001a1744014800901ae005405786db0b1a1c849b98119003a01dc15586c5005e01ac0bb847d26f21682017c089001200468f08010803b4f8c006937302320fe400480d7066a4f2c133824b272602ec29c835327a61514035400d801a4f8c06d400d8012035c00a80af0c821b6c178801d0e3600bc2da925f023201042d0889b112e49f48e088892452168c3b18075038a00341df865f009601dc09c82af016617acb58806b007e086c15c837112aa10ea025c015015e007492f81190012035c36d80410b42226439082ab009601ac23e85210051012e00e925f0232002406b8015015e1c6c02085a10b6a226c93e888923c201d2020c00901ae029c8f08192803b0bc400480d7002a02bc1898335066e0ce40258077055601042da93c701e6014c00e88990fb6044200ec3370012035c00a80af0db60074070808880a701f42da800901ae005405786410db6046402988bd003a064c04486510245014e00480d70c82226c44b927d238222249148075038a095c1be803f28ba02ea020c33500ee0aac19b83130012035c00a80af0c821b6c39080290d8a017c08c80e1011200742db889b113249f43ed88130b46131c17c40158dd24d549e880770dd2002406b85b50b8e173c2e6808900521854362801506f6036c36f801d11364b7c9fd8599007e06b4b7f836b0672012c032825301be037200ad3e327a201dc05d82ad00521b142e380890c2a17342e785b50dd2002406b872101b61b7c3b6803f003a226c44c92df0fa214842cc859708f606b41d986c92dfe0c4c19c8065002a069425a83532ccd00563648015095d007631d92e70aae022c18f40098e5201a4044838500561b9c02981190012096c03b801d015e0e0c1bf80db017600a439280410fde1b1c23d847d0d920344475806b0e2615c4af0404180d20224015838500a6096c03b838306fe02ec06d80f300824a8a00ec069011200ac1c2801d00a6096c03b80090cda1b9c079838301b60aac9e383132dfd014e1c18053015e09d4034808900560e1400e866d01e6036c3b1921110b6206c42a8053015e163413a807500d2022400e86710cd20e14079863f0aae15bc0358723080609848da405384ea01d4034808900560e1400e86710cd203cc31f87290caa4e3c1bf96770aae02ec08e806b00520854201858b236a2054228822b090203e41df886e803b01a4044802b0d920072020c3570165) (q (ReplayFast.packedGroup 6 0x14008400b800600043a78009173e185c0058b8d001a2f8c372847d016614fc278858b17f1003600180010e9e00345d9802b034604fa006c0b3000600043a7800b171a0d640048b9f055600ac30b853f26fa054c442883323ba4f0442985570be6023c0d780c717c5002e00180010e9e00245cf802b27ba2f8c05986e500162ecc1578bf906be14fc3608524801700040158335266616d4001874f0d7e30040048b9f06fa099c5bb81ad0ec6215442495f317f1002600087990055000e004800d001d00060008002800f198404b806a8007002c00180890e3e01d40098741004e0dfc084947128de2f745d68b9917f6300c23e82af0d76001c27c870101cd004e0098bad180e002c03a80030112005c0bc8bf317ba162c30e847d0dba00545cc817f016614fc2788b8706d2043200bc013175a0dec0bf8089177e188c001851b006e004c5d68c07001601d40338bdd02aa4cb43b2888f113a02cc9be8b870d7e0df41434013980e002c03a800302fe1e645cc82af00ce2f742f580b28017000c044800b175a004c603802717ba0e0c2ac8b99055e015a009c00b175a000c28d80890aba02cc29f835f00324f4c5ee400b86fe301c1bd8b990dbe000c2ae851b011202cc29f80192da62f72003cb71070a301a001cbe90006001c1bf817e800f005c00182f10f8a0224005801d0ace4c2c1fe8545065e054400b801b0dde1e8402a8385000e004c1a98bad177e2fec5b882af0c4653ca009c0891266004c5ac8bad17f62dc4189834e800f038c2a28007029900762a2832f0f42159cb4e80ac80072fa4001800b002e2f741bf8c0723c201d40b38bfb01020df45b8400380060eec5f4400397d2002c00b808917ba301c5d684830a8a4784287899f0dca0abc00196c500ea0404973889b113249f43e8801f06260cd400e8b86803f5c0499986e90b6a22245fd401d8d860d64167400b803e0dfc005801d00f5007e013801d002e0bc4052800b803a2c8c281925f0722002c18f401d802e0bc4002401b8ace5d84a36401797320e0c00acc0701121e64bb94013873a015401d817f07260502007c00102fd001e28780070056004a003c57d09fe001c00780b30062128c286808b034215ec1c9814b01aa19fc2e591db040a22bc0ae971b071a055c64b8145019e033400b804328660672009c50d0116003c27f80b3000e06842bd857d002600541c68017a31240a4076816f011a05748554015801e13fc00380b30a1a022c009857d0062128c24a81a10af6000c9c78383070a0e344579419002a022429f854117d24fdc5df4015807203a2009c13d05ca01c2001c105238a000a007c4ff071a0e4400383af072600541bf872d034215ec2be80b3001e566ca0d8217011a067409790ab13ea4622007c57d07220e4c2bd81a1067a0dfc00a8007075e0df41bd8013011602cc287803100561cb400b834d12de4ddc0f286fb0036003c0b68155025207fc4de401b872603544ce843f0c9a19ea00bc12f0199004e28b83fb12ce05cc007c00f0146566c089400f82aa300c09489ce80075da4603400181660004023867e800300ec00e800300fe003c000864f2cea0e140098ba1175e2d3c5b183950c460e0c5c7838516c61c7c5d4858b01660a74446888524fa5a4caf2807528e22eaa009c001007601fc32796750706003c001801d00260fec1c280b3002e006c5dd8bc117221b04b4c82af16fa0b1c36885390276159c19785dd01e2252a00dc541003e1aec163801b055e2d8200fcbf516e61b0400dc5410c4a4d0c163845502a60abc0c1401781722d445ad8b4d1692188c2a086bb055e0e54b5d401380020e1401d807f0c9e59d40078003003a004c5a88b5b1692188c35d80b303aa03141e793428027000401d807f001e000c00e85b506ba0e14327924f2cea0e0c0f880b303aa0644a0c941b071a057409d801300924e3c00b80c102a60d549c880d32075005e5eb8beb172a2f9c5b586bb055e19140e7803d0fbd004e09d835d1ebe058c04d8bb88003007403f80010052003c0108003003e16d4b4a8180800301fc0c080b3003a004c0b086c10b16003c03f80210006007c01d895d000216242c282b107020fec2ab81870182020cb70807526e20094bbd801b094a1a12009c0b303220074360800f00fe0084001801f06ba189401d85b512ba004c29c80490e6a223444792df0f3a57cc2cb81ad0766005c080802d03160544019825d01d500b604c809b0886009200bd41d031e009404c804e80270074360800f00fe000c009801712925d041c68a5a802f02ccabb802101060e340b140138166008400f821306ba18940cc80132aee020c019853f24f6214a009c0b30322008400f821306ba05440ae959d10a659ac3f980250f3a15048d7400f80fe000c00e803b0b6a0dfc4ae837b0002067c0d080b30302004c01486d106d20acc1c885af00c60b9c0078197037a259c05095d88027007c18285390a8214fc0128083087e56748d840038076000c09987990652004c1ce836b2db9004e38880e0800700ec00b837f06f6000c000c00101b9000e01d8017003a00b4017837d00b6546c1bf836b115a01d4001969d016609f4009402facea10acb06402d86d605840248002802f005c01d801d0b6a02cc51996c7005a4f9cb3a8021030e00a40c086050c3a085448185f50766) (ReplayFast.packedGroup 1 0xa001c011800303e20e4494f802b0001001e0008245000b0004004800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33382 : (runProg 6 (evenMask 217) (s33382,get4 s33382 0) p33382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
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
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h95 h96 h104 h106 h112 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33382 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7077,(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),Z4410,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R (R Z5050 u15 15) u79 79),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6238,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3866,Z7303,(R u1 Z176 1)⟩,⟨Z1185,(R Z4686 u114 114),Z1185,Z1185⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5336,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z2911 u104 104) u128 128),Z6506,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4056 u15 15) u79 79),Z7484,Z440⟩,⟨(R u95 Z1372 95),(R Z4822 u78 78),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u106 Z2270 106),(R Z5693 u114 114),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u64 Z3070 64),Z6769,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z668,Z4234,(R Z7755 u104 104),Z668⟩,⟨(R u96 (R u95 Z1584 95) 96),(R (R Z4943 u15 15) u79 79),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u112 (R Z2502 u104 104) 112),Z5954,(R u112 (R Z2502 u104 104) 112),(R u112 (R Z2502 u104 104) 112)⟩,⟨Z3386,Z6897,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,Z7125,(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),Z4510,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1933,Z5101,Z1933,Z1933⟩,⟨(R u53 Z2760 53),Z6294,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z251,Z3889,Z7350,Z251⟩,⟨Z1224,Z4717,Z1224,Z1224⟩,⟨(R u106 Z2175 106),Z5394,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2934 121),Z6610,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4097 u15 15) u79 79) u114 114),Z7578,(R Z544 u79 79)⟩,⟨(R Z1419 u32 32),(R Z4875 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2318,Z5722,Z2318,Z2318⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6791,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4270,(R Z7837 u104 104),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u1 Z1668 1),(R (R Z4967 u15 15) u79 79),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2623,Z6016,Z2623,Z2623⟩,⟨Z3470,Z6946,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3754,Z7190,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,Z4589,Z1108,Z1108⟩,⟨Z1975,Z5169,Z1975,Z1975⟩,⟨(R u53 Z2817 53),Z6354,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z3984 u78 78),Z7393,(R Z333 u79 79)⟩,⟨Z1282,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1282,Z1282⟩,⟨Z2196,(R Z5496 u114 114),Z2196,Z2196⟩,⟨(R u57 Z2951 57),Z6690,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4118 u15 15) u79 79),Z7650,(R u68 Z581 68)⟩,⟨(R Z1470 u31 31),(R Z4900 u78 78),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2368,(R Z5804 u114 114),Z2368,Z2368⟩,⟨Z3211,Z6822,Z3211,Z3211⟩⟩,⟨⟨(R Z915 u114 114),Z4309,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1773,(R (R Z4999 u15 15) u79 79),Z1773,Z1773⟩,⟨Z2673,Z6088,Z2673,Z2673⟩,⟨Z3540,Z6989,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R Z7251 u104 104),(R u68 Z160 68)⟩,⟨Z1132,Z4633,Z1132,Z1132⟩,⟨(R Z2024 u104 104),Z5283,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2859,Z6430,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4025 u78 78) u114 114),Z7434,(R u68 Z372 68)⟩,⟨Z1328,(R Z4767 u78 78),Z1328,Z1328⟩,⟨Z2232,(R Z5576 u114 114),Z2232,Z2232⟩,⟨(R u57 Z3013 57),Z6736,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4170,Z7694,(R Z650 u78 78)⟩,⟨Z1517,(R (R Z4922 u15 15) u79 79),Z1517,Z1517⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z5856 u114 114),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3331,Z6845,Z3331,Z3331⟩⟩,⟨⟨Z969,Z4364,Z969,Z969⟩,⟨(R u4 Z1827 4),(R (R Z5027 u15 15) u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z6158,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3581,Z7048,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7082,(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z4470,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R (R Z5054 u15 15) u79 79),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),Z6252,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3875,Z7316,(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),Z4694,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2121 121),(R Z5357 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),Z6522,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4063 u15 15) u79 79),Z7502,(R Z466 u42 42)⟩,⟨Z1377,(R (R Z4843 u78 78) u114 114),Z1377,Z1377⟩,⟨Z2276,(R Z5697 u114 114),Z2276,Z2276⟩,⟨Z3086,Z6776,Z3086,Z3086⟩⟩,⟨⟨Z672,Z4245,Z7763,Z672⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z4949 u15 15) u79 79),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),Z5970,(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,⟨Z3415,Z6910,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,Z7134,(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),Z4524,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z5114,Z1939,Z1939⟩,⟨(R u117 Z2781 117),Z6306,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3910,Z7358,(R Z276 u78 78)⟩,⟨Z1235,Z4724,Z1235,Z1235⟩,⟨(R u106 Z2179 106),(R Z5407 u114 114),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2938 121),(R Z6630 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4102 u15 15) u79 79),Z7590,(R u4 Z551 4)⟩,⟨Z1424,(R Z4882 u78 78),Z1424,Z1424⟩,⟨Z2325,Z5728,Z2325,Z2325⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6796,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4281,Z7846,(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z6034,Z2645,Z2645⟩,⟨Z3489,Z6961,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,Z7198,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,Z4606,Z1116,Z1116⟩,⟨Z1984,Z5186,Z1984,Z1984⟩,⟨(R u53 Z2821 53),Z6374,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3988 u78 78),Z7401,(R u4 Z340 4)⟩,⟨Z1302,(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),Z1302,Z1302⟩,⟨Z2207,Z5504,Z2207,Z2207⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6718,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4126,Z7668,(R u68 Z589 68)⟩,⟨(R u95 Z1475 95),(R (R Z4904 u15 15) u79 79),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u112 Z2377 112),Z5816,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u95 Z3257 95),Z6827,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z924,Z4325,Z924,Z924⟩,⟨Z1796,(R (R Z5004 u15 15) u79 79),Z1796,Z1796⟩,⟨Z2698,Z6106,Z2698,Z2698⟩,⟨Z3548,(R Z7016 u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3809,Z7275,(R u68 Z164 68)⟩,⟨(R Z1153 u31 31),Z4641,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2028 u104 104),Z5291,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u64 Z2874 64),Z6453,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4033 u78 78),(R Z7447 u104 104),(R u1 Z389 1)⟩,⟨Z1337,(R (R Z4793 u78 78) u114 114),Z1337,Z1337⟩,⟨Z2237,Z5585,Z2237,Z2237⟩,⟨(R u121 Z3027 121),Z6743,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z656,Z4178,Z7713,Z656⟩,⟨(R u96 Z1527 96),(R (R Z4928 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u112 Z2432 112),(R Z5861 u114 114),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3351,(R Z6863 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z978 4),Z4373,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),(R (R Z5032 u15 15) u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),Z6178,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3587,Z7057,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7107,(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R Z4489 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),Z5072,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2752 117),(R Z6270 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3879,Z7333,(R u65 Z213 65)⟩,⟨Z1212,Z4699,Z1212,Z1212⟩,⟨(R u121 Z2128 121),Z5368,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R Z6546 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,(R (R Z4073 u15 15) u79 79),Z7518,Z493⟩,⟨Z1391,(R (R Z4853 u78 78) u114 114),Z1391,Z1391⟩,⟨(R u112 (R u106 Z2281 106) 112),Z5703,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3098,Z6781,Z3098,Z3098⟩⟩,⟨⟨Z758,Z4250,(R Z7805 u104 104),Z758⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z4954 u15 15) u79 79),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5986,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,Z6920,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,(R Z7161 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,Z4538,Z1087,Z1087⟩,⟨Z1949,Z5139,Z1949,Z1949⟩,⟨(R u117 Z2788 117),(R Z6326 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3938,Z7379,(R Z302 u15 15)⟩,⟨(R u121 Z1265 121),Z4729,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2184 106),Z5414,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2942 121),Z6646,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4109 u15 15) u79 79),Z7633,(R u4 Z560 4)⟩,⟨(R u96 Z1431 96),(R (R Z4892 u78 78) u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2344,(R Z5741 u114 114),Z2344,Z2344⟩,⟨(R u64 Z3171 64),Z6802,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z882,Z4294,Z882,Z882⟩,⟨Z1706,(R (R Z4977 u15 15) u79 79),Z1706,Z1706⟩,⟨Z2661,Z6050,Z2661,Z2661⟩,⟨Z3498,(R Z6976 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3783,Z7231,(R u4 Z152 4)⟩,⟨Z1122,Z4614,Z1122,Z1122⟩,⟨Z1998,Z5191,Z1998,Z1998⟩,⟨(R u117 Z2835 117),Z6390,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3994 u78 78),Z7412,(R u4 Z347 4)⟩,⟨Z1312,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1312,Z1312⟩,⟨Z2219,Z5528,Z2219,Z2219⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6724,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z599,Z4134,Z7679,Z599⟩,⟨Z1498,(R (R Z4909 u15 15) u79 79),Z1498,Z1498⟩,⟨(R u112 (R u106 Z2386 106) 112),Z5830,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R u64 Z3269 64),Z6834,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z938,Z4350,Z938,Z938⟩,⟨Z1813,(R (R Z5009 u15 15) u79 79),Z1813,Z1813⟩,⟨Z2709,Z6122,Z2709,Z2709⟩,⟨Z3566,(R Z7025 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,Z7284,(R u68 Z168 68)⟩,⟨Z1161,(R Z4674 u114 114),Z1161,Z1161⟩,⟨Z2040,Z5306,Z2040,Z2040⟩,⟨(R u64 Z2879 64),(R Z6470 u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4038 u78 78),(R Z7462 u104 104),(R u65 Z418 65)⟩,⟨Z1341,(R Z4797 u78 78),Z1341,Z1341⟩,⟨Z2241,Z5659,Z2241,Z2241⟩,⟨(R u121 Z3037 121),Z6749,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z660,Z4190,Z7723,Z660⟩,⟨(R u96 Z1537 96),(R (R Z4933 u15 15) u79 79),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2441,Z5865,Z2441,Z2441⟩,⟨Z3357,(R Z6871 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z986 4),Z4389,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),Z6202,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3594,Z7064,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z7116,(R u65 Z23 65)⟩,⟨(R u53 Z1043 53),Z4498,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,Z5084,Z1924,Z1924⟩,⟨(R u53 Z2756 53),Z6278,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,Z3883,Z7341,Z228⟩,⟨Z1218,Z4706,Z1218,Z1218⟩,⟨(R u106 Z2167 106),Z5386,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2930 121),Z6558,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4080 u15 15) u79 79),(R Z7540 u104 104),(R Z518 u15 15)⟩,⟨(R Z1415 u32 32),(R Z4857 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2287 112),Z5707,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3102,(R Z6787 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),Z4257,(R Z7820 u104 104),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1646 96),(R (R Z4962 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2582,Z6002,Z2582,Z2582⟩,⟨Z3430,Z6936,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3738,Z7173,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,Z4546,Z1098,Z1098⟩,⟨(R Z1971 u104 104),Z5162,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2807 53),Z6336,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7388,(R Z328 u79 79)⟩,⟨(R u121 Z1274 121),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2188 106),Z5430,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2946,(R Z6666 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4113 u15 15) u79 79),Z7644,(R u4 Z566 4)⟩,⟨(R u96 Z1439 96),(R Z4896 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2348,Z5751,Z2348,Z2348⟩,⟨(R Z3206 u128 128),Z6814,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z901,Z4302,Z901,Z901⟩,⟨(R u106 Z1743 106),(R (R Z4994 u15 15) u79 79),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2668,Z6070,Z2668,Z2668⟩,⟨Z3531,Z6985,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3789,(R Z7242 u104 104),(R u4 Z156 4)⟩,⟨Z1126,Z4620,Z1126,Z1126⟩,⟨Z2018,Z5234,Z2018,Z2018⟩,⟨(R u117 Z2845 117),Z6410,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4008 u78 78),Z7427,(R u68 Z361 68)⟩,⟨Z1320,(R Z4763 u78 78),Z1320,Z1320⟩,⟨Z2223,Z5556,Z2223,Z2223⟩,⟨(R u57 Z3003 57),Z6732,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4157,Z7690,(R (R Z646 u78 78) u79 79)⟩,⟨Z1507,(R (R Z4917 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2412,Z5835,Z2412,Z2412⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z6841,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨Z964,Z4358,Z964,Z964⟩,⟨Z1817,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1817,Z1817⟩,⟨(R Z2715 u114 114),Z6142,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3574,Z7032,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,Z7296,(R u68 Z172 68)⟩,⟨(R u95 Z1172 95),(R Z4681 u114 114),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R Z2056 u48 48),Z5311,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2907 u128 128),Z6486,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4048 u78 78),(R Z7477 u104 104),(R u65 Z427 65)⟩,⟨(R Z1364 u31 31),(R (R Z4807 u78 78) u114 114),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2265 u42 42) u48 48),Z5678,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 Z3041 121),Z6764,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z664,Z4206,(R Z7748 u104 104),Z664⟩,⟨(R Z1551 u78 78),(R (R Z4937 u15 15) u79 79),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u112 Z2484 112),Z5869,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3380,Z6878,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z999 68),Z4402,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z6218,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3620,Z7070,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7078,(R u1 Z6 1)⟩,⟨(R u68 Z1010 68),Z4414,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R (R Z5051 u15 15) u79 79),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),Z6242,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3868,Z7304,(R u1 Z180 1)⟩,⟨Z1186,(R Z4689 u114 114),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5337,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2916 57),(R Z6510 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z461,(R (R Z4058 u15 15) u79 79),Z7491,Z461⟩,⟨(R u95 Z1373 95),(R Z4825 u78 78),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u106 Z2271 106),(R Z5694 u114 114),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u64 Z3071 64),(R Z6773 u104 104),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z669,Z4237,(R Z7757 u104 104),Z669⟩,⟨(R u96 (R u95 Z1586 95) 96),(R (R Z4944 u15 15) u79 79),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R (R u112 Z2503 112) u128 128),Z5958,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3390,Z6905,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R Z7131 u104 104),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),Z4517,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1935,Z5111,Z1935,Z1935⟩,⟨(R u53 Z2761 53),Z6298,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z264,Z3892,Z7355,Z264⟩,⟨(R u96 Z1226 96),Z4718,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2176 106),Z5395,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2935 121),Z6614,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7581,(R Z545 u79 79)⟩,⟨(R Z1420 u32 32),(R Z4879 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2319,Z5723,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6793,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z811,Z4272,(R Z7838 u104 104),Z811⟩,⟨(R u1 Z1672 1),(R (R Z4968 u15 15) u79 79),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,Z6018,Z2634,Z2634⟩,⟨Z3471,Z6949,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3756,Z7191,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1110,(R Z4597 u114 114),Z1110,Z1110⟩,⟨(R Z1976 u104 104),Z5170,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2818 53),Z6358,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,(R Z3985 u78 78),Z7398,Z334⟩,⟨Z1288,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1288,Z1288⟩,⟨Z2198,(R Z5498 u114 114),Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z6694,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4120 u15 15) u79 79),(R Z7661 u104 104),(R u68 Z583 68)⟩,⟨(R Z1471 u31 31),(R Z4901 u78 78),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2370 u42 42) u48 48),Z5808,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u64 Z3219 64),(R Z6823 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z916 u114 114),Z4310,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1782,(R (R Z5000 u15 15) u79 79),Z1782,Z1782⟩,⟨Z2677,Z6090,Z2677,Z2677⟩,⟨Z3545,Z6997,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,Z7253,(R u68 Z161 68)⟩,⟨Z1135,Z4634,Z1135,Z1135⟩,⟨(R Z2025 u104 104),Z5287,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u64 Z2868 64),Z6434,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4026 u78 78) u114 114),Z7439,(R u68 Z377 68)⟩,⟨Z1331,(R Z4773 u78 78),Z1331,Z1331⟩,⟨Z2233,Z5582,Z2233,Z2233⟩,⟨(R u57 Z3014 57),Z6737,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z653,Z4172,Z7695,Z653⟩,⟨Z1518,(R (R Z4923 u15 15) u79 79),Z1518,Z1518⟩,⟨(R u112 Z2428 112),(R Z5858 u114 114),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3335,Z6846,Z3335,Z3335⟩⟩,⟨⟨Z970,Z4365,Z970,Z970⟩,⟨(R u4 Z1828 4),(R (R Z5028 u15 15) u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),Z6162,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3583,Z7053,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,Z7085,(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),Z4478,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R (R Z5055 u15 15) u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),Z6254,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3876,Z7321,(R u65 Z207 65)⟩,⟨(R Z1208 u32 32),Z4696,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),Z5359,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z6526,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4064 u15 15) u79 79),Z7508,(R u106 Z476 106)⟩,⟨(R u95 Z1384 95),(R Z4846 u78 78),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2278,Z5698,Z2278,Z2278⟩,⟨Z3087,Z6777,Z3087,Z3087⟩⟩,⟨⟨Z676,Z4246,Z7764,Z676⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z4950 u15 15) u79 79),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5974,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,Z6912,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,Z7135,(R u65 Z33 65)⟩,⟨Z1070,(R Z4529 u114 114),Z1070,Z1070⟩,⟨Z1942,Z5134,Z1942,Z1942⟩,⟨(R u117 Z2782 117),Z6310,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3914,Z7359,(R Z279 u78 78)⟩,⟨(R u57 Z1239 57),Z4726,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2180 106),Z5409,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2939 121),Z6634,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4104 u15 15) u79 79),Z7593,(R u4 Z554 4)⟩,⟨(R u96 Z1425 96),(R (R Z4889 u78 78) u114 114),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2334,Z5729,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6798,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4282,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R (R Z4974 u15 15) u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z6038,Z2647,Z2647⟩,⟨Z3491,Z6964,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,Z7202,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,Z4608,Z1118,Z1118⟩,⟨Z1986,Z5188,Z1986,Z1986⟩,⟨(R u53 Z2822 53),(R Z6378 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3990 u78 78),Z7407,(R u4 Z341 4)⟩,⟨Z1305,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1305,Z1305⟩,⟨Z2210,Z5505,Z2210,Z2210⟩,⟨(R u121 Z2976 121),Z6719,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4130,(R Z7673 u104 104),(R u68 Z590 68)⟩,⟨(R u95 Z1476 95),(R (R Z4905 u15 15) u79 79),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u106 Z2379 106),(R Z5824 u114 114),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3258 u128 128),Z6829,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z926,Z4326,Z926,Z926⟩,⟨Z1797,(R (R (R Z5006 u15 15) u79 79) u114 114),Z1797,Z1797⟩,⟨Z2699,Z6110,Z2699,Z2699⟩,⟨Z3550,Z7017,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3823,(R Z7278 u104 104),(R u68 Z165 68)⟩,⟨(R Z1155 u31 31),Z4642,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2031,(R Z5301 u114 114),Z2031,Z2031⟩,⟨(R u64 Z2876 64),Z6454,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4034 u78 78),Z7448,(R u1 Z392 1)⟩,⟨Z1338,(R Z4794 u78 78),Z1338,Z1338⟩,⟨Z2238,Z5586,Z2238,Z2238⟩,⟨(R u121 Z3028 121),Z6744,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z657,Z4180,Z7715,Z657⟩,⟨(R u96 Z1528 96),(R (R Z4929 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u112 Z2433 112),(R Z5862 u114 114),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3352,Z6864,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z980 4),Z4374,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),(R (R Z5033 u15 15) u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),Z6182,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3589,Z7058,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7108,(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R Z4490 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z5074,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,(R Z6272 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),Z3880,(R Z7337 u104 104),(R u65 Z214 65)⟩,⟨(R u96 Z1213 96),Z4700,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2163 106),Z5369,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2927 57),Z6550,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4076 u15 15) u79 79),Z7523,(R Z514 u15 15)⟩,⟨Z1394,(R Z4854 u78 78),Z1394,Z1394⟩,⟨(R u106 Z2282 106),Z5704,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3099 u128 128),Z6782,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4252,Z7812,(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z4955 u15 15) u79 79),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5989,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,Z6922,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,Z7163,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z4541,Z1088,Z1088⟩,⟨Z1959,Z5144,Z1959,Z1959⟩,⟨(R u117 Z2789 117),Z6330,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3942,Z7381,(R Z303 u15 15)⟩,⟨(R u121 Z1268 121),Z4730,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2185 106),Z5415,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2943 121),(R Z6654 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4110 u15 15) u79 79),Z7636,(R u4 Z561 4)⟩,⟨(R u96 Z1432 96),(R (R Z4893 u78 78) u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2345,Z5743,Z2345,Z2345⟩,⟨(R u64 Z3174 64),Z6803,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z885,Z4297,Z885,Z885⟩,⟨Z1712,(R (R Z4978 u15 15) u79 79),Z1712,Z1712⟩,⟨Z2665,Z6054,Z2665,Z2665⟩,⟨Z3505,Z6978,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,(R Z7232 u104 104),(R u4 Z153 4)⟩,⟨Z1123,Z4616,Z1123,Z1123⟩,⟨Z2001,Z5192,Z2001,Z2001⟩,⟨(R u117 Z2836 117),Z6394,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4001 u78 78),Z7419,(R u4 Z351 4)⟩,⟨Z1313,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1313,Z1313⟩,⟨Z2220,Z5529,Z2220,Z2220⟩,⟨Z2999,(R Z6725 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z609,Z4141,Z7683,Z609⟩,⟨Z1500,(R (R Z4912 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u112 Z2388 112),Z5831,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u64 Z3275 64),Z6835,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z941,Z4353,Z941,Z941⟩,⟨Z1814,(R (R Z5010 u15 15) u79 79),Z1814,Z1814⟩,⟨Z2710,Z6126,Z2710,Z2710⟩,⟨Z3568,Z7027,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,Z7287,(R u68 Z169 68)⟩,⟨(R u95 Z1163 95),(R Z4677 u114 114),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R Z2052 u48 48),Z5308,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2892,Z6474,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z421 65),(R Z4042 u78 78),Z7464,(R u65 Z421 65)⟩,⟨Z1349,(R Z4798 u78 78),Z1349,Z1349⟩,⟨Z2242,Z5660,Z2242,Z2242⟩,⟨(R u121 Z3038 121),Z6757,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z661,Z4193,Z7724,Z661⟩,⟨(R u96 Z1539 96),(R (R Z4934 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2444,Z5866,Z2444,Z2444⟩,⟨Z3359,(R Z6872 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z987 4),Z4390,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z6206,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3595,Z7065,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7118,(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),Z4501,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,Z5086,Z1925,Z1925⟩,⟨(R u53 Z2757 53),Z6280,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z248,Z3884,Z7343,Z248⟩,⟨(R u96 Z1219 96),Z4708,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2169 106),Z5387,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2931 121),Z6562,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4086 u15 15) u79 79),Z7571,(R Z540 u79 79)⟩,⟨(R Z1416 u32 32),(R Z4858 u78 78),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2295,(R Z5719 u114 114),Z2295,Z2295⟩,⟨(R Z3103 u128 128),Z6788,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4258,(R Z7821 u104 104),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1649 96),(R (R Z4963 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2583,(R Z6006 u104 104),Z2583,Z2583⟩,⟨Z3451,(R Z6940 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,Z7178,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,Z4549,Z1100,Z1100⟩,⟨(R Z1972 u104 104),Z5163,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2808 53),Z6338,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z3977 u78 78),Z7389,(R Z329 u79 79)⟩,⟨(R u121 Z1277 121),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z5476,Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z6674,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4114 u15 15) u79 79),(R Z7646 u104 104),(R u68 Z574 68)⟩,⟨Z1444,(R Z4897 u78 78),Z1444,Z1444⟩,⟨Z2356,Z5792,Z2356,Z2356⟩,⟨(R Z3207 u128 128),Z6818,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z911,Z4304,Z911,Z911⟩,⟨(R u106 Z1749 106),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2669,Z6074,Z2669,Z2669⟩,⟨Z3534,(R Z6986 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3791,Z7244,(R u4 Z157 4)⟩,⟨Z1127,(R Z4625 u114 114),Z1127,Z1127⟩,⟨Z2020,Z5255,Z2020,Z2020⟩,⟨(R u117 Z2846 117),Z6418,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4013 u78 78),(R Z7428 u104 104),(R u68 Z365 68)⟩,⟨Z1322,(R Z4764 u78 78),Z1322,Z1322⟩,⟨Z2224,Z5562,Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z6733,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4158,(R Z7691 u104 104),(R (R Z647 u78 78) u79 79)⟩,⟨Z1508,(R (R Z4918 u15 15) u79 79),Z1508,Z1508⟩,⟨Z2413,Z5836,Z2413,Z2413⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),(R Z6842 u104 104),(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩,⟨⟨Z966,Z4360,Z966,Z966⟩,⟨Z1818,(R (R Z5024 u15 15) u79 79),Z1818,Z1818⟩,⟨(R Z2716 u114 114),(R Z6146 u104 104),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3575,Z7038,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3859,Z7297,(R u68 Z173 68)⟩,⟨(R u95 Z1175 95),(R Z4682 u114 114),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2083,Z5312,Z2083,Z2083⟩,⟨(R Z2908 u104 104),Z6493,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4050 u15 15) u79 79),Z7479,(R u65 Z428 65)⟩,⟨(R Z1367 u31 31),(R Z4809 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2266 u42 42),Z5683,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3050,Z6766,Z3050,Z3050⟩⟩,⟨⟨Z665,Z4218,Z7749,Z665⟩,⟨(R u96 (R u95 Z1580 95) 96),(R (R Z4938 u15 15) u79 79),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u112 Z2487 112),Z5871,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3382,Z6879,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1002 68),Z4405,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R (R Z5047 u15 15) u79 79),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),Z6222,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3633,Z7071,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7079,(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),Z4417,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),(R (R Z5052 u15 15) u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),Z6248,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3873,Z7305,(R u1 Z186 1)⟩,⟨(R Z1203 u32 32),(R Z4690 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5338,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2917 57),Z6514,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4059 u15 15) u79 79),Z7494,(R Z462 u42 42)⟩,⟨(R u95 Z1374 95),(R Z4838 u78 78),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u112 Z2273 112),(R Z5695 u114 114),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3072,Z6774,Z3072,Z3072⟩⟩,⟨⟨Z670,Z4238,Z7759,Z670⟩,⟨(R u96 (R u95 Z1588 95) 96),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),Z5962,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3412,Z6906,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,Z7132,(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),Z4520,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1936,Z5112,Z1936,Z1936⟩,⟨(R u53 Z2762 53),Z6302,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z270,(R (R Z3898 u15 15) u79 79),(R Z7356 u104 104),Z270⟩,⟨(R u96 Z1228 96),Z4721,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2177 106),Z5396,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2936 121),Z6618,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z7582 u104 104),Z546⟩,⟨(R u96 Z1421 96),(R Z4880 u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2320,(R Z5726 u114 114),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6794,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4277,(R Z7840 u104 104),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),(R (R Z4970 u15 15) u79 79),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2635,Z6022,Z2635,Z2635⟩,⟨Z3472,Z6959,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,Z7195,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1113,(R Z4598 u114 114),Z1113,Z1113⟩,⟨Z1977,Z5171,Z1977,Z1977⟩,⟨(R u53 Z2819 53),Z6362,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3986 u78 78),Z7399,(R u4 Z335 4)⟩,⟨Z1299,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1299,Z1299⟩,⟨Z2202,Z5500,Z2202,Z2202⟩,⟨(R u57 Z2955 57),Z6702,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4122,Z7663,(R u68 Z586 68)⟩,⟨Z1472,(R Z4902 u78 78),Z1472,Z1472⟩,⟨(R u112 (R u106 Z2375 106) 112),Z5811,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨(R Z3237 u31 31),Z6825,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z917,Z4314,Z917,Z917⟩,⟨Z1787,(R (R Z5001 u15 15) u79 79),Z1787,Z1787⟩,⟨Z2692,Z6094,Z2692,Z2692⟩,⟨Z3546,Z6998,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3805,(R Z7272 u104 104),(R u68 Z162 68)⟩,⟨Z1139,Z4637,Z1139,Z1139⟩,⟨(R Z2026 u104 104),Z5289,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2869,Z6442,Z2869,Z2869⟩⟩,⟨⟨(R Z384 u104 104),(R Z4030 u78 78),Z7440,(R Z384 u104 104)⟩,⟨Z1335,(R Z4780 u78 78),Z1335,Z1335⟩,⟨Z2234,Z5583,Z2234,Z2234⟩,⟨(R u57 Z3015 57),Z6738,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z654,Z4174,Z7709,Z654⟩,⟨Z1519,(R (R Z4925 u15 15) u79 79),Z1519,Z1519⟩,⟨(R u112 Z2429 112),(R Z5859 u114 114),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3337,Z6859,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z973 4),Z4366,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z6170,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3585,Z7055,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3674,Z7096,(R u1 Z15 1)⟩,⟨Z1018,Z4481,Z1018,Z1018⟩,⟨(R u117 Z1909 117),(R (R Z5056 u15 15) u79 79),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2750 117),Z6262,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3877,Z7328,(R u65 Z208 65)⟩,⟨(R u96 Z1210 96),Z4697,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2125 121),Z5360,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z6538,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4066 u15 15) u79 79),Z7509,(R u106 Z482 106)⟩,⟨(R u95 Z1385 95),(R Z4847 u78 78),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5699,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3092,Z6779,Z3092,Z3092⟩⟩,⟨⟨Z677,Z4248,Z7766,Z677⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z4951 u15 15) u79 79),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5978,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z6913,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,Z7154,(R u65 Z34 65)⟩,⟨Z1076,(R Z4530 u114 114),Z1076,Z1076⟩,⟨Z1945,Z5135,Z1945,Z1945⟩,⟨(R u117 Z2783 117),Z6318,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3915,Z7360,(R Z280 u78 78)⟩,⟨(R u57 Z1242 57),Z4727,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2181 106),Z5411,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2940 121),Z6638,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4106 u15 15) u79 79),Z7594,(R u4 Z555 4)⟩,⟨(R u96 Z1426 96),(R (R Z4890 u78 78) u114 114),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2336,Z5730,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6800 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z864,(R Z4289 u114 114),Z864,Z864⟩,⟨(R u65 Z1700 65),(R (R Z4975 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6042,Z2649,Z2649⟩,⟨Z3493,Z6971,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,Z7205,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1119,Z4610,Z1119,Z1119⟩,⟨Z1990,Z5189,Z1990,Z1990⟩,⟨(R u117 Z2833 117),Z6382,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3992 u78 78),Z7408,(R u4 Z345 4)⟩,⟨Z1310,(R (R (R Z4747 u15 15) u78 78) u79 79),Z1310,Z1310⟩,⟨Z2215,Z5507,Z2215,Z2215⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6720,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4132,(R Z7674 u104 104),(R u68 Z592 68)⟩,⟨(R u95 Z1485 95),(R (R Z4906 u15 15) u79 79),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u106 Z2380 106),(R Z5826 u114 114),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 Z3265 64),Z6832,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z928,Z4337,Z928,Z928⟩,⟨Z1799,(R (R Z5007 u15 15) u79 79),Z1799,Z1799⟩,⟨Z2700,Z6114,Z2700,Z2700⟩,⟨Z3551,Z7018,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,(R Z7281 u104 104),(R u68 Z166 68)⟩,⟨Z1158,Z4645,Z1158,Z1158⟩,⟨Z2033,(R Z5302 u114 114),Z2033,Z2033⟩,⟨(R u64 Z2877 64),Z6462,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4035 u78 78),Z7449,(R u1 Z398 1)⟩,⟨Z1339,(R Z4795 u78 78),Z1339,Z1339⟩,⟨Z2239,Z5654,Z2239,Z2239⟩,⟨(R u121 Z3029 121),Z6745,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z658,Z4182,(R Z7718 u104 104),Z658⟩,⟨(R u96 Z1530 96),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u112 Z2435 112),Z5863,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3353,Z6865,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z982 4),Z4377,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),(R (R Z5034 u15 15) u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),Z6190,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3591,(R Z7062 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R Z7112 u104 104),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),Z4494,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),Z5076,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),Z6274,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3881,Z7338,(R u65 Z219 65)⟩,⟨(R u96 Z1216 96),Z4702,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2164 106),Z5370,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2928 57),Z6554,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4077 u15 15) u79 79),(R Z7525 u104 104),(R Z515 u15 15)⟩,⟨Z1396,(R Z4855 u78 78),Z1396,Z1396⟩,⟨(R u106 Z2284 106),Z5705,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3100 u128 128),Z6783,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4254,(R Z7818 u104 104),(R (R Z780 u15 15) u48 48)⟩,⟨(R u96 Z1643 96),(R (R Z4958 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2576,Z5990,Z2576,Z2576⟩,⟨Z3425,Z6928,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,Z7167,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,Z4542,Z1090,Z1090⟩,⟨Z1968,Z5146,Z1968,Z1968⟩,⟨(R Z2805 u114 114),Z6333,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨Z304,Z3970,(R Z7384 u104 104),Z304⟩,⟨(R u121 Z1270 121),Z4732,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2186 106),Z5416,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2944 121),(R Z6658 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4111 u15 15) u79 79),(R Z7637 u104 104),(R u4 Z563 4)⟩,⟨(R u96 Z1433 96),(R Z4894 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2346,Z5745,Z2346,Z2346⟩,⟨Z3183,Z6808,Z3183,Z3183⟩⟩,⟨⟨Z888,Z4298,Z888,Z888⟩,⟨Z1718,(R (R Z4991 u15 15) u79 79),Z1718,Z1718⟩,⟨Z2666,Z6058,Z2666,Z2666⟩,⟨Z3527,Z6980,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,Z7236,(R u4 Z154 4)⟩,⟨Z1124,Z4617,Z1124,Z1124⟩,⟨Z2003,Z5207,Z2003,Z2003⟩,⟨(R u117 Z2843 117),Z6402,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4002 u78 78),Z7423,(R u4 Z352 4)⟩,⟨Z1317,(R Z4756 u78 78),Z1317,Z1317⟩,⟨Z2221,Z5531,Z2221,Z2221⟩,⟨(R u57 Z3000 57),Z6726,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z644,Z4142,Z7685,Z644⟩,⟨Z1505,(R (R Z4913 u15 15) u79 79),Z1505,Z1505⟩,⟨(R u106 Z2391 106),Z5833,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u64 (R Z3285 u48 48) 64),Z6836,(R u64 (R Z3285 u48 48) 64),(R u64 (R Z3285 u48 48) 64)⟩⟩,⟨⟨Z952,Z4354,Z952,Z952⟩,⟨Z1815,(R (R Z5011 u15 15) u79 79),Z1815,Z1815⟩,⟨(R Z2713 u114 114),Z6130,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3570,Z7028,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3839,Z7294,(R u68 Z170 68)⟩,⟨Z1165,(R Z4678 u114 114),Z1165,Z1165⟩,⟨Z2053,Z5309,Z2053,Z2053⟩,⟨Z2898,Z6478,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z422 65),(R Z4045 u78 78),Z7470,(R u65 Z422 65)⟩,⟨Z1355,(R Z4802 u78 78),Z1355,Z1355⟩,⟨(R (R Z2263 u42 42) u48 48),Z5661,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 Z3039 121),(R Z6758 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z662,Z4194,Z7727,Z662⟩,⟨(R u96 Z1541 96),(R (R Z4935 u15 15) u79 79),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2453 u79 79),Z5867,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3373,Z6874,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z989 4),(R Z4397 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),(R Z6210 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3596,Z7066,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,Z7123,(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),Z4502,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1929,Z5087,Z1929,Z1929⟩,⟨(R u53 Z2758 53),Z6282,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z249,Z3885,Z7348,Z249⟩,⟨(R u96 Z1222 96),Z4714,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2173 106),(R Z5391 u114 114),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2932 121),Z6602,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4088 u15 15) u79 79),(R Z7572 u104 104),(R Z541 u79 79)⟩,⟨(R Z1417 u32 32),(R Z4873 u78 78),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2299,Z5720,Z2299,Z2299⟩,⟨(R Z3104 u128 128),Z6789,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4265,Z7823,(R (R Z784 u32 32) u48 48)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z4964 u15 15) u79 79),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2585,Z6010,Z2585,Z2585⟩,⟨Z3456,Z6942,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,Z7181,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,Z4550,Z1101,Z1101⟩,⟨(R Z1973 u104 104),Z5164,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2809 53),Z6342,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z330,(R Z3978 u78 78),Z7390,Z330⟩,⟨(R u121 Z1279 121),(R (R (R Z4736 u15 15) u78 78) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,Z5484,Z2193,Z2193⟩,⟨(R u57 Z2948 57),Z6678,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4116 u15 15) u79 79),Z7648,(R u68 Z577 68)⟩,⟨Z1447,(R Z4898 u78 78),Z1447,Z1447⟩,⟨Z2357,Z5794,Z2357,Z2357⟩,⟨(R Z3208 u128 128),Z6819,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z913 u114 114),Z4305,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1761 u114 114),(R (R Z4997 u15 15) u79 79),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2670,(R Z6078 u104 104),Z2670,Z2670⟩,⟨Z3538,Z6987,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,Z7245,(R u4 Z158 4)⟩,⟨Z1128,(R Z4626 u114 114),Z1128,Z1128⟩,⟨Z2021,Z5257,Z2021,Z2021⟩,⟨(R u117 Z2847 117),Z6422,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4014 u78 78),Z7430,(R u68 Z366 68)⟩,⟨Z1325,(R Z4765 u78 78),Z1325,Z1325⟩,⟨Z2226,Z5564,Z2226,Z2226⟩,⟨(R u57 Z3011 57),Z6734,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4165 u114 114),Z7692,(R (R Z648 u78 78) u79 79)⟩,⟨Z1509,(R (R Z4919 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2415,Z5837,Z2415,Z2415⟩,⟨Z3317,Z6843,Z3317,Z3317⟩⟩,⟨⟨Z967,Z4361,Z967,Z967⟩,⟨(R u4 Z1822 4),(R (R Z5025 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2717,Z6150,Z2717,Z2717⟩,⟨Z3577,Z7042,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3860,(R Z7301 u104 104),(R u68 Z174 68)⟩,⟨Z1178,(R Z4683 u114 114),Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z5325,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6494,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4052 u15 15) u79 79),Z7481,(R u65 Z431 65)⟩,⟨(R u95 Z1368 95),(R Z4812 u78 78),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R (R Z2268 u42 42) u48 48),Z5684,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3052,Z6767,Z3052,Z3052⟩⟩,⟨⟨Z666,Z4222,Z7750,Z666⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R Z4940 u15 15) u79 79),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u112 Z2493 112),Z5872,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3384,Z6889,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z1004 68),Z4406,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R (R Z5048 u15 15) u79 79),Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z6226,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3635,Z7072,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,Z7080,(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),Z4418,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R (R Z5053 u15 15) u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z6250,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3874,Z7310,(R u65 Z202 65)⟩,⟨Z1205,(R Z4692 u114 114),Z1205,Z1205⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5339,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2918 57),Z6518,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4062 u15 15) u79 79),(R Z7495 u104 104),(R Z464 u42 42)⟩,⟨Z1375,(R Z4841 u78 78),Z1375,Z1375⟩,⟨(R u112 Z2274 112),(R Z5696 u114 114),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3076,Z6775,Z3076,Z3076⟩⟩,⟨⟨Z671,Z4242,Z7761,Z671⟩,⟨(R u95 (R Z1605 u79 79) 95),(R (R Z4948 u15 15) u79 79),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),Z5966,(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,⟨Z3413,Z6907,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7133,(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z4521,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z5113,Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6305,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3906,Z7357,(R Z275 u78 78)⟩,⟨Z1231,Z4722,Z1231,Z1231⟩,⟨(R u106 Z2178 106),(R Z5404 u114 114),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2937 121),Z6622,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4101 u15 15) u79 79),Z7589,(R u4 Z548 4)⟩,⟨Z1422,(R Z4881 u78 78),Z1422,Z1422⟩,⟨Z2321,Z5727,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6795,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4278,Z7843,(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R Z4971 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z6030,Z2639,Z2639⟩,⟨Z3475,Z6960,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,Z7197,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z4605,Z1114,Z1114⟩,⟨Z1982,(R Z5182 u114 114),Z1982,Z1982⟩,⟨(R u53 Z2820 53),Z6370,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3987 u78 78),Z7400,(R u4 Z339 4)⟩,⟨Z1300,(R (R (R Z4743 u15 15) u78 78) u79 79),Z1300,Z1300⟩,⟨Z2204,Z5502,Z2204,Z2204⟩,⟨(R u121 Z2973 121),Z6714,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4125,(R Z7667 u104 104),(R u68 Z587 68)⟩,⟨(R Z1473 u31 31),(R Z4903 u78 78),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 Z2376 112),Z5815,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u95 Z3256 95),Z6826,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z922,Z4322,Z922,Z922⟩,⟨Z1790,(R (R Z5003 u15 15) u79 79),Z1790,Z1790⟩,⟨Z2697,Z6102,Z2697,Z2697⟩,⟨Z3547,Z6999,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,Z7274,(R u68 Z163 68)⟩,⟨(R Z1151 u31 31),Z4638,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2027 u104 104),Z5290,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2871,Z6450,Z2871,Z2871⟩⟩,⟨⟨Z387,(R Z4032 u78 78),Z7446,Z387⟩,⟨Z1336,(R Z4783 u78 78),Z1336,Z1336⟩,⟨Z2236,Z5584,Z2236,Z2236⟩,⟨(R u121 Z3026 121),(R Z6742 u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z655,Z4177,(R Z7712 u104 104),Z655⟩,⟨Z1520,(R (R Z4926 u15 15) u79 79),Z1520,Z1520⟩,⟨(R u112 Z2430 112),(R Z5860 u114 114),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3341,Z6860,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z976 4),Z4368,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R (R Z5031 u15 15) u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6174,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3586,Z7056,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,Z7103,(R u1 Z16 1)⟩,⟨Z1023,Z4482,Z1023,Z1023⟩,⟨(R u117 Z1911 117),Z5071,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),Z6266,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3878,Z7332,(R u65 Z212 65)⟩,⟨Z1211,Z4698,Z1211,Z1211⟩,⟨(R u121 Z2126 121),Z5362,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2925 57),Z6542,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4068 u15 15) u79 79),Z7512,(R Z487 u78 78)⟩,⟨(R u95 Z1386 95),(R Z4848 u78 78),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5700,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3093,Z6780,Z3093,Z3093⟩⟩,⟨⟨Z678,Z4249,Z7799,Z678⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z4952 u15 15) u79 79),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5982,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3420,Z6914,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3730,(R Z7159 u104 104),Z35⟩,⟨Z1079,Z4537,Z1079,Z1079⟩,⟨Z1948,Z5136,Z1948,Z1948⟩,⟨(R u117 Z2787 117),Z6322,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z281,Z3930,Z7373,Z281⟩,⟨(R u57 Z1248 57),Z4728,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2183 106),Z5413,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2941 121),Z6642,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4108 u15 15) u79 79),Z7624,(R u4 Z557 4)⟩,⟨(R u96 Z1427 96),(R (R Z4891 u78 78) u114 114),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2342,(R Z5739 u114 114),Z2342,Z2342⟩,⟨Z3158,Z6801,Z3158,Z3158⟩⟩,⟨⟨Z869,(R Z4290 u114 114),Z869,Z869⟩,⟨(R u65 Z1703 65),(R (R Z4976 u15 15) u79 79),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6046,Z2660,Z2660⟩,⟨Z3495,Z6975,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,Z7220,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,Z4613,Z1121,Z1121⟩,⟨Z1995,Z5190,Z1995,Z1995⟩,⟨(R u117 Z2834 117),Z6386,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3993 u78 78),Z7411,(R u4 Z346 4)⟩,⟨Z1311,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1311,Z1311⟩,⟨Z2216,Z5508,Z2216,Z2216⟩,⟨(R u121 Z2979 121),Z6721,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z595,Z4133,(R Z7675 u104 104),Z595⟩,⟨(R u95 Z1487 95),(R (R Z4907 u15 15) u79 79),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z5827 u114 114),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u64 Z3266 64),(R Z6833 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z935,(R Z4346 u114 114),Z935,Z935⟩,⟨Z1808,(R (R Z5008 u15 15) u79 79),Z1808,Z1808⟩,⟨Z2701,Z6118,Z2701,Z2701⟩,⟨Z3563,(R Z7023 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,Z7283,(R u68 Z167 68)⟩,⟨(R u95 Z1160 95),Z4646,(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2036,Z5305,Z2036,Z2036⟩,⟨Z2878,Z6466,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R Z4037 u78 78),Z7451,(R u65 Z415 65)⟩,⟨Z1340,(R Z4796 u78 78),Z1340,Z1340⟩,⟨Z2240,Z5655,Z2240,Z2240⟩,⟨(R u121 Z3036 121),Z6746,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z659,Z4186,(R Z7720 u104 104),Z659⟩,⟨Z1531,(R (R Z4932 u15 15) u79 79),Z1531,Z1531⟩,⟨Z2439,Z5864,Z2439,Z2439⟩,⟨Z3355,(R Z6870 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z984 4),Z4385,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R (R Z5035 u15 15) u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),Z6194,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3593,Z7063,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,Z7114,(R u65 Z22 65)⟩,⟨(R u53 Z1041 53),Z4497,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1919,Z5080,Z1919,Z1919⟩,⟨(R u53 Z2755 53),Z6276,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,Z3882,Z7339,Z225⟩,⟨(R u96 Z1217 96),Z4704,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2166 106),Z5371,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2929 57),Z6556,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z517,(R (R Z4078 u15 15) u79 79),Z7528,Z517⟩,⟨Z1398,(R Z4856 u78 78),Z1398,Z1398⟩,⟨(R u112 Z2285 112),Z5706,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3101 u128 128),Z6785,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),Z4256,(R Z7819 u104 104),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1644 96),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2581,Z5998,Z2581,Z2581⟩,⟨Z3427,Z6934,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,Z7168,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,Z4545,Z1093,Z1093⟩,⟨Z1970,Z5161,Z1970,Z1970⟩,⟨Z2806,Z6334,Z2806,Z2806⟩⟩,⟨⟨Z317,(R (R (R Z3974 u15 15) u78 78) u79 79),(R Z7386 u104 104),Z317⟩,⟨(R u121 Z1271 121),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2187 106),Z5417,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2945 121),(R Z6662 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4112 u15 15) u79 79),Z7639,(R u4 Z564 4)⟩,⟨(R u96 Z1438 96),(R Z4895 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2347,Z5750,Z2347,Z2347⟩,⟨(R Z3205 u128 128),Z6811,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z895,Z4301,Z895,Z895⟩,⟨(R Z1734 u42 42),(R (R Z4993 u15 15) u79 79),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2667,Z6062,Z2667,Z2667⟩,⟨Z3530,Z6982,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,Z7238,(R u4 Z155 4)⟩,⟨Z1125,Z4618,Z1125,Z1125⟩,⟨Z2014,Z5221,Z2014,Z2014⟩,⟨(R u117 Z2844 117),Z6406,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4005 u78 78),Z7424,(R u4 Z353 4)⟩,⟨Z1319,(R Z4760 u78 78),Z1319,Z1319⟩,⟨Z2222,Z5539,Z2222,Z2222⟩,⟨(R u57 Z3002 57),Z6727,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z645,Z4154,Z7689,Z645⟩,⟨Z1506,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1506,Z1506⟩,⟨Z2401,Z5834,Z2401,Z2401⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z6840,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨Z956,Z4356,Z956,Z956⟩,⟨Z1816,(R (R Z5021 u15 15) u79 79),Z1816,Z1816⟩,⟨(R Z2714 u114 114),Z6138,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3572,Z7031,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,Z7295,(R u68 Z171 68)⟩,⟨(R u95 Z1169 95),(R Z4680 u114 114),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R Z2055 u48 48),Z5310,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z2906 u104 104) u128 128),Z6482,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4046 u78 78),(R Z7475 u104 104),(R u65 Z424 65)⟩,⟨(R Z1363 u31 31),(R Z4805 u78 78),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R Z2264 u42 42) u48 48),Z5676,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z3040 121),Z6760,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z663,Z4198,Z7730,Z663⟩,⟨Z1544,(R (R Z4936 u15 15) u79 79),Z1544,Z1544⟩,⟨(R u112 Z2481 112),Z5868,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3375,Z6876,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z990 4),(R Z4398 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z6214,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3613,Z7069,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,Z7124,(R u65 Z26 65)⟩,⟨(R u117 Z1058 117),Z4506,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,Z5090,Z1931,Z1931⟩,⟨(R u53 Z2759 53),Z6286,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z250,Z3886,Z7349,Z250⟩,⟨(R u96 Z1223 96),Z4715,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2174 106),Z5393,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2933 121),(R Z6606 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z543,(R (R Z4092 u15 15) u79 79),Z7575,Z543⟩,⟨Z1418,(R Z4874 u78 78),Z1418,Z1418⟩,⟨Z2316,Z5721,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6790,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u112 (R u96 Z803 96) 112),Z4266,Z7827,(R u112 (R u96 Z803 96) 112)⟩,⟨(R u1 Z1663 1),(R (R Z4965 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6014,Z2613,Z2613⟩,⟨Z3469,Z6944,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3749,Z7184,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,Z4552,Z1105,Z1105⟩,⟨(R Z1974 u104 104),Z5168,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2810 53),Z6350,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z3982 u78 78),Z7392,(R Z332 u79 79)⟩,⟨(R u121 Z1280 121),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z5487,Z2194,Z2194⟩,⟨(R u57 Z2950 57),Z6682,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4117 u15 15) u79 79),Z7649,(R u68 Z580 68)⟩,⟨(R Z1469 u31 31),(R Z4899 u78 78),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2358,(R Z5803 u114 114),Z2358,Z2358⟩,⟨Z3209,Z6821,Z3209,Z3209⟩⟩,⟨⟨(R Z914 u114 114),Z4306,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1765,(R (R Z4998 u15 15) u79 79),Z1765,Z1765⟩,⟨Z2671,Z6082,Z2671,Z2671⟩,⟨Z3539,Z6988,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3797,Z7250,(R u68 Z159 68)⟩,⟨Z1129,(R Z4628 u114 114),Z1129,Z1129⟩,⟨Z2023,Z5266,Z2023,Z2023⟩,⟨(R u117 Z2848 117),(R Z6426 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4018 u78 78),Z7432,(R u68 Z371 68)⟩,⟨Z1326,(R Z4766 u78 78),Z1326,Z1326⟩,⟨Z2228,(R Z5573 u114 114),Z2228,Z2228⟩,⟨(R u57 Z3012 57),Z6735,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4166 u114 114),Z7693,(R (R Z649 u78 78) u79 79)⟩,⟨Z1510,(R (R Z4920 u15 15) u79 79),Z1510,Z1510⟩,⟨Z2418,(R Z5855 u114 114),Z2418,Z2418⟩,⟨Z3323,Z6844,Z3323,Z3323⟩⟩,⟨⟨Z968,Z4362,Z968,Z968⟩,⟨(R u4 Z1825 4),(R (R Z5026 u15 15) u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2718 u114 114),Z6154,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3579,Z7046,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z175,Z3861,Z7302,Z175⟩,⟨Z1182,(R Z4684 u114 114),Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z5326,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2910 u104 104) u128 128),Z6502,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4054 u15 15) u79 79),Z7483,Z436⟩,⟨Z1370,(R Z4818 u78 78),Z1370,Z1370⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5686,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u64 Z3069 64),Z6768,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z667,(R Z4230 u114 114),Z7752,Z667⟩,⟨(R u96 (R u95 Z1583 95) 96),(R (R Z4941 u15 15) u79 79),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z5927,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3385,Z6891,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1006 68),Z4409,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R (R Z5049 u15 15) u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z6234,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3637,(R Z7076 u104 104),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33382 ok33382)
