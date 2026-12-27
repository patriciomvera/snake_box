import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s33859 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2039929) (lf 7010483406417541988374) (lf 155653)) (node (lf 55528894341157) (lf 12483354682) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564849) (lf 981897974504865868) (lf 1564849) (lf 1564849)) (node (lf 6510256205) (lf 936838889090973732) (lf 6510256205) (lf 6510256205))) (node (node (lf 1646761) (lf 3162383) (lf 6789194540624220913696) (lf 1646761)) (node (lf 11611234467) (lf 16107044869) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 139651802185806) (lf 7047094345) (lf 7047094345)) (node (lf 1876069) (lf 5903597691702104670220) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3195205) (lf 7969840207837843128358) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 11677564974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901283135817486237712) (lf 126458870415456) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 909421) (lf 7674674273965792755724) (lf 909421) (lf 909421))) (node (node (lf 981886983751221386) (lf 3424633) (lf 8191327260602071187536) (lf 981886983751221386)) (node (lf 31339772813353) (lf 1080966172666970166) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 1022424877485293588) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856721) (lf 6493947549655459119124) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1335435) (lf 136905641238713) (lf 7010609507207108591638) (lf 1335435)) (node (lf 8412526037914533249156) (lf 1008919575289135182) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 14362001484) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357932669026382) (lf 1022420481317765168) (lf 12913288357932669026382) (lf 12913288357932669026382))) (node (node (lf 5167521805) (lf 3178785) (lf 7305757417884556427296) (lf 5167521805)) (node (lf 90673421238059478307651596) (lf 11543167020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198019) (lf 8855473099850629562452) (lf 13893198019) (lf 13893198019)) (node (lf 57731273252903) (lf 7305577262904345001996) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 810731505810817156) (lf 3244369) (lf 8191201142220318539824) (lf 810731505810817156)) (node (lf 3691421747) (lf 9371954891426951331886) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 139654083887216) (lf 1728595) (lf 1728595)) (node (lf 2056431) (lf 8560226075896518934540) (lf 2056431) (lf 2056431))) (node (node (lf 499745) (lf 139646903238663) (lf 499745) (lf 499745)) (node (lf 16711622825) (lf 1117010363385823286) (lf 16711622825) (lf 16711622825)) (node (lf 9076770979996205891734) (lf 1022431474689376278) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 679987) (lf 7010501419716539875348) (lf 679987) (lf 679987)))) (node (node (node (lf 188423) (lf 14093884496544902398014) (lf 7010483408616565243930) (lf 188423)) (node (lf 1035920284480454790) (lf 14362001413) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670170696942895236) (lf 16107044940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587351) (lf 1022435875017654328) (lf 17114587351) (lf 17114587351))) (node (node (lf 11745239183) (lf 3522861) (lf 8560181050895361425440) (lf 11745239183)) (node (lf 6936768500368374268044) (lf 119858310889516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784527) (lf 8855446079352376918102) (lf 52232238784527) (lf 52232238784527)) (node (lf 9076870067985174806694) (lf 6936669403027247153164) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1677910037) (lf 3375461) (lf 8560136028093227171896) (lf 1677910037)) (node (lf 93091568025198314593337380) (lf 8264979113515059462196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 846753702403866636) (lf 1744981) (lf 1744981)) (node (lf 16175177901) (lf 7010456380421731205134) (lf 16175177901) (lf 16175177901))) (node (node (lf 12819062935) (lf 1008901983103090734) (lf 12819062935) (lf 12819062935)) (node (lf 9224227823600260169882) (lf 1144046255204073526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441764505) (lf 1022431474957811738) (lf 119311441764505) (lf 119311441764505)) (node (lf 9224480056518695862450) (lf 7231952420594004721684) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 598041) (lf 2040033) (lf 7969840201240773361690) (lf 598041)) (node (lf 12416524455) (lf 1080987064931844192) (lf 12416524455) (lf 12416524455)) (node (lf 127008023044291) (lf 9150566958536455831630) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179297) (lf 1044959920871243838) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 5436088337) (lf 3522871) (lf 8191201135623248773156) (lf 5436088337)) (node (lf 105015240155303) (lf 927837185984872494) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125297862) (lf 9150612001129799385178) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789404901) (lf 6936714439023520940044) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14563877013) (lf 3539307) (lf 7969930291925018607676) (lf 14563877013)) (node (lf 6936804533563976614036) (lf 117659824472116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972894631594852500) (lf 1022413881966198798) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16175194287) (lf 6936804512115580141582) (lf 16175194287) (lf 16175194287))) (node (node (lf 1297089471455625232) (lf 131948911968263) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1432213954964668462) (lf 117660227125306) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1794139) (lf 1130507970812559392) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 7674737328758622568468) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 286731) (lf 13872496543863466033208) (lf 8560009908611962896406) (lf 286731)) (node (lf 88255274414894044227608580) (lf 123151745384455) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1548473) (lf 1080977167783411788) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 1044959919126413348) (lf 1826911) (lf 1826911))) (node (node (lf 1812062219) (lf 3293455) (lf 7674638256163890004000) (lf 1812062219)) (node (lf 12550791339) (lf 16643981317) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 117661971955796) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076771388835266596) (lf 7010402336126691033100) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013723795) (lf 3342661) (lf 8191210143922015158310) (lf 12013723795)) (node (lf 11879702701) (lf 9150512897748741242926) (lf 11879702701) (lf 11879702701)) (node (lf 132505178595529) (lf 136354475212896) (lf 132505178595529) (lf 132505178595529)) (node (lf 909387) (lf 7010609501709550452748) (lf 909387) (lf 909387))) (node (node (lf 270363) (lf 3219847) (lf 270363) (lf 270363)) (node (lf 66524279136281) (lf 113254932774966) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610110881943) (lf 1022439171136667668) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057660081) (lf 8191048004439824875540) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597603) (lf 16711884985) (lf 7674701301061115166742) (lf 1597603)) (node (lf 56628540153895) (lf 963886877550231636) (lf 56628540153895) (lf 56628540153895)) (node (lf 8338874188302428700867) (lf 1144034160575987788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162959) (lf 936845486160740400) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 774698310208405636) (lf 3178789) (lf 8560136014899087638560) (lf 774698310208405636)) (node (lf 103915460059301) (lf 9371783753541599313964) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504331) (lf 131955623329876) (lf 14698504331) (lf 14698504331)) (node (lf 135805726957799) (lf 5682272791614206427148) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1237015) (lf 3227993) (lf 8191210149419573297200) (lf 1237015)) (node (lf 12550840499) (lf 8855473078959908634670) (lf 12550840499) (lf 12550840499)) (node (lf 5839151123) (lf 1022399588180606988) (lf 5839151123) (lf 5839151123)) (node (lf 1859755) (lf 6124985643284297842702) (lf 1859755) (lf 1859755))) (node (node (lf 499725) (lf 981879285692973100) (lf 499725) (lf 499725)) (node (lf 34638710399003) (lf 14630469686) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287348821) (lf 1044959918186889238) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007251) (lf 6789149498030877360148) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1237127) (lf 17114783967) (lf 8560009910810986151962) (lf 1237127)) (node (lf 2751782949) (lf 1008926172358901850) (lf 2751782949) (lf 2751782949)) (node (lf 47834058006599) (lf 116562057658446) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338137) (lf 1130507972691607612) (lf 6510338137) (lf 6510338137))) (node (node (lf 113811198697611) (lf 3522863) (lf 8191327234213792120864) (lf 113811198697611)) (node (lf 8707709974640019669132) (lf 125355869110316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 125358687682646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 57731273498697) (lf 6493974566855176880140) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214797333) (lf 3359079) (lf 8560145035292481929272) (lf 2214797333)) (node (lf 101716973740197) (lf 1008905279020564532) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385285) (lf 1022425976460066828) (lf 5973385285) (lf 5973385285)) (node (lf 7584211047) (lf 6936696425724523053070) (lf 7584211047) (lf 7584211047))) (node (node (lf 14966841499) (lf 1144009971790233646) (lf 14966841499) (lf 14966841499)) (node (lf 4094124077) (lf 927843783054819386) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043081) (lf 1022439171539320858) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131061) (lf 8191183112428646236180) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1253511) (lf 3195139) (lf 8560226083593100328986) (lf 1253511)) (node (lf 15637749925) (lf 15033491552) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 8486511193479468286030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272273) (lf 1022435875957178438) (lf 15101272273) (lf 15101272273))) (node (node (lf 11879456911) (lf 3309881) (lf 8191210142822503530532) (lf 11879456911)) (node (lf 105015105872015) (lf 1035923578652377134) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 126458467762266) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136904835915977) (lf 8191093036038052151308) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7969822190145161576596) (lf 3441009) (lf 7969876249829001691198) (lf 7969822190145161576596)) (node (lf 9002857884217955877012) (lf 9371927873127721943092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070629994644) (lf 1022431474152505358) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17114718415) (lf 7969840194643703595022) (lf 17114718415) (lf 17114718415))) (node (node (lf 15100813457) (lf 442375) (lf 15100813457) (lf 15100813457)) (node (lf 1564847) (lf 8855446063959214129210) (lf 1564847) (lf 1564847)) (node (lf 122610245001371) (lf 1022431475360464928) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800663) (lf 8191327227616722354196) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1138821) (lf 16712130777) (lf 7674593214670058078230) (lf 1138821)) (node (lf 125905692565667) (lf 131948912148487) (lf 125905692565667) (lf 125905692565667)) (node (lf 12416589985) (lf 1026937269984591948) (lf 12416589985) (lf 12416589985)) (node (lf 53332690001999) (lf 1022421580158320678) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 13624254603) (lf 3293461) (lf 6936804522011184791584) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 17046741118) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 8412724220483030745172) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644005) (lf 5903624713299868942348) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7748434236364146507923) (lf 3293511) (lf 7010591507102250238000) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 8265105211006091182126) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353737) (lf 131956697071716) (lf 132506252353737) (lf 132506252353737)) (node (lf 614443) (lf 8191201122429109239820) (lf 614443) (lf 614443))) (node (node (lf 4093861901) (lf 3408255) (lf 4093861901) (lf 4093861901)) (node (lf 94300641405253634983526424) (lf 139646433067062) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122609976631495) (lf 1022405086409916438) (lf 122609976631495) (lf 122609976631495)) (node (lf 16174948529) (lf 7010483405318030360596) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 303109) (lf 1007707) (lf 7674737329858134196246) (lf 303109)) (node (lf 88859811120682653817520134) (lf 14228168788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1144037459110920268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245099727) (lf 1022439173015715888) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1171471) (lf 3309861) (lf 7969849211738563002400) (lf 1171471)) (node (lf 130304007577765) (lf 8043708252224643252268) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448837) (lf 8265123247394833252438) (lf 5436448837) (lf 5436448837)) (node (lf 135805324288167) (lf 6936651388628737638412) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 84023517546404981246148614) (lf 3391835) (lf 8191291214212866113584) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 9372026949020989390894) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1022405085738827788) (lf 14698586323) (lf 14698586323)) (node (lf 9224444023323630321834) (lf 7674512145478718750734) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14966595739) (lf 1035922479140667399) (lf 14966595739) (lf 14966595739)) (node (lf 94905178115550791936065562) (lf 1144037459110920246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769429) (lf 1022408385213284378) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023635) (lf 6789194534027151147028) (lf 2023635) (lf 2023635)))) (node (node (node (lf 139271) (lf 17114587327) (lf 6789194537325686030362) (lf 139271)) (node (lf 3288670245) (lf 14630469637) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 8486466157483194499150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690018337) (lf 1022435875286089788) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1140973581) (lf 3260721) (lf 6936768495413189017636) (lf 1140973581)) (node (lf 26941189316623) (lf 131952938975276) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945543) (lf 136353804124246) (lf 122609573945543) (lf 122609573945543)) (node (lf 66527500755017) (lf 7231844329804901122060) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5972959257) (lf 3539303) (lf 8560289150480558047288) (lf 5972959257)) (node (lf 99517816152213) (lf 8265069185507607035956) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 1044959917515800588) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523735143) (lf 7969714093854136991758) (lf 8523735143) (lf 8523735143))) (node (node (lf 855771900466610318) (lf 12080685108) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 103916399665325) (lf 12482871354) (lf 103916399665325) (lf 103916399665325)) (node (lf 136903762026697) (lf 1022408385615937568) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712114389) (lf 8191201126827155750932) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1253509) (lf 3383707) (lf 7231862355198526914592) (lf 1253509)) (node (lf 8560118009301034123428) (lf 1080989262411497479) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4899528773) (lf 8486529207877977800782) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976446263456) (lf 1022439175163199568) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 14026940557) (lf 3473723) (lf 6936768496512700645414) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 1144009971319881774) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 136354072559706) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506789388457) (lf 6789194529629104635916) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 50031738707987) (lf 3359091) (lf 8191327250706466537534) (lf 50031738707987)) (node (lf 34638441930775) (lf 125356405981236) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 1022399588717477908) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129454063665) (lf 5903633724897170210836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476967587) (lf 954865384644313146) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 125356808634426) (lf 17114325179) (lf 17114325179)) (node (lf 1126020317460381850) (lf 999887084851019808) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 7986667575) (lf 6789095455934860443670) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1204359) (lf 16712114409) (lf 8191147084731138834454) (lf 1204359)) (node (lf 125906229469349) (lf 622599) (lf 125906229469349) (lf 125906229469349)) (node (lf 855787295642878112) (lf 1008923970718318668) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 69825364451415) (lf 1022439172344627238) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11476885643) (lf 3227927) (lf 7969822190140798730272) (lf 11476885643)) (node (lf 33538393350157) (lf 95669054717996) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 8486529211176512684116) (lf 1663051) (lf 1663051)) (node (lf 8707908163813707907236) (lf 6789068428839538032652) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5704687637) (lf 3457359) (lf 7231970450385677025328) (lf 5704687637)) (node (lf 16174686377) (lf 119858445107246) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823360086160) (lf 136354877866086) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056429) (lf 8191210129628363997196) (lf 2056429) (lf 2056429))) (node (node (lf 4093911061) (lf 3539327) (lf 4093911061) (lf 4093911061)) (node (lf 12416622745) (lf 1144027563506122806) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 1022418280549646358) (lf 135804116066455) (lf 135804116066455)) (node (lf 974947) (lf 8191075026037589147668) (lf 974947) (lf 974947)))) (node (node (node (lf 1351813) (lf 2056379) (lf 8560289131788860375062) (lf 1351813)) (node (lf 127005338443943) (lf 1035945570965700694) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377182403) (lf 15301640268) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967070927) (lf 1022421581366280248) (lf 14967070927) (lf 14967070927))) (node (node (lf 81605370723237347941498886) (lf 3309863) (lf 7674728328156437577760) (lf 81605370723237347941498886)) (node (lf 103915460010125) (lf 8265105209906579554348) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 119861129461846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9076870068535266394310) (lf 8191029985643268849676) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14429659287) (lf 3539291) (lf 7010609525898806263864) (lf 14429659287)) (node (lf 33538930286613) (lf 927840484519755828) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 1022413881831981068) (lf 14430134467) (lf 14430134467)) (node (lf 7315693645) (lf 8191029986742780477454) (lf 7315693645) (lf 7315693645))) (node (node (lf 12819112079) (lf 11543814188) (lf 12819112079) (lf 12819112079)) (node (lf 9224227824150620029098) (lf 1117019159478976566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048137830297449857048) (lf 1130506870898262042) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056371) (lf 7674638249566820237332) (lf 2056371) (lf 2056371)))) (node (node (node (lf 204817) (lf 17114734817) (lf 7010591495007622332442) (lf 204817)) (node (lf 7046832169) (lf 1144034161180262490) (lf 7046832169) (lf 7046832169)) (node (lf 127007083520195) (lf 9371909873022863589454) (lf 127007083520195) (lf 127007083520195)) (node (lf 6510223393) (lf 1022431477373730878) (lf 6510223393) (lf 6510223393))) (node (node (lf 2214731789) (lf 3424565) (lf 6936804524210208047140) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 139649520484396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439695047) (lf 8855446081551400173658) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528037642313) (lf 8191075021639542636556) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12416393367) (lf 3309929) (lf 7969849227131725791292) (lf 12416393367)) (node (lf 134702591025317) (lf 8412670159695316156468) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 1022405085873045518) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523735087) (lf 6936723447322287325198) (lf 8523735087) (lf 8523735087))) (node (node (lf 999903581619536014) (lf 113254932594695) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 34638576148527) (lf 113262180548666) (lf 34638576148527) (lf 34638576148527)) (node (lf 9150593986187843240088) (lf 1022420480244023328) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16443416757) (lf 7969849205141493235732) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1384593) (lf 3260681) (lf 7010510433512864399392) (lf 1384593)) (node (lf 3959808043) (lf 15436128358) (lf 3959808043) (lf 3959808043)) (node (lf 5436416069) (lf 9371981930616901648462) (lf 5436416069) (lf 5436416069)) (node (lf 1876195) (lf 1044959923018727518) (lf 1876195) (lf 1876195))) (node (node (lf 1204243) (lf 3277119) (lf 7674674288259443916838) (lf 1204243)) (node (lf 1450033) (lf 102266258800686) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 8855464099248444571744) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855486620552901755048) (lf 8191147079233580695564) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12550627467) (lf 3539315) (lf 8560226106682844512324) (lf 12550627467)) (node (lf 93696104730989123407855638) (lf 131953475846196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 1022408384810631188) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194345) (lf 7010438369321756573716) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013887651) (lf 1080966172666970119) (lf 12013887651) (lf 12013887651)) (node (lf 1564861) (lf 9372026955618059157562) (lf 1564861) (lf 1564861)) (node (lf 794715) (lf 1022413883442593828) (lf 794715) (lf 794715)) (node (lf 17114783975) (lf 6125039690877872898070) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 90119) (lf 66527500640313) (lf 7674566193072293806102) (lf 90119)) (node (lf 88253503491431971867082756) (lf 113258757996620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564833) (lf 1008919572671742028) (lf 1564833) (lf 1564833)) (node (lf 794709) (lf 1022431475628900388) (lf 794709) (lf 794709))) (node (node (lf 7379454317793767374980) (lf 3211535) (lf 6936768493214165762080) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 16107217008) (lf 12550774955) (lf 12550774955)) (node (lf 7047159881) (lf 8043744303011894837332) (lf 7047159881) (lf 7047159881)) (node (lf 57731139018789) (lf 6124958620587021942796) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013707411) (lf 3227973) (lf 8191201136722760400934) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 8043708253324154880046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298454544) (lf 9371981940512506298464) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 893003) (lf 7969822179145682452492) (lf 893003) (lf 893003))) (node (node (lf 2214813717) (lf 3449251) (lf 8560262142076933308496) (lf 2214813717)) (node (lf 31339772813337) (lf 1116994970222805046) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 1022425976996937748) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856689) (lf 6936669407425293664276) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1597579) (lf 136905641107641) (lf 7674692293861860409366) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1080977167783411719) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 1026940568519524428) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 1130506872374657072) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 5167751181) (lf 3211553) (lf 7674692299359418548256) (lf 5167751181)) (node (lf 90673421238057828838834188) (lf 1144008871808253996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698537163) (lf 9150621005030519259220) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563847118798918) (lf 7674512144379207122956) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 954846693886673028) (lf 3260753) (lf 8560136023695180660784) (lf 954846693886673028)) (node (lf 3959857203) (lf 8486529190285791756334) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 139654620758136) (lf 5839167571) (lf 5839167571)) (node (lf 1958091) (lf 8560262104693537964044) (lf 1958091) (lf 1958091))) (node (node (lf 4093812749) (lf 94563100622855) (lf 4093812749) (lf 4093812749)) (node (lf 16711622809) (lf 14362001462) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061472918) (lf 1022435872735952918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111830139851395718072385586) (lf 7231862348601457147924) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 319495) (lf 14093884496544365527102) (lf 7674566195271317061658) (lf 319495)) (node (lf 1035923583082487942) (lf 14362386518) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1026937276495052932) (lf 16643981388) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114587343) (lf 1022439173552586808) (lf 17114587343) (lf 17114587343))) (node (node (lf 13892722831) (lf 3408175) (lf 7969930276531855818784) (lf 13892722831)) (node (lf 8707709976289488486564) (lf 9371927868729675431980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104501263) (lf 123159664394326) (lf 52232104501263) (lf 52232104501263)) (node (lf 1908841) (lf 7010456379322219577356) (lf 1908841) (lf 1908841))) (node (node (lf 2214797335) (lf 3391845) (lf 7674701319752812838968) (lf 2214797335)) (node (lf 93091568025198314593337364) (lf 102266661453876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 1022420478901846028) (lf 48933972369477) (lf 48933972369477)) (node (lf 15906676909) (lf 6125039686479826386958) (lf 15906676909) (lf 15906676909))) (node (node (lf 14966546583) (lf 1080959575597105159) (lf 14966546583) (lf 14966546583)) (node (lf 1548349) (lf 16643981366) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 1130517866014703642) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007157) (lf 7305739396888977145876) (lf 2007157) (lf 2007157)))) (node (node (node (lf 598057) (lf 1974497) (lf 7969849208440028119066) (lf 598057)) (node (lf 15637749927) (lf 15033171973) (lf 15637749927) (lf 15637749927)) (node (lf 127008023109831) (lf 119860592590926) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101321425) (lf 1022431477776384068) (lf 15101321425) (lf 15101321425))) (node (node (lf 5436219409) (lf 3178809) (lf 8560136017098110894116) (lf 5436219409)) (node (lf 97318524477583) (lf 963865983540707374) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 125358956118106) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835916005) (lf 7010501415318493364236) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12416458905) (lf 3285391) (lf 8191291220809935880252) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 9371909858729212428340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070630109332) (lf 1022418280012775438) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114718439) (lf 8560117990604973473806) (lf 17114718439) (lf 17114718439))) (node (node (lf 1319065) (lf 136347495350279) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 8265123232001670463546) (lf 12819325103) (lf 12819325103)) (node (lf 6376087579) (lf 1022424878290599968) (lf 6376087579) (lf 6376087579)) (node (lf 8121147479) (lf 7969930269934786052116) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 548875) (lf 13872496543862660726840) (lf 8191093041535610290198) (lf 548875)) (node (lf 95119098552483) (lf 125351037075463) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685025441) (lf 1117005965339246668) (lf 12685025441) (lf 12685025441)) (node (lf 53332690034775) (lf 1022413883576811558) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 9597722763) (lf 3178773) (lf 7969786161343779700768) (lf 9597722763)) (node (lf 11745452171) (lf 16644087928) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 8412697198885266473044) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132933) (lf 7674485122781442850828) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14161207443) (lf 3162439) (lf 8560145025396877279270) (lf 14161207443)) (node (lf 132503030849709) (lf 113261375242286) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353743) (lf 139653010145376) (lf 132506252353743) (lf 132506252353743)) (node (lf 909355) (lf 7305757406889440149516) (lf 909355) (lf 909355))) (node (node (lf 1812111373) (lf 3416479) (lf 1812111373) (lf 1812111373)) (node (lf 66524279119913) (lf 123151745384502) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415303) (lf 1130525562193559572) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175145169) (lf 6493974571253223391252) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 7158066364012550996100) (lf 136904835801273) (lf 8191210135125922136086) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1026937272333533268) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 1026943867054456908) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 1022431476434206768) (lf 15101321431) (lf 15101321431))) (node (node (lf 79174300680324) (lf 3195173) (lf 7231979448788838760480) (lf 79174300680324)) (node (lf 95119232770189) (lf 1008900880974053420) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982089117834) (lf 9372026969911710318676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407277777095) (lf 5903633720499123699724) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 47832447000599) (lf 3277145) (lf 7674728336952530599984) (lf 47832447000599)) (node (lf 12148170915) (lf 126455514972206) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 1022401787203895308) (lf 6107586627) (lf 6107586627)) (node (lf 2056395) (lf 6493920524759159963662) (lf 2056395) (lf 2056395))) (node (node (lf 10805797015) (lf 1008900883591462956) (lf 10805797015) (lf 10805797015)) (node (lf 94905178124558541550665770) (lf 1144034160575987766) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 1022405086678351898) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007219) (lf 6936723450620822208532) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1368199) (lf 17114783935) (lf 8560027925209495666714) (lf 1368199)) (node (lf 3288670247) (lf 1035947769988956250) (lf 3288670247) (lf 3288670247)) (node (lf 56630151012419) (lf 8043744299713359953998) (lf 56630151012419) (lf 56630151012419)) (node (lf 6510338129) (lf 1022424880169648188) (lf 6510338129) (lf 6510338129))) (node (node (lf 13892968591) (lf 3178801) (lf 8560262115688654241824) (lf 13892968591)) (node (lf 8707709976289488437388) (lf 9371972904725949218860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929432590) (lf 9371972927815693402198) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528037642343) (lf 6789122472035066576908) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3825410069) (lf 3408231) (lf 7969876246530466807864) (lf 3825410069)) (node (lf 101716973740181) (lf 12080218164) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385237) (lf 1022431474018287628) (lf 5973385237) (lf 5973385237)) (node (lf 8523751535) (lf 7010483402019495477262) (lf 8523751535) (lf 8523751535))) (node (node (lf 12819030159) (lf 1144009971924451374) (lf 12819030159) (lf 12819030159)) (node (lf 4094074925) (lf 1008908577555447866) (lf 4094074925) (lf 4094074925)) (node (lf 136903762043033) (lf 1130525562596212762) (lf 136903762043033) (lf 136903762043033)) (node (lf 7852564565) (lf 8560117993903508357140) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1384583) (lf 3326211) (lf 6493992592248802672672) (lf 1384583)) (node (lf 12416589993) (lf 1144037459715145824) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489772093574) (lf 8855446074954330406990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709622460577) (lf 1022439174492110918) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14026940559) (lf 3359035) (lf 8560145024297365651492) (lf 14026940559)) (node (lf 131403384938639) (lf 1080959575597170734) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 9371981937213971415130) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136904835915945) (lf 7010510422517748121612) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1269787) (lf 3457393) (lf 7969930293024530235454) (lf 1269787)) (node (lf 9002857885867424645268) (lf 8855446060660679245876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1022435872199081998) (lf 1761367) (lf 1761367)) (node (lf 17114718383) (lf 8191201123528620867598) (lf 17114718383) (lf 17114718383))) (node (node (lf 1335331) (lf 1105974) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 123157785346106) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967331868874) (lf 1130517866417356832) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8523800631) (lf 8560289130689348747284) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204357) (lf 16712130745) (lf 8191102048734865047574) (lf 1204357)) (node (lf 125906229436579) (lf 136348502523980) (lf 125906229436579) (lf 125906229436579)) (node (lf 1515697) (lf 1035944469373550668) (lf 1515697) (lf 1515697)) (node (lf 69825498701911) (lf 1022425978204897318) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 10403045515) (lf 3326229) (lf 7010591498306157215776) (lf 10403045515)) (node (lf 1417261) (lf 17046757502) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 8486511196778003169364) (lf 14564335817) (lf 14564335817)) (node (lf 128108474179749) (lf 6051198665889813790732) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1220629) (lf 3342663) (lf 8191183127821809025072) (lf 1220629)) (node (lf 11879686313) (lf 117659421818926) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353681) (lf 136354743648356) (lf 132506252353681) (lf 132506252353681)) (node (lf 109412288176133264657432618) (lf 8560136003903971360780) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 221197) (lf 3441023) (lf 221197) (lf 221197)) (node (lf 11511308765289750265880) (lf 981897974504865846) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 118211661586583) (lf 1022407285433204758) (lf 118211661586583) (lf 118211661586583)) (node (lf 8892402629997261095088) (lf 7305631310497920057364) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 565253) (lf 1007675) (lf 8191246163922941165590) (lf 565253)) (node (lf 88859811120685952419553286) (lf 14228185172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681115941660810297348) (lf 1035953265466703948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699612375) (lf 1044959919931719728) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 43433863553039) (lf 3211559) (lf 8191210140623480274976) (lf 43433863553039)) (node (lf 103915728511117) (lf 113261241024556) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 8412697199984778100822) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608413863) (lf 7010438364923710062604) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10256777044238889312262) (lf 3440987) (lf 8560226095687728234544) (lf 10256777044238889312262)) (node (lf 837768498751226002) (lf 136351119769646) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14295916739) (lf 1130491476795719692) (lf 14295916739) (lf 14295916739)) (node (lf 7584194661) (lf 8559955861018387841038) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805764239) (lf 1080958477495304236) (lf 10805764239) (lf 10805764239)) (node (lf 94905178124557991190806554) (lf 1035953265466703926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103971162662587912732344344) (lf 1022413882771505178) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023603) (lf 6936768486617095995412) (lf 2023603) (lf 2023603)))) (node (node (node (lf 204807) (lf 9408965512754617893054) (lf 6936768489915630878746) (lf 204807)) (node (lf 3825541157) (lf 14630821978) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 8855401038958056620110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332689952801) (lf 1022439173821022268) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2214731791) (lf 3309873) (lf 7010555471708161441828) (lf 2214731791)) (node (lf 34637904994319) (lf 9372026947921477763116) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 9372062999808240975958) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528037642341) (lf 7305631306099873546252) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5973155865) (lf 3178857) (lf 7231979464182001549372) (lf 5973155865)) (node (lf 103916265447589) (lf 8412643138097551884340) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 1022398488803180558) (lf 119311307530389) (lf 119311307530389)) (node (lf 7449927759) (lf 6125057700878335901710) (lf 7449927759) (lf 7449927759))) (node (node (lf 999887088542466190) (lf 12080701492) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12685058221) (lf 8043708259921224646714) (lf 12685058221) (lf 12685058221)) (node (lf 136903762026649) (lf 1022413883174158368) (lf 136903762026649) (lf 136903762026649)) (node (lf 16712114357) (lf 8560136008302017871892) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1384581) (lf 3178761) (lf 8191093047033168429088) (lf 1384581)) (node (lf 1400875) (lf 15301910628) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 9150611994532729618510) (lf 5436416071) (lf 5436416071)) (node (lf 827491) (lf 1044959922079203408) (lf 827491) (lf 827491))) (node (node (lf 14027071633) (lf 3506491) (lf 8191147093527231856678) (lf 14027071633)) (node (lf 8781505959783715651726) (lf 7600896323561772761134) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192783) (lf 9372063002007264231514) (lf 62128917192783) (lf 62128917192783)) (node (lf 136904835899561) (lf 6936768482219049484300) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 50031738707979) (lf 3391859) (lf 8560262132181328658494) (lf 50031738707979)) (node (lf 31339772698647) (lf 9371972909123995729972) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 1022401787740766228) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992464) (lf 6124994653782087483412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013838499) (lf 981886982274367546) (lf 12013838499) (lf 12013838499)) (node (lf 17114325167) (lf 9371972912422530613306) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956382669815962) (lf 1022439171941974048) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114800375) (lf 7010456384819777716246) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 1335431) (lf 16712114393) (lf 6936804516513626652694) (lf 1335431)) (node (lf 125906229502117) (lf 1105996) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1035945568885194828) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 1044959919260631078) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13624369291) (lf 3277079) (lf 8191183119025716002848) (lf 13624369291)) (node (lf 33538124849165) (lf 9371729710346070769708) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 8855464092651374805076) (lf 5302231115) (lf 5302231115)) (node (lf 9003056068993060733092) (lf 6936642381429482881036) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 83418980840614172431630340) (lf 3539279) (lf 7305757426680649449520) (lf 83418980840614172431630340)) (node (lf 16174686353) (lf 9371927869829187059758) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898670224) (lf 9372063008604333998182) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1941707) (lf 7674737324360576057356) (lf 1941707) (lf 1941707))) (node (node (lf 270357) (lf 8925921287) (lf 270357) (lf 270357)) (node (lf 16711622837) (lf 1008922871206674486) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 1022420479572934678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974931) (lf 8560009907512451268628) (lf 974931) (lf 974931)))) (node (node (node (lf 1613957) (lf 2089087) (lf 6493974574551758274586) (lf 1613957)) (node (lf 127005338427555) (lf 1035945571099918422) (lf 127005338427555) (lf 127005338427555)) (node (lf 125908377215173) (lf 1080990361923141708) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587355) (lf 1022424879901212728) (lf 17114587355) (lf 17114587355))) (node (node (lf 9961593105863934074886) (lf 3375405) (lf 8560172043696106668064) (lf 9961593105863934074886)) (node (lf 130304812884133) (lf 117659287601196) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 9371927891819419615318) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266394278) (lf 5903651734897633214476) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14429642899) (lf 3162463) (lf 7674692312553558081592) (lf 14429642899)) (node (lf 64325524332597) (lf 1008905279020384308) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430134419) (lf 1130500272888872972) (lf 14430134419) (lf 14430134419)) (node (lf 7315693613) (lf 6125012664882062114830) (lf 7315693613) (lf 7315693613))) (node (node (lf 14966595727) (lf 11543085063) (lf 14966595727) (lf 14966595727)) (node (lf 9224227824150620029082) (lf 15435874358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509781) (lf 1022421579353014298) (lf 123709622509781) (lf 123709622509781)) (node (lf 1859795) (lf 8191147083631627206676) (lf 1859795) (lf 1859795)))) (node (node (node (lf 335889) (lf 2089201) (lf 8560117997202043240474) (lf 335889)) (node (lf 7046897705) (lf 1035951068658057312) (lf 7046897705) (lf 7046897705)) (node (lf 127008023060679) (lf 8265123242996786741326) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332287299617) (lf 1022435875420307518) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288473613) (lf 3408183) (lf 7674674287159932289060) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 6862999539014284247086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 123159932829786) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528037642281) (lf 8560009903114404757516) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14563877015) (lf 3359083) (lf 8191210156016643063868) (lf 14563877015)) (node (lf 134702591025301) (lf 116560312827956) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 1130491476929937422) (lf 134704738771093) (lf 134704738771093)) (node (lf 7449731119) (lf 7305658328797149446158) (lf 7449731119) (lf 7449731119))) (node (node (lf 999903581216882830) (lf 119855693643830) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 69823216705591) (lf 9371873833230728282170) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150562459341049888920) (lf 1130506871300915232) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1117027413064843444) (lf 8191210134026410508308) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 1646737) (lf 3293449) (lf 7674593220167616217120) (lf 1646737)) (node (lf 3959775267) (lf 15436144742) (lf 3959775267) (lf 3959775267)) (node (lf 5973286981) (lf 131955220676686) (lf 5973286981) (lf 5973286981)) (node (lf 1892579) (lf 5460875833932270125068) (lf 1892579) (lf 1892579))) (node (node (lf 1543675923) (lf 3350935) (lf 8560118003799113007142) (lf 1543675923)) (node (lf 26941189365777) (lf 9371783754641110941742) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192777) (lf 125359358771296) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150634525732254580904) (lf 6936804511016068513804) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14698111115) (lf 3252619) (lf 8191291226307494019142) (lf 14698111115)) (node (lf 93696104703966975552176150) (lf 136351522422836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 1022413882368851988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194321) (lf 7969669061156398088212) (lf 16175194321) (lf 16175194321))) (node (node (lf 8338730055520019054755) (lf 12482723845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819308721) (lf 136351925076026) (lf 12819308721) (lf 12819308721)) (node (lf 6107603021) (lf 1022418281489170468) (lf 6107603021) (lf 6107603021)) (node (lf 17114783959) (lf 6493974572352735019030) (lf 17114783959) (lf 17114783959)))))) (node (node (node (node (node (lf 286727) (lf 13872496543863466164312) (lf 7969714098252183502870) (lf 286727)) (node (lf 88255274378863047984037892) (lf 117656804573260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685090993) (lf 1026933971449659468) (lf 12685090993) (lf 12685090993)) (node (lf 794701) (lf 936838890701586468) (lf 794701) (lf 794701))) (node (node (lf 1006739467) (lf 3244303) (lf 7010555469509138186272) (lf 1006739467)) (node (lf 11611234443) (lf 16107233392) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 8265105231896812109908) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280644) (lf 6493893502061884063756) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14161191059) (lf 3260741) (lf 7674701309857208188966) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 8265069182209072152622) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461164236816) (lf 131956428636256) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 892971) (lf 8191183108030599725068) (lf 892971) (lf 892971))) (node (node (lf 2214813709) (lf 3473785) (lf 8560289163674697580624) (lf 2214813709)) (node (lf 66524279136309) (lf 12482723894) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110881991) (lf 1022431474555158548) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175177937) (lf 7010456383720266088468) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1335443) (lf 16712016089) (lf 7969840199041750106134) (lf 1335443)) (node (lf 1368103) (lf 13825515598) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 1080983764853276748) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 1022421580829409328) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 81000834017446539126980612) (lf 3244321) (lf 7969840204539308245024) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 837764093791649836) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 126458065109076) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798886) (lf 8191020978444014092300) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 954862087049461892) (lf 3424599) (lf 7305766433879904206896) (lf 954862087049461892)) (node (lf 3557187603) (lf 125356003328046) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 1022395190134030348) (lf 6107603027) (lf 6107603027)) (node (lf 1958059) (lf 5903624714399380570126) (lf 1958059) (lf 1958059))) (node (node (lf 172045) (lf 927836090164428844) (lf 172045) (lf 172045)) (node (lf 1116994424494424216) (lf 1008926169741606966) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076798001593970114710) (lf 1022439171270885398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 7674584206371291693076) (lf 2023669) (lf 2023669)))) (node (node (node (lf 581639) (lf 115457101795695841518534718) (lf 7969714100451206758426) (lf 581639)) (node (lf 1035923583015338118) (lf 14362001415) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026937276696404100) (lf 17046683724) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9371954918371161194702) (lf 1044959920468590648) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 11745222795) (lf 3440943) (lf 8191291205416773091360) (lf 11745222795)) (node (lf 8707655931444491223180) (lf 123156845821996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465414) (lf 9371954913417183887446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454243941) (lf 7969687071156861091852) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3825410071) (lf 3424613) (lf 7969849224932702535736) (lf 3825410071)) (node (lf 93091568007182266614972436) (lf 9371783757939645825076) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972369429) (lf 1022421578413490188) (lf 48933972369429) (lf 48933972369429)) (node (lf 131957302001836) (lf 6493974567954688507918) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 12819062927) (lf 11678031918) (lf 12819062927) (lf 12819062927)) (node (lf 33539064504365) (lf 1144050653250650166) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904298930391) (lf 1022435873004388378) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131109) (lf 7674674278363839266836) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 79791760605869320014184452) (lf 139654621692128) (lf 8191210137324945391642) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 15033475168) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 9371927887421373104206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025113761) (lf 1044959921273897028) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9731956877) (lf 3227961) (lf 7674701308757696561188) (lf 9731956877)) (node (lf 105015240155279) (lf 981880382318624814) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781587041621250719886) (lf 9371972930014716657754) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 128108608659657) (lf 7231862344203410636812) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14563942553) (lf 3375473) (lf 8560226102284798001212) (lf 14563942553)) (node (lf 9002857885867424759956) (lf 8265123228703135580212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 1022420479036063758) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16040911055) (lf 7010609502809062080526) (lf 16040911055) (lf 16040911055))) (node (node (lf 1319057) (lf 442373) (lf 1319057) (lf 1319057)) (node (lf 1564859) (lf 119859250413626) (lf 1564859) (lf 1564859)) (node (lf 104576584825607806998102042) (lf 1022425977802244128) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147447) (lf 8191291198819703324692) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 286739) (lf 13872496542763149099064) (lf 6936723451720333836310) (lf 286739)) (node (lf 99517145063587) (lf 125353386082380) (lf 99517145063587) (lf 99517145063587)) (node (lf 1548465) (lf 13825065036) (lf 1548465) (lf 1548465)) (node (lf 53332690034767) (lf 1022418281623388198) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 10403029131) (lf 3195157) (lf 8191147090228696973344) (lf 10403029131)) (node (lf 12550758563) (lf 16643981319) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 119860995244116) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132901) (lf 5534689831825006821388) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 12013756563) (lf 3211591) (lf 7969930279830390702118) (lf 12013756563)) (node (lf 11879702697) (lf 9371873826633658515502) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573265) (lf 9150621013826612281444) (lf 123709085573265) (lf 123709085573265)) (node (lf 811083) (lf 7674692288364302270476) (lf 811083) (lf 811083))) (node (node (lf 4093861909) (lf 3359103) (lf 4093861909) (lf 4093861909)) (node (lf 11511025036863824265240) (lf 125351037075510) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441649815) (lf 1044959918052671508) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175145137) (lf 6789122476433113088020) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 106501) (lf 9187586568371679461560) (lf 8560145016600784257046) (lf 106501)) (node (lf 88858040197222780681601030) (lf 1035944471588290644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 1035951066443415628) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321423) (lf 936845487771353136) (lf 15101321423) (lf 15101321423))) (node (node (lf 94567463469188) (lf 3227941) (lf 7305766425083811184672) (lf 94567463469188)) (node (lf 103915728511141) (lf 11543347244) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 136353669906516) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407277777063) (lf 6124994649384040972300) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10256632912558071889926) (lf 3293529) (lf 8560172052492199690288) (lf 10256632912558071889926)) (node (lf 12148170899) (lf 9371981913024715604014) (lf 12148170899) (lf 12148170899)) (node (lf 6107586579) (lf 1130488178260787212) (lf 6107586579) (lf 6107586579)) (node (lf 2056363) (lf 6936642382528994508814) (lf 2056363) (lf 2056363))) (node (node (lf 10805797007) (lf 1026915281966759980) (lf 10805797007) (lf 10805797007)) (node (lf 94905178124558541550665754) (lf 1080987063388209206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769431) (lf 1130491477735243802) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 7010510426915794632724) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1630343) (lf 17114718431) (lf 6494001596149522546714) (lf 1630343)) (node (lf 3825541159) (lf 1080983764853276679) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 8265105228598277226574) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510338081) (lf 1022425979681292348) (lf 6510338081) (lf 6510338081))) (node (node (lf 7600842263877932630150) (lf 3211569) (lf 8560289137286418513952) (lf 7600842263877932630150)) (node (lf 1433647) (lf 126455380754476) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 126458199326806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454243913) (lf 6936696424625011425292) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5972893717) (lf 3424615) (lf 8191291218610912624696) (lf 5972893717)) (node (lf 103915996995749) (lf 1144013269854945332) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 1022435872064864268) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211023) (lf 7305631307199385174030) (lf 7584211023) (lf 7584211023))) (node (node (lf 14966513807) (lf 981883683739484212) (lf 14966513807) (lf 14966513807)) (node (lf 12685107381) (lf 1080966172667117626) (lf 12685107381) (lf 12685107381)) (node (lf 123709622493385) (lf 1044959918455324698) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852564533) (lf 7010609506107596963860) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1646727) (lf 3514795) (lf 6789140497428692369440) (lf 1646727)) (node (lf 15637815465) (lf 1035953267547095140) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489704943750) (lf 123159127523406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15101272225) (lf 1044959921408114758) (lf 15101272225) (lf 15101272225))) (node (node (lf 10805715085) (lf 3391803) (lf 7674728330355460833316) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 1116988373153005614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 131956025983066) (lf 1712209) (lf 1712209)) (node (lf 136905372803301) (lf 7674593209172499939340) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3959644179) (lf 3482023) (lf 8191291221909447508030) (lf 3959644179)) (node (lf 31339772796951) (lf 123157382692916) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587207) (lf 1022439170734014478) (lf 48934106587207) (lf 48934106587207)) (node (lf 16040714415) (lf 8191210130727875624974) (lf 16040714415) (lf 16040714415))) (node (node (lf 2617548835) (lf 139647037456438) (lf 2617548835) (lf 2617548835)) (node (lf 2089151) (lf 9371954898024021098554) (lf 2089151) (lf 2089151)) (node (lf 1126021967331868826) (lf 1022435873407041568) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 7986798679) (lf 5903651740395191353366) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1335429) (lf 136905775456441) (lf 6936768487716607623190) (lf 1335429)) (node (lf 99517413531813) (lf 622597) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 1117009263874179148) (lf 1515681) (lf 1515681)) (node (lf 69825498701903) (lf 1022431475763118118) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 11476787339) (lf 3162391) (lf 7305739403486046912544) (lf 11476787339)) (node (lf 33538393350181) (lf 783720896786710572) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 123159530176596) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229124) (lf 6124985642184786214924) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3556941843) (lf 3457357) (lf 8560118009296671146032) (lf 3556941843)) (node (lf 11879686289) (lf 8265123225404600696878) (lf 11879686289) (lf 11879686289)) (node (lf 1080987069898670280) (lf 139653278580836) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1958125) (lf 7305766414088694906892) (lf 1958125) (lf 1958125))) (node (node (lf 499739) (lf 3473791) (lf 499739) (lf 499739)) (node (lf 11511308765289616048152) (lf 1008919572671742006) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068487) (lf 1022408384944848918) (lf 135804653068487) (lf 135804653068487)) (node (lf 974965) (lf 7674566191972782178324) (lf 974965) (lf 974965)))) (node (node (node (lf 1155205) (lf 2089211) (lf 8191291199919214952470) (lf 1155205)) (node (lf 96218610196643) (lf 1008923973335646294) (lf 96218610196643) (lf 96218610196643)) (node (lf 97926681115943860034904068) (lf 1080989262411497548) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14967070935) (lf 846777891659677752) (lf 14967070935) (lf 14967070935))) (node (node (lf 9961448974183116652550) (lf 3227943) (lf 8560145022098342395936) (lf 9961448974183116652550)) (node (lf 130304812916909) (lf 116559775957036) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448781) (lf 8855419057754612645974) (lf 5436448781) (lf 5436448781)) (node (lf 131407143297191) (lf 7674521151578461880332) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10256777044238822162438) (lf 3473755) (lf 8191327243009885143088) (lf 10256777044238822162438)) (node (lf 1482805) (lf 9372062977818008420398) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1022407284762116108) (lf 14295916691) (lf 14295916691)) (node (lf 7584194637) (lf 5903633721598635327502) (lf 7584194637) (lf 7584194637))) (node (node (lf 12819112087) (lf 1080958476085460999) (lf 12819112087) (lf 12819112087)) (node (lf 103916399648923) (lf 15301640246) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048106303450790821912) (lf 1022418280818081818) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056419) (lf 7010555462912068419604) (lf 2056419) (lf 2056419)))) (node (node (node (lf 335879) (lf 17114800353) (lf 7010555466210603302938) (lf 335879)) (node (lf 7046766629) (lf 14630469639) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821735768226848774) (lf 9150548944137946316878) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510288977) (lf 1044959920737026108) (lf 6510288977) (lf 6510288977))) (node (node (lf 3288473615) (lf 3375413) (lf 8191147092427720228900) (lf 3288473615)) (node (lf 34637770743823) (lf 136350985551916) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858267791) (lf 139652339056726) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454227529) (lf 7674566187574735667212) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10268893333) (lf 3211625) (lf 7305766440476973973564) (lf 10268893333)) (node (lf 103916265447573) (lf 9150512901047276126260) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1022399588314824718) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449927727) (lf 7674584203072756809742) (lf 7449927727) (lf 7449927727))) (node (node (lf 999903581619568790) (lf 1144013269854748677) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 103916332548268) (lf 8265069188806141919290) (lf 103916332548268) (lf 103916332548268)) (node (lf 9150593986187843240136) (lf 1130500274231050272) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16443547861) (lf 7305766418486741418004) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1646725) (lf 3211529) (lf 6789149504627947126816) (lf 1646725)) (node (lf 3154485291) (lf 15301927012) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 125358150811726) (lf 5973286983) (lf 5973286983)) (node (lf 843875) (lf 1022439175700070488) (lf 843875) (lf 843875))) (node (node (lf 14027202705) (lf 3522875) (lf 8560081975002093977638) (lf 14027202705)) (node (lf 8781505959783715618958) (lf 8264979110216524578862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434513) (lf 139652607492186) (lf 62127843434513) (lf 62127843434513)) (node (lf 9150666052579048063176) (lf 7010555458514021908492) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12550627475) (lf 3424627) (lf 8560289153779092930622) (lf 12550627475)) (node (lf 34638307581975) (lf 126455917625396) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1022405086275698708) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992432) (lf 6789077440436839301140) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476983971) (lf 981886982408585274) (lf 11476983971) (lf 11476983971)) (node (lf 12819341489) (lf 126456320278586) (lf 12819341489) (lf 12819341489)) (node (lf 6510305365) (lf 1044959918857977888) (lf 6510305365) (lf 6510305365)) (node (lf 16712130791) (lf 7674539171474529533974) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1597575) (lf 16712114361) (lf 7674674279463350894614) (lf 1597575)) (node (lf 6641602578041397330052) (lf 963883579015348302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5570601027) (lf 1080981565829988428) (lf 5570601027) (lf 5570601027)) (node (lf 69825364418639) (lf 828759095103651888) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7453250302387237781643) (lf 3293463) (lf 8560118000500578123808) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 98967589650476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107537483) (lf 9150611997831264501844) (lf 6107537483) (lf 6107537483)) (node (lf 9003074083391570215076) (lf 7010429357724455305228) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 117110136283283) (lf 3178833) (lf 7674692308155511570480) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 8855446057362144362542) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855446076609906933904) (lf 139653412798566) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1941675) (lf 7969885229540465754124) (lf 1941675) (lf 1941675))) (node (node (lf 4093911053) (lf 113258623778823) (lf 4093911053) (lf 4093911053)) (node (lf 136901614280873) (lf 14227767350) (lf 136901614280873) (lf 136901614280873)) (node (lf 8191327264458147414166) (lf 1022421579084578838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974899) (lf 6493992585651732906004) (lf 974899) (lf 974899)))) (node (node (node (lf 1105927) (lf 14093884496544902529118) (lf 6789122479731647971354) (lf 1105927)) (node (lf 783718705347707014) (lf 1080981565829988359) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 954873085387358340) (lf 1117019159478976588) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 140202699579599) (lf 1022425979412856888) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 9961593105863866925062) (lf 3440941) (lf 7674737335355692335136) (lf 9961593105863866925062)) (node (lf 130303739076749) (lf 9371909854331165917228) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232238784583) (lf 8412724221582542372950) (lf 52232238784583) (lf 52232238784583)) (node (lf 8781695141208057757862) (lf 6493947545257412608012) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 963853893275631750) (lf 3277151) (lf 7969840217733447778360) (lf 963853893275631750)) (node (lf 31339638464533) (lf 12080037940) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 828739303894351884) (lf 14698569923) (lf 14698569923)) (node (lf 7315497005) (lf 6493947546356924235790) (lf 7315497005) (lf 7315497005))) (node (node (lf 14966841505) (lf 11543830572) (lf 14966841505) (lf 14966841505)) (node (lf 9224227824150619963546) (lf 1144040757645852726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441764553) (lf 1022424877887946778) (lf 119311441764553) (lf 119311441764553)) (node (lf 1859763) (lf 6936804515414115024916) (lf 1859763) (lf 1859763)))) (node (node (node (lf 598033) (lf 2089185) (lf 7010609509406131847194) (lf 598033)) (node (lf 11342766245) (lf 1080987063388209157) (lf 11342766245) (lf 11342766245)) (node (lf 118211393151171) (lf 8412697195586731589710) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025179345) (lf 999903577525436478) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5435957261) (lf 3424567) (lf 8560118002699601379364) (lf 5435957261)) (node (lf 97318524510375) (lf 98967723868206) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439662223) (lf 9371954915616207143002) (lf 122609439662223) (lf 122609439662223)) (node (lf 108807751456828358694338600) (lf 6493992581253686394892) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10805780629) (lf 3391851) (lf 8560145037491505184828) (lf 10805780629)) (node (lf 103915996881045) (lf 8043744285419708792884) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 1022407284896333838) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194343) (lf 6936768483318561112078) (lf 16175194343) (lf 16175194343))) (node (node (lf 1318945) (lf 119855827861558) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 8265096210403906191418) (lf 69823216705583) (lf 69823216705583)) (node (lf 9150593986187843141784) (lf 855771896774901792) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023543) (lf 8560145015501272629268) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1384601) (lf 3326217) (lf 7969741125347505913888) (lf 1384601)) (node (lf 3959775243) (lf 1144040758115811430) (lf 3959775243) (lf 3959775243)) (node (lf 7047028805) (lf 136353267253326) (lf 7047028805) (lf 7047028805)) (node (lf 1859779) (lf 5534662810227242549260) (lf 1859779) (lf 1859779))) (node (node (lf 1812127763) (lf 3547567) (lf 7010609516003201613862) (lf 1812127763)) (node (lf 62125695688749) (lf 927837185985052718) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 9371972933313251541088) (lf 62128917192721) (lf 62128917192721)) (node (lf 9150666052579047833768) (lf 7010591487311040937996) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14698373275) (lf 3375481) (lf 8560226107782356140102) (lf 14698373275)) (node (lf 93696104730988573316399126) (lf 139650057355316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 1022420479438716948) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175194289) (lf 8191029990041315360788) (lf 16175194289) (lf 16175194289))) (node (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (node (lf 12819308705) (lf 9372062984415078187066) (lf 12819308705) (lf 12819308705)) (node (lf 745557) (lf 1022420480512458788) (lf 745557) (lf 745557)) (node (lf 16577781975) (lf 6789122477532624715798) (lf 16577781975) (lf 16577781975)))))) (node (node (node (node (node (lf 155659) (lf 13872496543863466164280) (lf 8191075027137100775446) (lf 155659)) (node (lf 88255274414891845003001860) (lf 123154228576332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685090977) (lf 1035941170838618188) (lf 12685090977) (lf 12685090977)) (node (lf 696397) (lf 1022439172210409508) (lf 696397) (lf 696397))) (node (node (lf 1812045835) (lf 3260687) (lf 7231916398394055458848) (lf 1812045835)) (node (lf 11745452195) (lf 1144046255204073479) (lf 11745452195) (lf 11745452195)) (node (lf 14027399367) (lf 8855401042256591503444) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076773038304280612) (lf 6789041407241773760524) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403111059) (lf 3293509) (lf 7969849215037097885734) (lf 10403111059)) (node (lf 11216124826914660876304) (lf 8486430111093989425198) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573321) (lf 9372026976508780085344) (lf 123709085573321) (lf 123709085573321)) (node (lf 909411) (lf 8560117989505461846028) (lf 909411) (lf 909411))) (node (node (lf 4093911067) (lf 3187075) (lf 8560289168072744091736) (lf 4093911067)) (node (lf 66524279136297) (lf 1144016568389681206) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653084887) (lf 1022435872601735188) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175177905) (lf 7674539170375017906196) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 1597587) (lf 16712016057) (lf 8191201127926667378710) (lf 1597587)) (node (lf 30239724216359) (lf 13825531982) (lf 30239724216359) (lf 30239724216359)) (node (lf 14161600707) (lf 14630469708) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 1022425978875985968) (lf 15101321435) (lf 15101321435))) (node (node (lf 95117487743115) (lf 3277089) (lf 8191201133424225517600) (lf 95117487743115)) (node (lf 97318390292621) (lf 102266124582956) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 9150666041026793046100) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563297027211302) (lf 8559955859918876213260) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 954862087250813060) (lf 3178841) (lf 7969849220534656024624) (lf 954862087250813060)) (node (lf 3959873587) (lf 9371972905825460846638) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 1022398488668962828) (lf 6107619411) (lf 6107619411)) (node (lf 1859787) (lf 6051198666989325418510) (lf 1859787) (lf 1859787))) (node (node (lf 499733) (lf 963864887183458348) (lf 499733) (lf 499733)) (node (lf 1531963) (lf 1080983764853276726) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1130525562327777302) (lf 1777753) (lf 1777753)) (node (lf 2007267) (lf 8191093040436098662420) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1171591) (lf 17114783983) (lf 8191075029336124031002) (lf 1171591)) (node (lf 1384489) (lf 1008926172224684122) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 8043735292514105196622) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 1022421581634715708) (lf 1843297) (lf 1843297))) (node (node (lf 13892706443) (lf 3457327) (lf 8560226086891635212320) (lf 13892706443)) (node (lf 8707709976289488486540) (lf 9371954890327439704108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100948774286038799349235726) (lf 8486529212276024311894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66527500755045) (lf 8191048000041778364428) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5972893719) (lf 3457381) (lf 8191210153817619808312) (lf 5972893719)) (node (lf 93091568025196665124454420) (lf 927840484519936052) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 46734814781461) (lf 1022424876948422668) (lf 46734814781461) (lf 46734814781461)) (node (lf 1957999) (lf 6789122473134578204686) (lf 1957999) (lf 1957999))) (node (node (lf 14966546575) (lf 11678048302) (lf 14966546575) (lf 14966546575)) (node (lf 4094124085) (lf 17046683702) (lf 4094124085) (lf 4094124085)) (node (lf 123709622509721) (lf 1130522264061280282) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131093) (lf 7969822183543728963604) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1187975) (lf 3162371) (lf 8560145018799807512602) (lf 1187975)) (node (lf 12416524453) (lf 15033171975) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 8412724217184495861838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101321377) (lf 1022431477910601798) (lf 15101321377) (lf 15101321377))) (node (node (lf 10805715087) (lf 3277113) (lf 7969849213937586257956) (lf 10805715087)) (node (lf 96218744414351) (lf 1008901980485500974) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 8855473103149164445786) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132506789404873) (lf 7674584201973245181964) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14564139161) (lf 3408241) (lf 8560289152679581302844) (lf 14564139161)) (node (lf 9002839869819446395028) (lf 119858847760436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 1022425976594284558) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16040911023) (lf 7674692289463813898254) (lf 16040911023) (lf 16040911023))) (node (node (lf 1843361) (lf 1089590) (lf 1843361) (lf 1843361)) (node (lf 17114325179) (lf 9371927876426256826426) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 1130512368859136032) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800679) (lf 8560226080294565445652) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712130793) (lf 7305658333195195957270) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 126452897726540) (lf 99517413499043) (lf 99517413499043)) (node (lf 1548449) (lf 963886874261880908) (lf 1548449) (lf 1548449)) (node (lf 69825498701915) (lf 1022420480646676518) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 11476770955) (lf 3277077) (lf 8560081971703559094304) (lf 11476770955)) (node (lf 12550758539) (lf 16644104312) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 9371927890719907987540) (lf 14564270277) (lf 14564270277)) (node (lf 134705812644037) (lf 5682263784414951669772) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14161240211) (lf 3260743) (lf 6936804530807277813808) (lf 14161240211)) (node (lf 11879702673) (lf 116559910174766) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595473) (lf 126459138850916) (lf 132505178595473) (lf 132505178595473)) (node (lf 811051) (lf 7969840193544191967244) (lf 811051) (lf 811051))) (node (node (lf 221205) (lf 3383707) (lf 221205) (lf 221205)) (node (lf 11511308765289750364184) (lf 622646) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 135804250415255) (lf 1022401787874983958) (lf 135804250415255) (lf 135804250415255)) (node (lf 132506789224625) (lf 6936696429023057936404) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 172037) (lf 1040507) (lf 8191237156723686408214) (lf 172037)) (node (lf 88859811084653856798556166) (lf 1117009264881107028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 15033172044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114603743) (lf 1022435874480783408) (lf 17114603743) (lf 17114603743))) (node (node (lf 94567664820356) (lf 3260709) (lf 7674701306558673305632) (lf 94567664820356)) (node (lf 97318390243469) (lf 1144008871808434220) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 139652204838996) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805324288199) (lf 6493929530858903093260) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10256777027746147745798) (lf 3342681) (lf 7969930285327948841008) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 131953073193006) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 720652912837263372) (lf 14430150867) (lf 14430150867)) (node (lf 1663147) (lf 7010429358823966933006) (lf 1663147) (lf 1663147))) (node (node (lf 12819112091) (lf 1026915279751708679) (lf 12819112091) (lf 12819112091)) (node (lf 94905178124558541550600218) (lf 15033172022) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882073) (lf 1022407285701640218) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023651) (lf 7674593213570546450452) (lf 2023651) (lf 2023651)))) (node (node (node (lf 57349) (lf 17114718399) (lf 7010510430214329516058) (lf 57349)) (node (lf 7046766631) (lf 1080983766396960858) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 8412679181188222074958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018385) (lf 1022431477239513148) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1187857) (lf 3244337) (lf 6789194542823244169252) (lf 1187857)) (node (lf 34637904994343) (lf 9371981911925203976236) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 131955757547606) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454243881) (lf 7010483400919983849484) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3825475609) (lf 3457383) (lf 8560226100085774745656) (lf 3825475609)) (node (lf 103915996995733) (lf 8043708256622689763380) (lf 103915996995733) (lf 103915996995733)) (node (lf 5704818709) (lf 1022439170599796748) (lf 5704818709) (lf 5704818709)) (node (lf 7584210991) (lf 7674566188674247294990) (lf 7584210991) (lf 7584210991))) (node (node (lf 14966841495) (lf 1080962874132037639) (lf 14966841495) (lf 14966841495)) (node (lf 12685107373) (lf 1116994970222952506) (lf 12685107373) (lf 12685107373)) (node (lf 136904298930389) (lf 1022407286104293408) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712114405) (lf 7674692292762348781588) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1187973) (lf 3547567) (lf 7010501426313609642016) (lf 1187973)) (node (lf 15637881001) (lf 1035953267681312868) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 9371954909019137376334) (lf 1646665) (lf 1646665)) (node (lf 15101206689) (lf 1022435876628267088) (lf 15101206689) (lf 15101206689))) (node (node (lf 11879456909) (lf 3440955) (lf 6789194543922755797030) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 11677384750) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 9372026973210245202010) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789388489) (lf 7969741114352389636108) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 6107389979) (lf 3539313) (lf 8560226103384309628990) (lf 6107389979)) (node (lf 34638441930791) (lf 9371954894725486215220) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587159) (lf 1044959917650018318) (lf 48934106587159) (lf 48934106587159)) (node (lf 1974385) (lf 7969930266636251168782) (lf 1974385) (lf 1974385))) (node (node (lf 11208532131) (lf 927843783054671879) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 8486529196882861523002) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331803290) (lf 1130522264463933472) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 7986798647) (lf 6125012669280108625942) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1138823) (lf 136905775325369) (lf 7010555464011580047382) (lf 1138823)) (node (lf 125905692598437) (lf 1089612) (lf 125905692598437) (lf 125905692598437)) (node (lf 1450145) (lf 14227767372) (lf 1450145) (lf 1450145)) (node (lf 52232909938767) (lf 1022435873809694758) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 13624270987) (lf 3211543) (lf 7674674284960909033504) (lf 13624270987)) (node (lf 26941055082509) (lf 6862972516317008347180) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 9371954912317672259668) (lf 15638143177) (lf 15638143177)) (node (lf 9003074085041039229092) (lf 6493920523659648335884) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3556974613) (lf 3440975) (lf 7010609521500759752752) (lf 3556974613)) (node (lf 16174686381) (lf 8855419035764380090414) (lf 16174686381) (lf 16174686381)) (node (lf 1008921229322158224) (lf 131956831289446) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1941731) (lf 7969849200743446724620) (lf 1941731) (lf 1941731))) (node (node (lf 2214764557) (lf 3506559) (lf 2214764557) (lf 2214764557)) (node (lf 12416622761) (lf 13825065014) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 1022413882503069718) (lf 122609976533143) (lf 122609976533143)) (node (lf 958515) (lf 7969714097152671875092) (lf 958515) (lf 958515)))) (node (node (node (lf 1220741) (lf 2056411) (lf 8560226081394077073430) (lf 1220741)) (node (lf 127004935774371) (lf 1026938371845161046) (lf 127004935774371) (lf 127004935774371)) (node (lf 117111478853827) (lf 1117018059967332428) (lf 117111478853827) (lf 117111478853827)) (node (lf 140202699612367) (lf 1022420481854636088) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 9961593089371192508422) (lf 3260711) (lf 7305793446681575456800) (lf 9961593089371192508422)) (node (lf 130304007577741) (lf 8043744281021662281772) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167947789) (lf 9150566962934502342742) (lf 5167947789) (lf 5167947789)) (node (lf 135805189808295) (lf 7969669056758351577100) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 118207768879251) (lf 3490139) (lf 8560289146082511536176) (lf 118207768879251)) (node (lf 33538930286629) (lf 139649654702126) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 1022408384273760268) (lf 14698602707) (lf 14698602707)) (node (lf 7584194605) (lf 6124994650483552600078) (lf 7584194605) (lf 7584194605))) (node (node (lf 14966595735) (lf 1116987273641295879) (lf 14966595735) (lf 14966595735)) (node (lf 103916399583387) (lf 1144039658134208566) (lf 103916399583387) (lf 103916399583387)) (node (lf 103972048137830297584074776) (lf 1022420479841370138) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056403) (lf 7305703368091958116372) (lf 2056403) (lf 2056403)))) (node (node (node (lf 598023) (lf 2089209) (lf 6936804518712649908250) (lf 598023)) (node (lf 3825606697) (lf 14630838362) (lf 3825606697) (lf 3825606697)) (node (lf 118210990497987) (lf 117661569302606) (lf 118210990497987) (lf 118210990497987)) (node (lf 6510288929) (lf 1022425979815510078) (lf 6510288929) (lf 6510288929))) (node (node (lf 5435957263) (lf 3391797) (lf 8560081973902582349860) (lf 5435957263)) (node (lf 34637770711055) (lf 9372062976718496792620) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945487) (lf 8412724223781565628506) (lf 122609573945487) (lf 122609573945487)) (node (lf 66527500738633) (lf 7969714092754625363980) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805780631) (lf 3228009) (lf 7674701321951836094524) (lf 10805780631)) (node (lf 101716973625493) (lf 113261777895476) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 1022401787338113038) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523735119) (lf 6789149494732342476814) (lf 8523735119) (lf 8523735119))) (node (node (lf 999903581619568782) (lf 1144013270325116980) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1564735) (lf 8855364999165921312826) (lf 1564735) (lf 1564735)) (node (lf 8265118743802991411352) (lf 1022418281220735008) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16443547829) (lf 7674701299961603538964) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1253521) (lf 3227913) (lf 6936723457217891975200) (lf 1253521)) (node (lf 3959791659) (lf 1080990361923141639) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 126457662455886) (lf 7047028807) (lf 7047028807)) (node (lf 811043) (lf 1044959922616074328) (lf 811043) (lf 811043))) (node (node (lf 7674638256168252850316) (lf 3162431) (lf 6936804525309719674918) (lf 7674638256168252850316)) (node (lf 8781505959233624260750) (lf 9150422825756193669166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 8486529217773582450784) (lf 62128917192781) (lf 62128917192781)) (node (lf 9150666052579048063144) (lf 7674638245168773726220) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14698111123) (lf 3473779) (lf 8560181070686570725444) (lf 14698111123)) (node (lf 93696104730989123407855654) (lf 9371981916323250487348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641470535) (lf 1022407285298987028) (lf 52232641470535) (lf 52232641470535)) (node (lf 13577312605488510795824) (lf 6936651393026784149524) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013854883) (lf 1008908580172857402) (lf 12013854883) (lf 12013854883)) (node (lf 12819341473) (lf 131953878499386) (lf 12819341473) (lf 12819341473)) (node (lf 6510305357) (lf 1022408385884373028) (lf 6510305357) (lf 6510305357)) (node (lf 16712130775) (lf 8191048005539336503318) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 1204363) (lf 136905641238745) (lf 8191183113528157863958) (lf 1204363)) (node (lf 8412490009117514285188) (lf 981897977524863054) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 1117010363385823308) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756520526) (lf 1022418282294476848) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 1155085) (lf 3326231) (lf 7010609512704666730528) (lf 1155085)) (node (lf 90673421184014633310388236) (lf 837764092583657516) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107553867) (lf 125358553464916) (lf 6107553867) (lf 6107553867)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3211601) (lf 7969840213335401267248) (lf 117110136316053)) (node (lf 1466419) (lf 123156980039726) (lf 1466419) (lf 1466419)) (node (lf 1080987069898621072) (lf 136355548954736) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1958115) (lf 7969930265536739541004) (lf 1958115) (lf 1958115))) (node (node (lf 270349) (lf 131950321729543) (lf 270349) (lf 270349)) (node (lf 136901614280857) (lf 1008923970718318646) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076798002144061571222) (lf 1022425977131155478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811059) (lf 6789140490831622602772) (lf 811059) (lf 811059)))) (node (node (node (lf 122887) (lf 14093884496544902529086) (lf 6936696432321592819738) (lf 122887)) (node (lf 8486285992611741450374) (lf 1117010364392734806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026930679425286276) (lf 15435874380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 14967038159) (lf 1022431476971077688) (lf 14967038159) (lf 14967038159))) (node (node (lf 96216999387275) (lf 3457325) (lf 7969885240535582031904) (lf 96216999387275)) (node (lf 130304812884109) (lf 8265123224305089069100) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 8486511197877514797142) (lf 44535523106831) (lf 44535523106831)) (node (lf 9076843046387410583718) (lf 6789095450437302304780) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1253401) (lf 3318163) (lf 8191201146618365050936) (lf 1253401)) (node (lf 33538661720085) (lf 1144013269854765108) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 1022418279878557708) (lf 14698569875) (lf 14698569875)) (node (lf 16175177957) (lf 6789095451536813932558) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111055) (lf 1144008871808172039) (lf 10403111055) (lf 10403111055)) (node (lf 9224218816401005428890) (lf 16107044918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043093) (lf 1022425977399590938) (lf 136903762043093) (lf 136903762043093)) (node (lf 1728691) (lf 7010591491709087449108) (lf 1728691) (lf 1728691)))) (node (node (node (lf 335897) (lf 2040049) (lf 7674692296060883664922) (lf 335897)) (node (lf 11879653543) (lf 1080987064797626464) (lf 11879653543) (lf 11879653543)) (node (lf 127007486173379) (lf 8855419053356566134862) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101321433) (lf 1022439173955239998) (lf 15101321433) (lf 15101321433))) (node (node (lf 3288604689) (lf 3473719) (lf 7010609514903689986084) (lf 3288604689)) (node (lf 97318524510351) (lf 9371756733043346669614) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405532684431) (lf 8486529214475047567450) (lf 131405532684431) (lf 131405532684431)) (node (lf 108807751488355205487591464) (lf 6789140486433576091660) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12416393365) (lf 3457387) (lf 8191246184813662093372) (lf 12416393365)) (node (lf 134702322458773) (lf 8265105214304626065460) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070630109380) (lf 1022408384407977998) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16175194319) (lf 7674638246268285353998) (lf 16175194319) (lf 16175194319))) (node (node (lf 6509830161) (lf 123154362794038) (lf 6509830161) (lf 6509830161)) (node (lf 69823216672815) (lf 116560715481146) (lf 69823216672815) (lf 69823216672815)) (node (lf 9150593986187708924056) (lf 1022421579755667488) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523817079) (lf 7674728321559367811092) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1646745) (lf 3195149) (lf 8560036935707285307424) (lf 1646745)) (node (lf 11745468587) (lf 1144040758250029158) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 9372062995410194464846) (lf 5973352521) (lf 5973352521)) (node (lf 1859747) (lf 5682236762817187397644) (lf 1859747) (lf 1859747))) (node (node (lf 10134659219) (lf 3178821) (lf 7674692302657953431590) (lf 10134659219)) (node (lf 62125695688721) (lf 1008901980485681198) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553310987325458780586000) (lf 8855473106447699329120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9150666052578913616040) (lf 7231952416195958210572) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 120409073868947) (lf 3408249) (lf 8191327255104513048646) (lf 120409073868947)) (node (lf 1515577) (lf 1008908577555300406) (lf 1515577) (lf 1515577)) (node (lf 122610110882003) (lf 1022421578950361108) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175177961) (lf 5903651739295679725588) (lf 16175177961) (lf 16175177961))) (node (node (lf 55528894308389) (lf 12482723847) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564857) (lf 139650460008506) (lf 1564857) (lf 1564857)) (node (lf 745549) (lf 1022421580024102948) (lf 745549) (lf 745549)) (node (lf 1144050661371723990) (lf 6936696430122569564182) (lf 1144050661371723990) (lf 1144050661371723990)))))))
set_option maxRecDepth 524288 in
private def p33859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ae601b80391afa37f419e8e36a33b09e48ce4ee3806e00d401c8ee2a2a7454c8ae491992da24628a9c68322a54ade30c883ca56b4acc766818b207d4ace0c181971d8116062c087c0a5630ccc3e052af906609e41ec83aa9f43266491d4ee39f4241bc0cb8ee2a55b00d401c830b04fe0b12955c945130622f24bac8c711e114864c1852112e94aa61248e1a929b0b7c17283c08d2b19e434a46ed929a260c48b46958f9e1bb434a49478b7e166a491c96d128d140e28181e11246258c453487792f621dc03252958a0649fe93f8064a507019494182028b6f078449485b6998b249c44ac987112925ce4c589730f45287625f8575143932ee94a8898911b2624446488991a624fc4444c6f81f604ba62ccc6f0c1618343078c5898df32ec6378617198932ee30c861b189932c662d861d1961319665d861118c94a9e309861518954a8e95192a5a54a30bc2fd8c94a54b17d42fb8c16a547336c61386011919239647288cea543336c30c8cc28a27144c041529f87be2be2943cb85250e2f1a94ec7e70fde2f1a94dc323064e2cf246ec98311b94a663e69297930625d64ba87a291af26441a0898b11ad22064c38880925324a494ac97b114949de94a927719714a5630c861d18c54a4e4a788f0a5230f645e3528f923e21fe4c4887ea51b0c9c5d7528b86e6480a944c3db250f0f74577528581e6020a659c60f19654a0e4558874a50323b446d487980ca21e4495527f90ee25ec490527d808e0bda456c97b115949ee0758082a4f3059c04151ad8eb21fa48d652778c36315a93ac31b0632020a939c30b0ad31d8417945618ac21ea42b45271906e1da425188530f6217aa937c427083e157a936c8f511fa24e2923c83307b6491a492c983124949ae47e88f4a4d30c24177526786120bca4a7c96d129d483e41983db241d20fe417883f0f3a0eaa932c2f905dd484e33a9212a4c71f9c3a8883ca4c31c9c3dd85f0a4bf1134351518f8922020a8c6c839231a0efc8c7832f066248ca92ec87900c9463641c872f051a0a3c8c6525b914a23964bd88e4925b24b4474c93f11d1492e2dd924aa4b31acc37d487190e222ea92bc74b1079257e4af8712a46320e43df832f066248c42f95255907217b43df83c0a4a714c42f5525189e21dda927c83905120f8c1de524d8196139a91fd23f1249492e297859ea4931eac3df8562908720bc42152478fd621022ecc74b0fd620f22eac5d500fe1762922c5330a6a00aa921c83907e2214a914c8392451168e41c817d244d16762d187b10b3949063ac882f0fd60f7c41f523f9306264a91ec4a5094200aa91dc82f0fce1d4441f46a78cea1a9a91cc67b0eca118c3fe86c0a46f098c12e869692b719ec33f823e926f21c44ad871290db21b449b5235931624c2919c4a92463129c015522f813e0b12916d219132548ae33e867f005548a61f283c0a44f14dc31a85f2a44b1fa430e883c922b25b448a5223931a2592910c74b243f20bc41f521d83ee091290dc0cb05120fbc17951e585120bca464c6790e864792437c86f1191231646292199306253290bc27905b1485613a82fd05b125764ae8712a42711343535211908a482c16c51ad906209e41ee816f235a2112907c3270755483613c8327076520f6417883c92a7242c4a948c792da231a905c8c712da2652904c23d0ece0902903c04b047a1d9c8e45205806a47f4090520387260194473887992c621e2900c41f08cd0dae01c825d03de08821b0c3610f560daa054c035056602a28ffc5370bd947f608281030f8147ee19483b8a3f300dc3e887d3024d47de24384d30a3147d63d987bf0b353e9e7e4825304ae3e9c1578fba8aff15fc2c387c0a17f47d485f8473218547d623a847f217947ce35887fe8b2b1acc2458594a3e319ec35a8730a3df07bc10f821d0fae0d928f6c1ef043d47ae1b283610fa61f5c13486faa3cf19e433e843ea177479c85d8479218d42de85b847308e242e285bd0bd08f242da860d1eb218211c485d51eb88ee11f485b44d989b2109423251e983ea0a428f3c48108fa42e28f2c83905061cc22cac04b0b29478e0258261010547860808120a3bf095c1c645e98bd21cc28eec10102be04822cac241005211a22c8c5950b221f028edc48709a214728ecc78b0a3d475e026848b010547561d286e30441474e33d88350ff21f028e8c2b92399473e08083570241473601a80a89157262445551c984ba47228e5c3fd0822101c88b51c9809607bc12042e185c2471e025825f0485242e4c3890aa38b125404151c382fa47061f291b0a37f03fc09251a58a62189641b8625234946f603b85d6a3771db427551b98fee17242cd51b782ee05ec01551b5931e23aa28dc82f064e1fac1d991a1107d145628a807b0a35462e8c585f2a367117401551b190720a0c1e783bca35f20bc1ee875904f2210c8d6d1a1075d466e33987cd0e76466a8d5c32906d146a633c8694a34f0e6c1b2519f906e467a8d2c4a30bd5468e41b85370c62128c2f951a1932223b64c588eca33f14dc25186310bd5467619183aaa337080434451998c0a30ea8cbc4910df925764c5895ca32b0c9c1d85193865e09028c8c41f090a1f3c3e88440931b263c4c6518f8be21efc1df518d8be2462e29e853f00554626212846c8def184424d844d09891bd637a80810ded) (ReplayFast.packedGroup 6 0x4d9e33a87ef252d4d9619483baa6c70a3c1de53618d861aea9afc2892659469e3e991a6a6bb1cbc163535b864e0eb29accb79078e2fda9abc26104854d565bc83cb15a14d4e242843ea6a314bc2b1534f8fb20d929a6c45f00554d2e03b851ea6930ca41b2534787d6214a2bdc5230af54d1610d93438e861a729a0c0770bbd4cfe1f39334a67b09dc1d7533b8ace059424785dca6730a0c1dc533786521f0299ac28326594cce146828f24894cc604791cca65f083c161531f8fea4c7a996c3cd23f54cae1f192faa47f48fc2be53298d86111c35c531f8dc61ae435f87150ece48dc98f823ca64f1b0c2d38804a64b14c42af53238ece1ae2990c7450e614c7e0f78696a63b107c232531b8ec61fe424484970d714c663b187f90d821ae413186fea62f14bc2af40bf851602fc179531584c608f2989c1f704794c4621788fb00c915ee2d5857aa61f260c986c805261725244be530992e62642983c28905ed4c1613786f8a6071f143638806a60309bc37e52ff85e60bd4143824091a7234c43a52fd82be048297dc28907714be68fe8120a5ef21d44698304a4071ce490152f584360d8a441c86911054b6e44a886aa59b1f548d4430f861e0c3404146f789de1bda95ec5850bb94ace13686f8a4bf0c541898082a42b1f1c2d88804a42321d44698306a41b188c902c5370bd5480e2168684a3df16b440251d584f20eca8e7c26d0df9245e48b89250af5138e39184e2a33b107c23451958b5620128c5c82f242131be13391d4931f19e496d498b82ba48124c4c8372315261e01c91ee93071fb492f451b87b6146a37bc7530ded260641b92cc929b20e44a6497b83324aca4bcc833233925de0208c6e92e31d04901496d8e824af24b5c74f2429258e1ec920c92c3057c8e743af90660eba342c6730d091a8e33a86a2840b00c410242078062081a101c031040510c60198430885f00cc2174433806610ca052c02d014904c60208130825f01040974135808204d2099c041026504b6020812c823700bc08d40b5807e02d205cc03f017102de01f80b6817b00fc05e40bb807e02ea117c043045d08c60218230845b010c1164435806610d2104c031041108ce021823292af20cc8ca4451808a1142229c04508a5113e022844e88ab011422a4841905e2102352c6750d49250e4c5894290f7263c43d4949931e2522482c963120922de4b188b6915f258c45748d192c62342443c963110d243e4b1890e920725ec4ab48fd92f6240a45ac97b116922664bd889891c323f447048c191fa23024afc96d12bd25664b6896a928b260c4c048d993062362484c983128923ee47d8908925f23ec497491391f6244a49fc93f12b1234e49f88d2917324fc45c48b1927e22c2434c98910d124064c4890090cf261c433493b930e24ea47bc98711ed1e8e4bc87a290fb25dc3d1487b92e21e8a389c9610e25019643e806490eb21ec032487390ea0192435c87300c9003e435800e90d321a400748f591ea23f44cc8844926326444c589310bc90eae41983aa876720cc1d943ad90660eb21d8c8330761211641788448bcb20c42f246878ce61a1a344c6730d114b9e02692e6a5d3013497452cf8cfa4b3a939c27f24e549c631b9270a43b012c90e520784ba481a904c04b241102a607780a8a46f19e491b5201809a480290dc76d243548963ab9224a44f20dc91351ff906e47fa8fdc83923f5136602684d8a3db09748f651dd806e47722cac2630b29478601b91e0847b012c11e423f809608fa120c04b04810916025824488d30134234446d809a11b2233c04d08cd1196026846488d701342355189809a4622429c83510a5090e0258242843f00e410f51938096464a2f7c8370bdd17b641b85ec878320e41e045f3906e17ca2f5c8370bd517c641b85f0a4a720dc92940ad806a02b2055c035015507ee33f81fa885319f42144125806e0492091c0370245048601b8120819b011c06646c18cf61b028dfc037237d04f6024813c815f00d40574127806e049a34bc6790d2d1a6e33c869a8d7f19ec35f46bd8cf61af235dc67b0d751ae633d86b8843b00e410e422180720882111c039044510fe01d843e887b00ec21e44438076110a220c03b0881111601d8444877320e41dc43bb90720eea1dec83907790efe41c83be8d3319e434c469d8cf21a7234ac73f0d294ab63a092aca4c320dc930495b8096256a8f3c03b23cd464601d919090cf219c00752f3812e1cc2978c4690cfa109c3e04fed9d563dc40c58feca5df1ca4147828d0f8214e629c853b00554bb63948727013a48aa975d0f1221e0dcc80a52e9899e4b9e2128466a5cb011c02582f0a5c720c44198be4a5c31cec100829ca5bf20c44178cf4a5ab4b5496ec04d0b394b6e33f872904420b1296cc7e70fd2333296bd2d70c2a184c62b52d798da187466152d1a5a64b4296ac7f70b3a167c2138466a5a718543078c62a5a331b430d8cdaa59f12242478428a58b4b1460b85fd184d4b363e885310f814b2e0cd819f1d494b267ca8f25097e3e4a963cecf034a3e427a5d0ad1e9612fc85752c58c0e17fc64652c387360d827d0c8f511fa3e82960c6750eaa1fbc11586a4a4070c5c16548eb8296480a2e7c0370076173a438c87111d54afe46282d8a57b0c5c14182c4917f25b445f45cf8b9e158295dc18b1b55)) (q (ReplayFast.packedGroup 6 0x53fe04580cc9c17382c719824b1c35382e12c824f1c15536e24494daa9fb059c24485dea60b1e3c98254fb92be23c41d8543f8e6650faa7cc1430292368ca538d86994705740934c9d993a1b146514c13982a304c3638c10998b04bc66285b2a9ef040409254f5925616e2a53c155294d53ce44080b4a97f19e433f94be99ff33e467b86d319fd33e636386cb19f138ee71f8e3b096634faa78c01f015553be26a8466a9db1a0c6f154eb828604baa74c9051135539e02280411b3d53963d787bb0cf619f42d0859f09a2119aa71c4970df55356a7094d51bd9538632c86571cdd537e33c867f04d20882a6ec93f10e9536e33d867d0b0a11a2a6cc48d087d535e1b98d90a9ab19546f454bb806e52eaa69ce091b1a0cf472254d182be049a47dc06511f610d2a67c48d01e2147a7d0c3dd1f4225e2a66cdf50312066ca5e8dcd1b1a01a48f054cb8336067c69354c9a96e20b2a63cdfb0d0638eaa62d4c51a6206240cd8d2b291e349aa62c19f032606946d5948f1ae952f60c494bca98703c428b54c182f605dc91554bf84ce0882658c83b18b232c2192ce6b1cea15d46d24115822a0c941a154bd9b9a066c0cf8d8d1aa252ee08094b9811a48aaa5bc6790cf601fc03e86f8a96b1d2c3ef921ea6d71f5c9b5525989164962a59c8790b6552c638a871d05e552be23a841b0a9a114c2da890f125552b60fb8332a9570daca4e94a98e8646a29e7c15b279d529e07f8120a4b3098c92c54a5883e1102a51c6b70481164e2c985990f8152861308240a93f03fc0aa813ca93b07bc10e549b81de4732a4cc2d721e1525e110836b04d21aeaa4ac32f051a0ee2a49c6c1262a1ae2a48c69d04d246a257ec4f709e62bf2a47c16123c11a163e28684a1c33c4487082972241207620c8813103a1f02a46c049008e076aa45c17d246348c40be948b078148c63df9230a9171cbc146828f131152263f5921ea88351044be54878ffa4deaa42c0250441520e33d87fd271f14bc9c7548192fa20224c1c675130551fe3198852a61f1d3433a86cb261d48c62f984a9246151f629b859aa8f7118c3fe859aa56f1fa495b54798da62012a3bc6d3100d51d604683bca8e705f41dd5471a4d6266490f546f8c4647faa36c96f0d0d51ae4b78804a8d3201498586a2a8cf487c38583aa8a8b23644a29297068615144045465928a25a243dc32110f5518e248843ea8c31b8c416545f889a489430e899512321312a2ec74b0e6a13dc3b9545b84ee0eaaa2cc6c305f21dd2a1fc74b0fbe1b4ca1f921ea8af0b0c164831501555156253843ea8a71ecc1b15445a88a2652a28c6230b35513e19491ab06c6057c091544d8d261592a25c21b0e860b0a4a1c94312cd4ece9d98992a89314bc2ee46858da61a124b7c94312fd2306460896ea88f0b2c163820f050a00aaa22c9590ee9510e3d8882ca883263441e536b8e864daa9bdc83926f550fe9118772a333466467f543da58208ac4a888e106f94c4e37593130d8150ee28a851f01d613aa09bc025003e04dc9d05427a3fa509aa1cc2d7045950de19e8202a86b04f4a19c10b02121f02a18c08b01ca02aaa17c23b285b1d9c177542ba83a21aaa14c54d01f6046a9b6c6f926da1bfaa13c15d02455096350822ea8471d0c34b542182b209841d2541f86ea1a84118541d912a04b2a0dc02d01ba21aaa0cc6af0b1611a20ffc1ff0865505e3eb869ca82b244c44f54138a9a504620d842e96b301dc05544e982260cf42a6856506ce2d62271c4e309d140ce02280412065503e3b18852a81b1bf4a05c07d0bb9502607a851ea80f01dc2ee540581e21472a01c12d001a08b2a00c48b08d54ffe3d287b10ac54ff60b285dca7f7020403c851ca7f311dc43b53f78e361cbc16153f5872e10629f9c253006201040a2925ca7e309bc24b882b0dfd4fbe0a680fb0aea04c29f6c5dd0bae1f443fa87c0a7d719a428f53e989aa03329f3c68b087d4f9619683a4a7c71a4c22053e18d2610fa9efc10d0f814f760f98220a7b70d44090435f84d200948fe835f27b31a4411053d784ba08f29eac6930dfd4f4e013843ca7a3156409153cf8b1a04f29e6c10102454f2e41583a4a793023405553c786e607b411853c58f1614729e1c68f0aae110241fc98d236a20fa9e0c8330f32257c4788995107d1e663cc879f277f487c8d083aaa77b03c405553bb894618e42f951b38a724e842cd813b23654ee61328220a76f099c10f518f8076463a9dac5370b3d4ece4a28806a763184c30c8cd6a75f21ec4be53ad81aa034c84453ab811202da9d4c0e101ae3d129d3c02f006600c47d153a588fe39ca9d1ce691c2e1a8473b53a18a72167a9cfc7b30f7e167a8cec48523394e764a28992a73707b41014ccb855e087a659cccb196632f29ccc161024d4e5e07680aea72b039405753938eb221129c8c25524b94bbe3ac8b1ca51f4bbc1dc4bd7a51e02925e6cbd709de2f329c7c7d90f814e3603b8122a3171d648c5538b8eca1ff423186b8a713125c37f538784021f34343538586424a5a9c1c71107654e061e79338a6ff1f8494b537d84fe0bca9bdc32925de47ea9bcc3b50f814bd63eb92f4a6ef1ff43e053758fae46a29b9c7cf263d4dc6045802aa6df1dac9a3536d8fea1b02594c75916514d7e1f1935e8afb16ac2be536b84361a5a9b4d22d2581) (ReplayFast.packedGroup 6 0x9043fa825521a2388471191fd18de56344c34c6f844e0cb48d34591a946089c4008157202a018c02f8247002600940138e211c4620542458821105653f48fe911f21e23ecc12490d127c644642a685910dc631bcaaf83352852222c4498881125e49642da4591a23e055c031805f00b6007c00c8013004a009c7108e2308ce11a425d856b0a72167c2da87c109ba249c0868f5d11021642a7ec6b30481528e1d18226a4b3055c80a805b004e3884711856b0ae6565c23291210d5e12eca9987c11eba043c2c8d3ab20a5089e92c85911f66089caca4591848e00947108e2302be47f41d29573294643c2113d25929fa447c123801f0032004c01280271c42388c11385392b32164487882410d661ff489187c104aa0cb4868843d130d1646a7e911f044e15ac92c806300be016c12380271c42388c1278249224643449f191190a9a24a4323865b0ca24474890878b0b22476c03b93e4925324a40f05599848e122c22d9598844f055c80a805f00b6091c01395a503c222844518895111a089c03f8485074a446419a9428ab4b196c328911d2242121c2688464a4b353f488f805f00b6091c92c83a500fe057c0b18fb32106569cad2822782ae405407c8227224215cca754227804e119425d8157202a017c02d824701f20094a9984d11eba447432d812d03c2228444080bb059a089c11e90f0ab4f447c0ab901500be016c2b589772b4b2254450865703c149663d487a51c42388c1a487d721a2092412a90f124b2448aa7ec157202a017c02d824701f200640098167091253f404185db0c8e07a42b58cbba10653ac65d81e0ab47018c123841b089e114c217869f09de1bec24a911c83ff018c02f94290a9a07faad0d1192b3f12442205597891611a2348c167092e1a44a9cc91d0bb9504e890866121054a1621884b327923bca4c3c21d29520882348c1671056125c2ed41578212042c1238157221e0564a0983a5082a1a4240ec0190026123494246919c42388c1ff881c8a0303b4055415781fe3ecc08390530a02055cace450184b6448c1238025049a43c412086b32236009c12990d11c42388c35894332a721f649f1911908360cd434f823d06fe03fc08489870d5a3ecc031805f01f2140488f854d0236222c48584530ae244840e781cd26f91406013825321a2096c8918e211c46091c012824d21e2090435894332a721f649f191190fa61a441bf80ff0212261c14986b322363ecc0839053092e567400c801301061bfc5eb80e701e61dbc7798f5d223a12fc280541382b2565c891833501fe3ecc0839053048e006400994130306020c0f29082ab3b060c841559b81da4732acbc0ff1f66041c829825b2b2e443aaccd123049e563aacbc1832b2b1054841541380c6017c07c801f00f6122c24a84970922446c88e911f2232153408d888f120a504cac9c4b32b2302ac779558f848243c2ac6c41f090a10f2ac5c48f0bad18f63fd863d2a89562620a910eab0f14c42f8558591d22272ac1c08501a202da48ec91d0cbe4482ac0d4311eb955f6083813caaf3106c2bc844e923b24743369083033e062477993c920a524763369083123a0394abc491d819e19b484186470a823d74abe80f1223a13040cd8fb30ab2446423c84b109fe248448e88fd110210bc00580b6aaff03fc09e557d8cda55ee8419579833e3bcaabbc5310bd955d6249866b0bb955ce1268249221e0d5c86853f9808a4fe2ab8c0130032020aab7c1f3066555b6008801701050d668fe812286930d641a487c0aad711cc25e84feaad3124c0798516aacf108421f556592e6252c3534585892613442c28464aac704848fc91fcaac3011420d9310aabf0d24110555d84de1beaaadc41f233a1194aacc7650d75555e0878531030155561aa91dcaaa7023c0488730aaa3124c0ad85890bad24b62dc892d07294f8e24893e2aa9f0b5c05a549d84ba5272aa6c41b0d4211429e8c10127a1552e29785a497af00d407680828a0311e406b84b3010a2f5c28053eb89264faaaa4c4710836113c217954792022432aa2c76910a5550e2118442aa8318e42f5553f89b6137c398553d8aea04ba052c297014954ee24586b325cd4f5624893d4925324a42d955398d220daaa9bc87511d20e32a9ac8b904614e4601881470082120c9c8553389ba11928dec07b237954c612481ed040d54be29785bf0fa2159216fc09505be0332a96c48509ba4c728e2c0f5238954ae171823f00420332a94c089016925ee4bd8e8f030e3a6aa8bd517033a061c69555278e5219e433f950b015601e40778221058554962ba8da8871f053c1c755239cee194473c5521812648aaa5cd5032971542e394950aaa3f39846a28e391c22367412d802d01b24a2e0a7928aaa3b1d2c278945eaa37034c6b4550b85924ee41634e658ee237a264cc6cb193130f63628c3c9cc7398c73284791ce54aa6a8592a91c11546619f939aaa2f36dc0c28d42aa2b00e401a82c8aa1f1ca43de86790cfe1e9c16382c32976543aa89d25d1006239c1ca53b98cf219fc9dc551181c603546b4550f86ca0882a86c15501fe048a6fecdfd1afa0cdc6bb4dfd86720cf46fe550b84aa093c6fb4e63890211f4731528383da4a0aa84d5090332061c6b955099afa060c6db550781b203846a555058ee24842a81c01700ce02aaa80c357297d))) (q (q (ReplayFast.packedGroup 6 0x2ac0508ef29117041c829882b831e3eca410d053102b56747d946e58d5e114a348c691090e447407080d7210606ec7ae46af8d3e1a84ac7416381ba058a348c46509a254cc88e80d71eb9176e3b7851488ab1a8411940b7836206ec8298f5d01ae022425f93f9110a02da0b1c0d702c5055e249815687fb54e42ed438b912223a41ca41ff9f664a147d981ff0597069477942c185821c7416541ff803e14020b1d5811de5055e0b280f32ae104c60988113a82a114a031c025048e018c0ab90150226443c129825b21a2448c0b1848b092e124488d911f22320e2c7d983fd066a0e04110868103fd0e2e089910f04b6448c12990d1049a43c412380251c42388c1c541638226443c12d912304a6434412690f1048e00947108e2302c60e2e22a835e82c7044c887824d21e2091c0128163048107fe2a6841b27de53a42194163804e044c887825321a2096c891816327c644647d9824d21e2055c80a805f0d3e1acc88d81ff223e0ff42ba838b295d07fe0138113221e094c868825b2246058c9f19119049a43c4359911b0836009412381ff04421b8c358869f27b23ecc7108e230d22176c0b290830dca1f0408786ae8dcb0434357c18320a51a460ab901500c6017c07c856b044f114c489889f025d07fe0138113221e094c868825b2246058c9f191191f6609348788157202a018c02f80f9066a0cb41b291eb0fa61a7c359911b08360ff488f81ff0ad6114c486888d0a9e046a0ffc5db02ca4a120b1c11302c60cb49a741638032004c012801f248a3ecc089910f04b6448c12990d1049a43c4123822127b21a4c2b28241123a044c887825321a2096c891869322321a0400c8013004a007c9228541049a43c40318e211c461a7c35986b10dc6446c3e0841b021a10cc82988ff1216114c0c1856b27fa420a089c113224609548688025048e058c10e82210e86093c878823d04fe0b1c0ff801f24121f544c3843b16b255c407283ff26f9058e12380250226448c12790f10482095486880190026007c0ff92450a82018c02f80f91c42388c19a832d023a0d24a418fb30d6e046c88d888b111e24140b1911f02ce24749f6807b091e124c88c911d083610bc25a959082c722540ab901500be03e4a9e41138032004c012801f03fe491412380271c42388c0b18fb30226446c24594fd21e2092486882270fb20d2435788152832513437d4227904208849ec944c82c7057c08e86e523f20e92089c157202a091c11383351042447c2ba82471042044c00c8013004a007c0ff92450a82018c02f805b02c616463e8856282c7208488f83a502c6420c32b8928844f044c0ff854102ae405402f824701f2046c4458895044e44642c8953d223d164624880271c46059c4158691278620849f28369290608a634986fa844f03e402f81ff0a82046c447890502ae405403182471c46106c1fe8433223e1a040b3882b0d22125c41086fb27ca520a0ffc157202a017c02d824701f2009c113911b03fe0cd419682290b223ecc449836927c644641fe911f02ce20ac34884970ad6177cab8864703d232ea1fec41b00c6017c1fe94290a9a1a0444789050865224e2c88fb3045207fc19a82272236055c80a80270fa61f5cacf911907fa447c0b3849727e2218c2ef4591845207fc1968247004a3884711810506b655cc3e090f108ab1ac412043fd8aea018c02f94290a9a222c44788931216241449785b30b6a2004ad1422983fe089c88d8157202a091c01280272246164412a824f0f6243448788357048208f49048fb30d3e1fd43fe8229043e31bc88f83fd0e82115464343fd83fe0094891825521a2091c12790f1047a48241ab8fb30452087c13f82c707fa4a160cd9082990f110c88c4c6f84fe018c02f805b02ce176c2ea8493091e191c88e9119083631bc1638c8703c2420c1fec3fd24b350c49be4c879142242c22884bf2b0131be38d82bd1de631bc0cb908298df1984347c5eb258908a601282270b22091c891824f21e209043fe87f50d3e07fc19681570f620954868835702223ecc3d2911b202a018c02f805b003e1a0410d8229223246a420d873f08aa447c0b385db0baa124c03d8647223a47349428ef3120212cc451891f03c255aca09445580be15d4a57854d0db6321a114d12304aa43440ff821b06ae3ecc00f93d300f6473477981972b2907fe1138247004a009c34781ff2246095412790d121e208844c38241263e0e9403f843c83ff1a3c113911b02ae40540318247004a009c7108e231042447c2ba81ff0d02115412090f1049243449f1911908361b947d9854d086623fc485889508a608a49f746e582be47f440a83a488ab055c80a911b048e208488f857500c6017c02d80f90d3e4c7c37086e5074a01dc0b1908318de115425d925903c222849e5c8952a794966323865b0a3a4472637c913113e54f20ffc157202a091c01280271c42388c11090d1049243c4120869f0d6247f47d981ff2b4120860b393ca83ff106c031857508a62434446890103fd1a3e113911b02ae40540318247004a1e942c88821074a059c0af911f1f6615d49ec90d1049243c4120869f0fb61a043479119083615342299547086516461239123049e43c412092090d71089e1238025044e1644891825521a231bc3e787d3044131be1138247004a1644891824f21e2) (ReplayFast.packedGroup 6 0x1eca0342ed85ea1c9417648158cea1d2449b4135826a0822357c99910851a464c888ed26b516d619483cd234d161633e86790881115629b86330bd510d6188856887fb057409193cd020a17c21c8c605182d0e2e1e383ac859702348e64233826a079c104cc95040f181c61741ff84f2146a0abd2d71a1504d63028603182d046e3d887a9082a20b205bc5f1036217aa050c6352409018e09194830241018639f86968027004c80a80ff1115004e050807d0102388471180130ad601840a08145028e3ecc887911f016e0ff2030c013014202042b5807d00c2447c1fe8811026a443c009856b0142020403e8061223e0ff4400812900c603e47108e230236098c134881f25d643448fe8fb3067a0e44a0e88e28237004c2b580a1010201f4030911f07fa009c7108e232246046c087825d21a208cc82981ff0d0644648c8815683ff004c2b58061223e04d4891811b0142009c040810f04ba081c02e823320a64344234869f221e01f41fe880100f2018c00f8e211c461b744aa88ab03fe47f47d9833d0412062c14991cd1de5081e05080270102004c2b5811b021e0974868803108d21a7c891807d00c2447c1fe88010082018c7108e23040e414c05e919122321a0c23e94dd0db9081e01380a10102448c030911f040e11f488c843d0ab220aa103c0a1004e0204009856b0236043c12e90d1006211a434f84650976448c09a910f00fa018488f83fd1002010403180f91c42388c92e887510ee226c49f8885025a1b749d583710d063d7488b9119232206e48fe8814823704d488780130ad60284040807d00c2447c1fe880100c603e47108e23223615e4890820704ba434411981ff23fa3ecc32f833d0bae15041c5811a83ff004c2b580a1010201f4030911f07fa04a40ff42338142020403e83fd1c42388c40d80bc840f446c8918135025243c497586bf0d422eea0ffc7a90f561f4c3e881270221055e8fe882a826b004c2b580a1010201f4030911f10520ff2087c4652ab211a205ec10f27bd0186030905302023ecc16580a080c3004c2b991210aea446c01380a1010215ac23284d1223a11fca998f5d09761a44020812900c603e49d58885113221dc096803121a2099c12e92ea802707fc8418013026a443a009c013223e051c07c812f0026447c0a380bd1f6604040309052817b227c4978897111a028407c854b02360cf486882692246120c40185b480c3227405e88e90026447c0a3806103fe420c09480a100f2020403181571eba19bc0dc911706e20e4c40191d92245055e0b580b102c502f647488b90026447c0a381ff2106028403181bb037a3d7488b83710726200c891826304d243c486881ed2871004e0098f5d02ae443c0a281ff2106018433580a100fa020403180f9004e3884711812f113a226c45c88e9017a16140de911b222e0dc41c68393066a2004aba85df0c7e161c9fd878b224611dc10390f104ba43449f9833d01a23ecc779855b1315081e16b8454817b03e40ab910f028a02840ff9083025e226c443889d11d222e40098f5d0252020403180272242081c7d9843520a606bc88b8371071a0cf4868825d21e250e416b8009017a08cc25d84c30d3e119c88d4435825207fc841801302d6058a103c10102c7100c0ed401382ae443c0a281ff2106018433580a100fa020403180f9003e006400980251c42388c0d681b9037604bc8299117224222741b888e907262004aba85df0a7215040c78fb30ab2156c2f6911923fa178c3fd858b174a2eac88d86050c2a55220abc1ff210604d68e580a104c243c413390d103da09bc89180610102018c0138375026a227445c8231283e50e434f911b29de3d7209ac0f9026901860ff9083014203e488e815700c205040a281471f66443c88f826121e2058c8e583750269058e050826f2246099c868826121e201e4040801f004e227444b88b11202058c88c86832b2610d4a988541066a328a0b1c5590879055e01381631f66040c08286af0082028403c806301f2007c097889502ad058e01780410142018c07c8027112222bc0b189771102497444b911909022234891826304d209bc87890d1221e07b419e820702361a042a0959e9123226c4bb42cb859601e49e4488f83da08b2440c03308f24972411c18520a5207600c801302c2124c04141ff83fe040440bc18920a51b962448082814307fc08090530142062484146af88de1204239912322363884711847908fe4464372911e814307fc00c815d01422f5c3578ef28dcb4f0ca0c87c08d5f04040c99052844f33e48cc40a18dca447c244911b092e448c0ff80ff202a009435780a1028a562205bc817104647f2050c6e5223e122488d848f2232106c0198497224611bc050911d03fe03fc80a806301f202dc8908579044d1b9623780a1223a07fc07f9015008204048298063004a009c0a386e52236121488c8033103a15ac2b991210d2221ac44081bb037a3d7488b9529059a08f4044954f21e1207601980ff202a051c020806301f204bc44d816324b91b960ff80ff202a051c050911d01f24f2c07f9015028e11bc03d804100c6007c0abd41b2b2102860ff815d01fe405402080630032004c0ab80f3103a447c0419119028e11bc24a84870066448c88d857508361b9447f886b0a920282372c02512161b92050c01f085e)) (q (ReplayFast.packedGroup 6 0x585eac9949290f71f9443d56158ec61ae2222c48f08894d1e3fd876b268d584e3208852ac23190c9a253478c824d1aad2c03b00721a72a0bd5a5282d583e3fd859a8afb148c2be537f8cea4dfab06d5530159582e91996098e4e1f023cfc79f076148ce1959232ac0f224c3e056058ee245d29dac5c50fee4ed248fc901123d510e3d49442ac0705f41de56018d8610ac8d455ff8856261aafecacb0d8a2b3aafdc3ef2a7157e63d587b31059150e40285430d0957de025804d0d8122de39782c4845b08b445b889aab7b1d24ade55f5810208fa2a2c7e506421512af9c22b12d557c63a486cb0fc21a92218c92111fa10c2af7c6cb0fc2201a958c02700524ac2af6c28b050e00aaaf5c4a3249957a625484a7112600ac1078362abcf14dc3e055e58ffa4ba28cac7c7232956563e39594abc7025c25555e18eda128c39855df811a06028cac7e3232923064608776abbb02f40c055db8c4e53f2ab4c4f10ee5250e3a686d30e6610b4278868512861dcaab2c27f2ad2559490382c2a6c3231c4ac82d90eea08949b055d9976a575e361936aa9f70caca7d55d58ec61fe435d45458f8e1512ae1c48f0879152e2a595c2a9f70a04a7d55d38e361cbc16455cd807200d41605417a82e573434b457d8fc615f2ae8c48f0ce1573e99b936b2b9b124421e55cb8e6a1ccc61c479f8f3e257a9c2c7e5270957269ca81d6ab8f028c39e82a0ab8b0d841b282650fae087a8a5c4210955152e2a5854f2295570e7e085491f8d57060af93cc87a30a0c19483d1077d56fe24f85e4a4a31d34928554f8456553aadec6cb0ee956ee14483bcab731cbc1df55b79a3e56d668886c71a2d56ce3698d18ab630f04392872f10a61ec42f955af8fee167aad6d457011a0b22ad5c7330da61a144a18774ab3303bc0575597ab2e066cacc55a98e9e1dd2ad3c6e30fea1aeaad2c2130055208e4119082ab47108421e55a187de5462aced03b03223b22411c8231de55666acb818f20754b1e963819b033e3a72acbcf8103123e2aacac7e30b562022ac9c04d08c200aaac8c7230be5563e07882caab13199c2f555818d8a3472abac94912c955ce11d802aaad30b1ca1882ecaacb496416355618092011c0ec555fab1a46a42459550aab705f43139255a4aa1cbc2f74cd399e631fc30b8cd2aaa3524437e91a8aa9f1f843a486cb0d4a4c2c403554d8e6e0a82aa3d2372a831a5c8cb869caa7b1d0c15686970d3a12448e7523182fa189c91855398c5a032c0eb552b8d3a524410e524d8eda4932a94c28907de0f02a93c08d01594ede1949527020246ac9db8364aa4f0ca4a27821f00fa099c091836491bf08ac1bb82d9118e237aa29c7a528a54cbe140932ea8b31d9c17794590d75546614491faaa1f030c27152338f7e0cb491985f2aa1717b42f7853f29ff12a401554fd8a7a129c2f554fb841e07ea516c67b145a48aaa7cc6d329134ecca5a52bf84564afca4454f3906653eaa22c74b0e6652d43699444a9df1b1c96054e984fe1d0439854dd89161192a5cc7cd0da651c2a57c0210502515aa52c73b0f9a1b4ca38896f270d51d6056808f28e9528e369851387be51c49ce94b48a23144428954898d8a4b02a2dc323078a516a64cc6d3193151c61c287e5100d517e33a9564925b054c49653ed8cf64fb28d9c63f23654a3e41c928ea89b11c4ab0543d8e2e543a989c7b326254c3e3f6930ea5e3013497852f38fd64bca67cc48319f150e638b9526826f01c409b54378eae517aa06c497281950a63f7943c8f331c1c3cc498f8e2e263a975c32725d550963a59488990f120c64340a581b60292a0fc47d2a99506e242955aa833051ca9e541384925462a07c15129f1501e01a94b8a7e303a4a9553ef849e50929f3c253286d4c0e3f09302a5031fe494051cb82b6472a114c26904514f9624a93e68d57122c35553e382ca55d29f0c2672abd4f7e32e9550a7a305849e853d584d24f529ecc49127c14f5e3359568a7a7128caa0539b84924e6a342c7330d094f2e38b950a93071d4c4c14ccb84ca332a9d6c0d727594ea607193a892ef05044bb49639066258a4b0c03712c14f0e06a8305119753cc46553ab82ba4f329bac48529494d3e07294fea68b1fe4a0753378fae4d1298ec48526394ba624392e8a40f07bc9035201890a48028f6c03923d94c7e3b680cb05ed4bce1ed9471241d4bae13b83db0755224e19688928e031c0438293bea50b0e141bb52818c82503a93cc4970bbd48165df8bf707b22cba8f5c26b24f1476613686fea397163c09e435b82be049c1ad835890d711fc071886aa38b03c4057455d8faa1a6a114c491045115562aa855d0f814646040807f047a448e012813ca23701040a38876a23308749ba821ea1e3093c34181ed0409414e3e7869685bf03a406682df25e502e631f859c8017002c05c501585160bac9794e238e36139a67cc25b02a621da65dc7410f25321e0a988030b7131be07782ca97af1c9439784ea974b1dbc28c4b59a6321bd24c5c7150e4a0b0a4aac8d1114d24be3fb85a4925303c448ed5530155241613691c4915f026c04c8730913f03d4136878f0639225e079851e8d571aac2698466912b02349de4893865600aa448c029043d22360f793d691170c9c1be92810755221e41c93369057121c233481f8ac2157c3ec91e085eb) (q (ReplayFast.packedGroup 6 0x1d2c3ab886318f55b0e5ab83d3156517b63f296b307b60c9c2f656c184fe1d8418582ee8bdb14c41e186270bda05ac1d6926b1332218ca0b4709a4d62664479886d0a4e186442287090bc957be1e183d32bdd5afe2cf87fd24015996935899911de149c30c9665252d5af61f482eead7705bc5b356b98a5e16ec2ce859f0f4a1ff4b5bd2010ac95ace29283c32d6632544318ca90e964bcc13b83d315695ad62788c48ad6714945ad96a38f925a8ab58c6cb1305598629884a32cc15abe0b596ad8c4e55da981c8b9116208bc9818204ad570fa4b3856a387861f941ed83270f46589c4a288dd11b214941c29471068620241bc80fb0282120c2b78cc4aae7118c2d25417a96a487c3ab8c7a944f128c8cf94172cc125fe1ed87e51002487c923923b0eae1b9c96b8c77144e289418883e92ae5149629285458c06081a292c3c30f8e0f6c3f2832712fe218c2a283d30a4a5a665608ced199309dc664454592fe0f0c3e383db0fca0c9c292854516cd59365b38ac12c9a33b2af7c3db26b64bac0b78ac0abb71d5c30e88448dcf1d6437355cf838216924bfc7c707860f6c3f2832710c61e8c2a2852312fe333c5b0874b07a64bcca0bc277157525fe3f283c3064e0f6c380886312fe0f4ca0b8c4115a209dc9e096a6a82f0f6ca5a899111da4d6c0b5946e92ff0f0c2a2897e99931d2c9794799a8620bc2383c07900ee0e92158c7fd08b6166a152c2a505621cc2373c7571615150e3ae86bc868b1b9c3fe875d08b61ae20bfc17f0a824b120bfc17f07b6081c43183450a861c1ca5a8993128a1e64aca838512ff181c5a547998f322d82383c3db064e20bc3f287c716f2333c1c285232b2a25fc4be8973131a1c1c90f4543840e05fc1a283db064e20bc3f287c70a825a8c3a58543296a264c4c888ed2cfe332429187a3252e1c3cb4c4cc999922aecaed95ce93a7074c0ea83e9269d0d161ed832710c6505caf78543296a264c4c888ed2cfe188c29b946f241a53f40b5871b0e5e4d6cb5495152b5a0d144e98b71042246dab54c3c71539505e1ed83270a825a8c3a58543296a2644476862328de4834a7e816b0e3612a428d896304ee079c0bb941707d22c94ae78a98a82f5584a0b8b252cfa2b22b53d19f18f55a8e43196a2ad2b0c24b3e827f08321c54177837f2d295a961f4967cabdf1e645bc41ff8eb207faac6cf9103423f320bfc17f0bfa2f92a5cc72d05e5168e1f4953882ff5a84103817f07ca168a1a2c94511ba23643f287c70a820e141908119297251c4af7880906f20d1436185a7025207f42cf859d0f4a1ff4ac6869b1a1d168e0be85a30e5e0ef20bfc3e502fa189c0f3956102fe522c0ea807102795a8e3038c4088c314dc41b87fd26ee11842cd56a18c0e2f42b3ac0772ce95a7e1e5827505fa571aa0bc7d7282d5a7613c83c901460bf41d588712a994dde33d9376ad371d6413c93bf2d33065428d5697864e0ecab14c7c72c515a561128376a4cf1dac9335693a8620b0229fc7250a7d5a4603b831cad1f0ca41b48101289d571620995c482ff0cc40bf83baad1b1d2c3ab8c6aad17012402381d0ad130f7cb155687ac3e20f2b42c3092ccd5a0e1c2954eac9b5934a5a5681aa1a1672230c32b246611848db53778a6e4dda3ccc3c70a8b0e141ed83270fbe20ccb1387990a8959fe1e492eaacfb0c24ab2566187b60c9c2f585f10c1205acb3088408a87150ca5a567b84ee4bcab3cc22b11de23741bb567793262112b3ac13903c6588ab38c63f019659c2994c49b0ee64ca4262567380f2030497f56718eda4e2c2318bd709c60bcc24a8311281155ce3b086350a6e59bc23085eb23fe1cbc25481772ae60bbab37c7fd0c6a14dc2d2859b0d7204e493c566d8d96258c94992c0a90321eca405285844a4a12b35c2792c9559a68e482eeaccf09fca2556658e0e2112a35c6d328d61a12b31d4f7024a0cc41dd5661a3420eca462c8c505b5597e1318242acbb08acaf8565b8fbe495ab2cc74b256d595e45781808f3f0f2413b87370f3d4aae39982fd270e4aac9704501811a1402b2ac16b0be54efe1ee875904f24efa2a1c6d30ce61f7c41787c7132a264c49189450a864a5ab29c0cb0eda4934b28c72f05e5593ea3f872308a959364c888ed28b5592e3ad849b126d592606581d8ac8f1c9416356458e7e46a2a7fd4fd29fe17aa993d38b264e51eab21c741058d59063a886a6ac7f09e41d84cf78da633da9f8c25f27e157863d3867923da0d8a5a8cc2f18da13c46824b4996a22d225b5c27f2bc12d465b584f116a158f60569527012217c2b1dc17d2b4958e63fd87c08bdf128c31c85eeab4b18d48ff5417ab4a505a1a6c34d0f8156e60be95b90b4558de29b86330be558d631a8537106e167c0e0960b244d58ce01c803706d14f063ab849b278158c63b5947f8ff651fab17c0cb05d9149629287a2ac5b08ac35347a3905e1e8ab15c759243d14f6930853d0be1587e3ac961eac531b4c34285491009589e47796268f471e643d1929724d6589e4c994668f331c3c3cc562581620b6ab11c1d903aa588604980ccac3f1d5c58254e98ec253a2af6c979163d56c631d83f102fa56c2921c6e10f2514fe3fd8641248514f629e853f2bda1cc2897c659225d58760e8885103a54b6e96d812eac37190caa255dd915e5772b0cc1a31d75) (ReplayFast.packedGroup 6 0xecc0ca920e90d709dcb3048678e961dca382c7351559118631a8460822b0c9c3f281150e0a5a6c58047058c0a05fa08ac17f022a5a943a088011076191c43245ed8bf22c622b7c5f916cd14ae92396890c1e2c62294c75d2485086e0b3841882ff20ec400821b0ede05fc432452186120fa420c44b9828e33121c5c7732c0212e21a1c8b9045d05fe294834302fe086c1ed81150fca0c9c0b781ff296a2644476838b0a561f644ca8923132620cc29085ff18725a14580452dad6631d2295c5ff169514a61a1821b07b652d44c888ed2cfe17b220ec7352ad10d0e296817f04360d0c3ec83db296a264c4ca8923022a1f941938833083a05acb56852916325a142908ce28a5306549df441d8a5a086c0bf83430a820f6ca5a899111da264c4a28995124604543f28327106607fc1d9870f04fa09ec2958a5514a22c64b428ce30f8a5114a7c943f0d0a51e494b80e307120e1c20e847b296621ac29488668a570c9c1ed94b5132223b41d9870504e607fc3ec8993128a23744ca8959124604543f28531234a5b142958b251616512c58082f924a114b60bf821b07b652d44c888ed064e59fc56096af1a220eb40f3862707d255dca9396c286870f6ca5a899111da59fc29687c907b652d44c988dd064e1f941c2837706f22514a3886db1326251440488d9078e4efc1a087a306864c0c2b789988a5b14b41ed94b5132223b44ca8959122a1d2c08a832716ce5b4cb5781ff07662b7413987050e220c249688b710faa1d0c16182c70422085c04f8b4b09e21dcc25c86c32bfd4b46a1f84f1169514b61ed94b5132223b4b3f876f2d525934b57935a871705bc1c5417fa5a2086c08a83a702fe0f6ca5a8993022a1f9429687e5064e5a6a9c1c19503fd14b62968b0ea5a3086c08a83a702fe0f6ca5a899111da59fc55a4b6b8ac6159c2e6843e8a4b4e0c2f2421bada2149410d8d0494cf19cc39c96ce8437086c531cced0daf17fc620421b8fca0f6c8d29417132223b4b3f8ad11326045410d852d91ba0f6c193852b83ce0fa4b4a421b8fca0f6c8d29417132223b4b3f8ad1132a248c08a8327074e2cbc9df862704364d62292c54116d6218c2f081150fca0c9c0b781ff163e0c442958cfb0e7e14b4562966704fe4b445b682c3248e0e143e483c70a4914b60b781ff163e0f6c13b967f0a361c24ab2452b82de07fc58f831114ce298c2f0811507b61f9419388330ce61f14b328ac50e8209fc16181fd25a2491c4ca89931322248c94b88ed0a5a14ac1d9870504fa09ec2ff86d6a5a35acc968566582de07fc58f83db064e20cc13b967f0a365994ab2c7510eae330c68096ab18d92dae3f283db2d32218c66d8ac50e822dac4c988d9132a253c18b8115064e559467d96d7163e09fcb3382c316da07f41c287c9078e0d02b6bc327277e0f1c5b6936b0d861b849608d00aacb1f94b4c886319b62b14298811507b6336c3a08b6b0ce6265418b8c2f0e725b5c58f83e92ac95b5e0ff96cf02d6126c9dd8c6c96d720dc90f923b2d121d5c6808b1f16d631b2b6ac43f0acd5a663f2886319b60f24b4c56d396ce46945ab56d1822a0e9c0bf96d096d719ec5b556d1992a218c6544521928a1482b67c8330eb209e44af45218ce61f1429096c4ad9b18fca3d56cb8f9251c2b64c20f295d5b1634294790856169c2af56c3835206847674c119922181460854798f8a51e2af7c4f309ee3012975c4f7168d4a1624785669a230c9c1d9896304ee2a62542c4a509cd1b5e43386870d1223fc36b842e84371f642988a83150a17acabb871b0e5e12a40b59457076607f4107821b0e0a53fc68881010f8a1a2446bc42b0acd17b62ff8aac8a4b07f446b4115878617b41ed92eb022a1494b62860f2bde491a08ac3c307b60c9c3f285ed2c4e251446e88d9277e04524ccc89d12ed149694292eb07860f6c19387e50bda589c4a288dd11b24efc292899907a65acc56e8115870a1f24a388343022a0d041bc83771012093c0a085ad2606227409756b381960fa418496718eda4df24ccc64707b60c9c55a8a990a620fa49dd816b075a49ac4cc92472476184c566967115754c0e0f69302a50b4bac1e183db064e1f94b1388dd2d665b243a587570dce31ecb6183e9250a5b02b64d6b307a60f0c1ed83270fca17b4b1388d9243e2644476935b2d8e0e143e4818f06855b1e3028b4aad77181458056b3a5d617b4b30c60515594bae1e185ed0fca0c9c9df864704ee4bac979926b0ea21d5c4cc92470c26183cb51966119722c64b558ce8acc314942f683c30fca09dc97987510eae4bac9358999248e5a8c30987470c8e2004b30966f994a3224231966ead47181460645ed8fca5accb5185ed16da0f0c19393bf163e0f4c562827725d64bcc93587510eae26646808c6d248e5a6466d861907d259c4661569984ee4bcc3ab966118d917b6b5985ed234a5a8cb4c96c502de5aea2d1c1e70b455aeeb5183c32d6617b48d296992d8a1f9419383db075a49ac3848999296a491c91d86092d7614bc2dd947b16ea0f4c56656c596ce0f4c560569987864bac9358999248e182413b92f30ea21d2cb5985ed234a5a6430c96bb0a5e16eca3d88631a2d5aee4318ccead330f0c14988632d3117b63f296a30bda5b141e183db2d861d5c90f95ef932223b49ad95ef2d755b161e1827725e6))))) (q (q (q (ReplayFast.packedGroup 6 0x25944a14c9f87da55123ecc7e3089a1d4c3e944ad895a1f6442e8134993b1f8c8f749438e9a55a2256c7d9095a250c657475d8eba524a5e9c8332cd5250e2569465193e2f4c2568d2127661ea462286011286081c3128c80989307c41484bd390c6081c25692d2918b18ac3d487a50b8e04e42cf457b8fc615ea2fdcbff2aca2f1a2a2c76508c6289c0df84ea895b2f4c3d585fb2dde23149d98c9f095a15145e88bd912863272256cbd3118a12b49d981151892081c30a8b9698932f4c9d98115118a327c5cb8b8f1286312264ec86317ed31264318bbe97bb5ad45fa4bd38f524f4c2fd47d7972604545e947d38d8e51a22fdd3b30fae1f4c08a85fb171d1f5e9d996e70fa71f4c3eb8be526be2c622fdc5fb11891f5e2fe88c48fa712b43e98bdd0fae0f5c5f2861b0c322f645f08b850eb24ecc3ef8c9f243e26544c9894f128a53bc9938bf48faf1f5c5eec7d3118a12b4103860f17c91f5e3e98863118a32745fb47d3918a12b41f287d30c32184c1038c9d0fad28ce4c692408faf218c67647d38fa62ea43e987d9095a18243d583e5079a0eec0ba949502f24cb43928545266a079cab08a3318924ecc3ef8c9f0f860f7c43195c508320dfca7c8cec8fa7151443187d9095a0f341f287ab292a4cd499683bb02ea05e4392854503ce1824ab08a3318920b34ae293f5083208f41bf84ad0c3623149d987df193e1f5c3e987c30bf62e3c1ef924129f2264c63d8bdd128a4c9a624c7a90f4a543409185c70b3d2f7668b8bbf2b6a1bd45ebc22b221528ce9d98c9f197228cc5d18ccd2cb64902519c4ad0c360b343d2949314864d3462b48c597ba4ecc3ec87ab173a04545ef88c52dde3232462c7d927662e7408a8bdf079a2c3c1ef8759146628c42568609193e1eac3d2861b0c32312464483e51a264cb4a4a817502f209cc39296170056329422e88c501622f5a5eed3b30fb24d7cb7a4b9b97ba04545cd55698da655a2151c2a301b60a72b78cbe52dcf04545d456b5822a2eeab2dd22d29dd12b625688630a8b15149d987d90f565b9cb7796f4ac532f6408a8b96a40716c410344adade24ecc3d596ef095a299e5fb8685822a2efa256c7ab2dde4ecc64f87d92cb61ccc3a586d3132a248c4ac86850ee613b49018c1717be5ad42568a672bd62c3a901d3b32cb626544918c9f0da61eacb77962924065be608a8b8ead6b5ad460b450382a20384281562997ee58a4b2d54518f521e94a2853278c524c9ab7bc3c915415bd65ef96f3822a2e72b78c7d925894e763ef965b273a51e257bc27712ad2bb657683db15ed454e8a990deaddf0f34a3956ed8d8a260a9d9c7d30fb24ecc65656eb81ea1462b74c3ff06c15b9e3ec92a2a64f1f0c3d49326ab57128c2f9547387ca51ca1f3c3e7265a1c944294d13879a0eea64fc7d70fb2327c2a287d70fa6344c3ec8c9f2b561f5c53a8a730fb2327c1f292310bfa338aad5cbb52aca2fc264ed5ab193a55943038b8eac5326544c98923128a58a264ed5ab10ba1f5c3d596a1079a4cac99a8c9d0c0e5ba264ed6e7166e2f1c56c87330e9e1f9417e8c9cadd35ba43a587df155a1cdc61c8c9d8da63272b74caad05fa2c02ad5c7d32767181c6214ca78fbe4eccb2d4ca18e9a1d3c5864c9d8eea56ac4b48549128a51e264dcc9b194e1b1c6504c9999323272b73c85d1a295b9636586c51a2558a63ef9628adc71da427056e189c25b7e24484688c6f128c31b85eaadbb1fdc4165643862e590a48dc8e112354c0e2519302adb7184c3f49256adb31f7c41e56d78faa1a5ab69c3ed0c795b460b280830912124c27156cf8a5e16fc2cf56af804200940c05403819618fc25191b708ba46ea16ec25f03ea0b7411e52838fe6214a124c249250522d644c88b528055aae1598c6ead53123c01d804701d247aab52d5770ce25a6e0ae91e0ad333b2c0d28f8cad2b193c89d56898efa554ab42c53127a51e663cc82c6acf32564478400189720004a59495f893a257aaf0c7bd2bc104de03481368a531cfc294566f87a65a12aedc7e92bb54dde41b9376ac831f9cb2053b58c464ed2901c7cb240557ae31c95eaa70f1cec9c353e183e64f82b33d1d70106011c271542b808650aa274c37f09d159965898b2b089a2c2ab30d62301d20762965d2cb1f32069476c5293998a4a4cb2e564d864e59e4662514b812e452ab0ac4930a2d58063fc9614abff24cc49c929724d61c3c1d85573878a2b62ab2c1152aca21742a255658c0e3112a38c5fd197151962fe8cf4a87f07d4122541787da4d12370c6e10d314ebe03b8516a68301ec9a0530baa4e02b42549226a607032c8dd52d38c023112968c95924a14abe369947928ca49463a684f30ee5491e3a48772a4870f6456f48c584562314a77523b92d21dca90ac3ed250134469859214998b0c9c9574c758ce64ebca3c4a5584f20eaa528c73524a1289e3fe957293330a0411e486b883e10fa292c8ed246a1492295c7d5295105fe9b58cfa822b0f6c3f2817f0c8e04544359247247614ac30792d30c2633a4b558cb892ff1d7c272411582fe1f9408a886b2d125aea3a3c4f30eed045608a83db10d648ec3f2921f0eae05fc92386130c8e26643a38801144e25fc8cf966f0c023082513c531144e5a8a4ccd23b296a505c68b96ab199d21ae08a817f10d60c9c4c888ed07b6) (ReplayFast.packedGroup 6 0x383c1f482449bfb1bec71b83350cf219fc1b98d9b29be560403e8155044237f2a6fc3350df638dc33c867b0cfe19f407f8dfd29be088472a80810d42393409d8468ab0307040da8dd902425422598c04900962cc23ccc799165a1ef459b932b2ae72df4a6bc3c717fd4b063de89cb26562a6c1e58ade93972ffcab98b7c8f332cb437d87bd0f4e0d8c4e5867b0f4e1bec3de836323921e64b9392c10792386c54d52c18df61ef49d9872925822becb9283bea5831e9c37d87bd06c65c9c33d91c91c3538ce6ca8da90d42367a70dc71f0e525af23ccc67b0f4e1bec3de836323921e6459b49cb8cf6472438f87290cf219fc03580471396087c18482f09a37535c6e84bb7840237ea596cb2d0cf619fc166824515e208ac70883e517fd2cc66cd83731c1d2cb65788b2d04f20c9c33d867f059a091411592c11c22252c20183f911da3744707818707652cb6596885f2b012cb633c8af11a461b1c68a4af18cf6347237dd73107fe2edc68d86fb07b22bc470846fb8df61c7c20987292e620ffc17786790cf62cc45968b2710be1b1c59a4d1b8df61ef4204872907fe0ee433c867b17e62fd45fcc6c7177b1b145fe885f17f12bc633d8af1176e08ac68e4bb78df619e433d8bb7177a1b1c3628bc510be2f024e4c3d913912bc637d871f08261ca4b9883ff05de19e433d8b31165a2c9c42f86c71a3527265fa822b15f51bee3de84090e520ffc1dc871f08265cc417784150df619ec70d8e551c6637d473089ed059e2bec57889c907520dd46e68da9020e48ac046972a8bf717ec6575581ab023482598c6790cf62cb459886c5164d346e68d8bc504562cd23ccc71f0e521c5c1848798ae6f529c6d4573599fa1b146835733ae6637929d2d3a50906120473753a5a74a39dab99cdd10d4237d2b98c67b0cfe5282b97c67b0cfa11a43188466ae5b325c3018cae94ff5c94a9449ed93da29fc11589caab0319e433d9580ae5706746a85729a9da37d2b92c17502f248aa37dc8270df5490e9218b44a60b07241df4d118cf219ec24a93048df719ec33f826f04821c7c39486790dea1becb9284970826218c1ff82ef2e52344464b57298f761e9c2af4d118cf219ec68a8d1d178e348c59b8d11195d5c7e56c83c917fd2b3e24b8ace9ae75c7c0cb81851ae52b3e13695c4959719e433d8acf15955c9e33c867f2e155c9633c867b04de124437d57239a62374c14b8dce86a7087c1a982c6ae4336bc6d982971a555c7e95d8d74ae3b125cae2571b80f601e4ae257199c3e37ec14b8d3e9aff37fc71c833d1afd5c5e12b80df060d5c5632c8e66ae1f19ec33e858d08d1394672888031c6d2b5e2ac970e959f2b5c3638acea9db53b46e744dd89ba4802ac0d5811a292dde33c867b16ed5c4e3f686a496ef2dcc3628b7698f31d243a68c78ae2319e433d807b00f21be2afec6790cf657f2b87c48f0b0933963058ce4ae1b03fc97642ad8cf219fc156970b84ca087a732cdf51cca374aa90c1072a414c363f087c50d8e4c3435257099ade398416b8e1aac67124c28e52ab84ea4aaa9bdc4ad2c664dea64bc207192d5c1e315859ca4f7124c93d5641a4c648b4b204e238e2a388ab82c3cb13a15c0e37b86ed13055c063fd8537241d5bfe24d9436adb31d5cb6c56fd8ec61fe4afb56fb8912124c27056ef8ebe128c31c84e0aa1753f48db950aad4b12249e7858d004e1192776ceed1e02098411e4ff19fe240f40da9058ab630ca4b774cb5996a184c30c8cd8996b33043078cb4899f494c393872f0e3616ecabb8537099d52be3a18211295d51fe1c28efaa41f012402685a4899f133c2b185610faa483aa28cbf702fa182492a83e517ed4cf629893ba899f16ec41b94a723c25a942ce8077099d483e2dd946f0a6e559c03f848523c251442b151f78c9e42ba652c17d2b621ecc3df8ca49a2702ac05787412aa5133e24391f70a32133c39848d98696520a372c04d0dc91a2638384188a8b0ca468944518c8e12ec30884ef0a2a46021a0d6370e4651fa151c5370946151214ec3c9267901964c888ed132623644ca88bf12461cec13b8323078a1f341009387241e0a741a082a3068e1a2423e825911d5002e032887712262214005845092eb1d544ba47098fd21c22385c1971e11149630c85270e1214941d989910e162112adfc5272b7d230639a874f05fa2304ae356f5890e11a2b35c2f905d9484e3f69212ac0f12b441b87270952581ab04c8372c1217cab05c4ad106e14dc31987fb2c1658da3d1c5230fd21e8ab26c7ef2c99596e33d87fd08c61d9451387c10d8250cca5655e785fa2942ae2c67b0cf21beaadac3db2849519e3f59466a9bb1b0435d842529b954ae21c87d5043a54ac2ae871b0e7e1bf4245842892eb0f64662822b12ea0b62934c27f24d15646256888d047a09841b1556984d2087aa7cc32f051a0f02a77c4390acd484e3a99212a90f129c21452698ed649a247ac08d00551e8641b95e68f371e843cd83dd11ea4752a34d6410dda1332a32c1d5012607629d9c4ad007200dc1b3534d895a0ca4b19948698cb3164632435b895a0d8c1ad8368a64f194c8b552d390b633b2688c7e50d8e3444a77420384062e8a8f7cbbf2aca2fda101d56517c100161288301119e22b443b8005040509260218248994b56444294bd38d8e260a4a1c67317a6)) (q (ReplayFast.packedGroup 6 0xc946d185710ae6367a6d1ce690af2368a5caca1d159602c4076871f0e4e37cc6a384e71bd2130433d92011aea351c6f48df30e4e1eec2f581a50c9634c45ca95d123cd23d602488f4972b1ebc3dd8b951442169447ac10711e9287607686790cfa53640d88a1c9bc7123c2b14a1d81da19e433e8a1d1b7b123c21f4d81904a1bd250ecacb016203b438f87270f7619e43d38a1d09ca158c9ba4a1d9bd237b45658a1d01da1ebc3dd86790cf61e9c9008de5097e360447a81070b4236442ba8c4f18a236f46fa97330d8e3154b98882c9b7b1eec33c867d0f4e158cacf4d81959633e66ba81a51a612b2e05880ed0f5e1c7c39386790cfa1e9c56b8acb1a8e33e40d88ded1bd22874a5d8d31087e06a425a8491090a37646fa84e51bca555425f8dd7105a200c6054a1d9bd237b4058871f0e4e01240268df71b22139450e8de499f3351c0808ad7007e02c438f87270cf219ec33e8e751ce2139c32a847f01ae480473584bf087e501c2488d4f1cf200b425a81a909fe394c490955519f2390a6a3c6790cfa53622c2c58500fe048a565c0ed0cf219f4a6c8aca972b18243d7871f0cf619fc6588c6905c2214c9b781af160a09145ca822b1ba12b2e304872701da02c438f867b09ce480468d8aca98b7300c2ff8c5a9a3713042618e669597182439387bb0bd60ff663185ff181903b66a380ed07fa19b46f143fd87fa346c6de43fd87fa06246f143fd81da19b46a340ed8f4e1eec2af80ed1bc6346c3d387bb0abe03b45658de281db1c9c0768d8107fa4b126fbc7af0f76012402685a09b3b011c9b84d7f8f2250226a3cafb0e4e1eec2f88d1b016e378a68dc0ed1b02067c08094071a8d33fe9c894f497f30b4c9e14bf382c2124c2ee4bbd8cf219ec67f4bb781fe48aa57dcafb16ef17e45b9c5ff185d2cc62fc8d08965b0cd4a534b278f161bd257dccdb15e318146134acb831236f253ec04715e127b633d867d2de903b653e8acb1a8e03b44f64acb832e378c0d18aca91eb19fc33e803511e92b7e12f82e312b52b4e03e821e9597103c7254a7d8336378a4f6c18f034a36f49e48d46839f073c2cd49d78f7a1e9c15683652771272e15c93949393022c054479985ee275417946fb9c8a382419b8e548d93034c06f8d6087071b1c3628d1e85c319ec33f879913960b8437d89c904821b24039838316591bee3cc82cd15a62b2c1e192c085c3272c3cc8ad315962f1c17083d70df61c7c39487bd044a0dd41b782f7166236640df83c093971e645698acb178e0b841eb86fb0e3e1ca41d389cb13ae08941b782ef081a38da4ebcacb15a60e9c37d82e1178e272c4e489d50e3e1e6439483d705e60f541eb84191c6e06cc1b88d9a93931e6417083d70e3e1ca45db82ee8f3319fc565867915a6088c5e382e10cf609144e48df713ae0e9c1ec87992485272633f8acb0cf22b4c1118bc705c21bec1b78dfb15be19ec4f68bc705c20f5c39487bd139208ac1e08a7d2e49275e33d867f048a2b2c33c8ad304462f1c17083d70df61ca43de8e0d1bee0dc46ca804915f60f04a5397251af20cf44eb4afba4862c9c1008aa895a70b841eb87bd27022dcc5bb8ad315f52ede2068e0e96ef0b845e38b7307b22cda593cbf307b22c9a5b9c2e107ae2b2c5bb4b2d85c20f5c5658b2d178e1bec33c867b168a2fd45f98bf916e52dde596871f0e521c5c184925905892b7e3cc8ade965b1c7c394867b23924ee41774acb95960b841eb8729265a2cdc569cbc705c20f645ff4acb85c20f5c37d871f0e521ef433d87a7165a4b9417782f323921b241b1836707a62bc49ca840f15a6217c5bb8bb715952b4e5bb8ad3176f5c8c0c4972095a757f45694b779b9a35440c28df4965b0b841eb86fb061210345964b739c8a534c1b8973696632aa433c8bf30df619fc1118bb716892cb638f87290f7a1e9caf083632e4e0bba1c0c6790cf6218443186f485c32f1c170840d0701275633d867f04be09021c1c3830096275253fcd1b1bad275638f872907de49f41c1c7bd14fd0e061c089d505c22cb437d871f0e5219ec33f867d07d2386c71c82f31c4a0e0c12091c9019602046ff8467081e00c472b8ddf08ee053c06f800505264e5433d83e91c3638946a291c9052e37fa1c0c2e107f22cc40b5838113aa1bec39487bd0cf219ec71c838307820e145fa8bbd17e52cc6394871f13aa4b9437d867b07d20bbc1798dbb239235fc578c0370cfe19f4049810100550e064ea82e107020fe41c1c71f0e520bbc3648e6087030e9c170833507aa0a4c4ea8b2d0df61c7c394867b0cfe19f41fc840f1c720bbc7128ddf07020e0c12091c901be020403e8d7f1bfe0c04a5381210062233c6ce80f911324fe40978e570ad611a24eacb2d166d1e66593820115351b2633d867f04c60902170cb2d15e21e6472386fb1c6e2cc439487bd05c20efc36492b92e491b2637d86c90f7a4cac56f46c98f7a1ca41df8e3716624eccb9242e18df638dc59887af0e3e1eec39487bd0cf61e9c1708d9b13aa0d8c8e481c10396073c6db96090d920bc457d816f163527566fe83e915bd1b263de86790cfe1e9c9d9836306ca332cb8642e19bfa1bec71b87bd0cf219ec33f87a700820dcc0a28e0f0482091417482e12392091c1318d651c420d8c72a80d513aa2dcc5bb86c925ed37f633d867f1bfa) (ReplayFast.packedGroup 6 0x2c9e07c8e111c260dc4a0c8e0d1c2e09ac40e4ad78cfe19e4665803500b6033c1ba83731bfe38e40f6826b1a22057c11780831cc2121c3508e56845b08b4096444f9136243c22746c9992250c43644a1d833606246bd94bb1b650d4e123825904b609541a98e1e81db19e433d878b1b01039e0768dbd01cd24b63c8851c9257275469b43538e5219e438b867f1bf20d4ca5f45b9ae62382a221c6790cf62c9a073c0ed1a8e039a159c26f231d039e15980e70886067c6a6444381ce321c07080ed0cf219f4159843f090a1244237807f0886150450e85b9033e06240d08d491a56350c02291e106ba324a2dcc0e7190e03b433c867d056610fc242849108de020403f806d0886150450e803b297a16e412d8255033e34d4a808d3e8b7315ac49594e10cf219fc2dc802d15ae54041108d3f066a200c496492baafe539a2dcc15101c2538492e892b0b72316ca8b84091c6d316e53e8c5b19ff067c6a44c5ba9c207742ba857118b6070c0cf8d2898b71c9c38f84e50f7617ac3388d6d1b46316a643c2b301ce312e0cf8d4a8567039c0768d47056650c426e42b381da0acc50e4bb7833636125cac19b1b0d0ace1598879aa0652ea159cd7d01da351c6f182b32a0221e409394a70a82039ca0793a529c20774076803b299a062433d8dc51b5e363c0188255008252cc2b58575233a36fa43cc2b301ce0d540c48e448b0b01245db42b399fe378c0768d470e3e1ef433c87170cfe1e9c2c2879319960d8c15995988b0b039c0c48cff01ce312c3d78de30f4e20b40768d47274a53846e68dc51b8236d45ca81a104b6347c6db877106ba36cc6d780a90062007c04585851aae150401f8879190d33fe0738c4b1bc635f40768d47274a538433c867f024e529c2a08cff1c82088c15c8e45834236da720c18901cd35f66be80ec99ff039c0ee80ed0076533471b81891b8a36bc67f8d8e9c6f06245ca4d6992aa0c02649cad71aa2353469a81510cae0954a594c9181be036469c4c4b82a2053c7204ad7806200b469a495b848e256c95444dd81c2546a25ccc930d8e32421fbce772a4a39b2073c0ed09ba378c1fb80e7008e00ec3de867b0cfe19f43d38d7d081e312c56b848f082e020c20a8e3706ca00ac25c80c5048a09c2625c40f0f5e1eec33d81b3035a06ec2cf919d064a10543d387af105a33445ca8c4b032a3952625c1951ca12e566e28dcd100636d225cc7290cf21c5c33f82231c8a0b1a1fbcde309ba0fdc0768a1d0e4e1eec33d8ad71ad62e548ce8d67189602dc25c4c4b8ae215d46b681b71aa92e5656b8b950f5e1eec2d081b70b3512e66b78ad71ad6120c72586790cfa10fc33d919d1ace150456b8d6b0e3e1c9c036848d1ad2139425c8d572976349425a8c208973195425c8d55036e312c6b644b981fa12e2725c6790cfa110a625c5e3097a312a596c7bb0f4e158a456c40f058d137607683f71ab219e433e94631a8e37d47258dcf04aa00c4023803b0cf619fc6f484811ca62b5c6f684dd1ba6399472680e31cbe22b488d8d9101fe48ac045972329423744596939a9cbf038c4908ad71bda195428284b5286234c226ece5315ae37b46f48df5008e00ec3d7867b0cfe19f43d38adf1ba2397c06e8d31011600ac32a80ff1b22104c6eb882d10060dcc6848bb90ce21374b994e5f9c96373c56f8dd11ca62b5c6f68a7d1bea37a424082550062011c01d867f0cfa397c698808b005603e407f8d91028e50ac1ba83731bbe0ffc6eb4e5f832636aa729cdf51bd212046ba94311a6203747298e5f029605346eb96a91bd9397e7258dcf1bea0954018803b25762b7c6e880470cfe19f404995210056364407c942b06ea07146ef4e539bd250c469880dd1aea37d42408e4b1b9e0954018804700761c7c39487171ba639943c99723058a26d472995211b2205049084e539ae634c2725ce4b143939366eb8df50f5e1e9c2d38803105a3932725ce4b1bae37d46a387af0cf219fc3d38ad71bda20b44018e4d19960ab469881a91bb1393638f87171cca1e4c68f4e4baa022872722c67f0cfa011c0458e449c8f13549004e45805638de3dd87bd036606b40884bbd977a3422712ce73097e39b26dec6790cfa36f2658c4bb0c2a32c2707cd490986353a6f1c0ed0cf219f4a31478f8cf219ec3c792b2943b1eec33c867d0f4e110c6f1843e87ef03b439387bb07ee28742f88d471bd202c438f87270cf219f421f848509ca383c6f24e219b56064c6984e0f897e0ff26fec85f27c535f633c867d00fe10fa68dc5f919712e5633c867d26a5287607686790cfa4d4c1fb8a1d01d92b2e5ca8c5a943b1c9c6a3871f0162139450e8aca972b17e46314acb8f761c9c2f883fc943b351c50e8dc1032a103c7274a1d8cf612ec90084bf1b7e06542078e4c87ef02c4076871f0e4e19ec5658a1d172a35f404693bd09ce480468d87af1afa23d43dd867b01da1c7c39380b1011a4ef427392010b4a383c1fb8dfd05c2386e201885287ef1ebc47a87bb0b4a362473581a71ca65aac1fb8e3101621c7c394867b1cbe0bcc16996649bfb20ec33d80ed24020c943dd87270bd619b46fe4e0f8e3e1c9c05884e718ad38261ee82e09afb382469381a9081e35f2704c1a5034e103c6a14dfd85c21ebc3dd867b2402169462c8dfba54e32c268dcd1b1b4739c425f8e6a864b))) (q (q (ReplayFast.packedGroup 6 0x147c25d876f283e254c36f4113815234c40678113025f352c07180f9882e34e2062c0c51a96038c69c80a9082e34c2062c0a91a62039c20d8d2900b201740628d2501aa34e43c78d5101f2353c0d88d2b01fa04bc44d890f08a61a8449540f98f1e354469284470f5e1c7c39387bb0cf219ec30484c30b4a13ac6278c510d8a1e4462940c5815234c4073841b088e34a43d787bb0f7a1e9c53e8d2b01fa113c25d81bb1a9e1694b0480e708561eec3d393d70bc635342af8549190502a602e80cf01ce036406986c90152541c692878f15be354469b82e51a92106c35080c51a5203e469580fd0226114ca0a94ea82270b946a485790aea353c6a684d70cba585207cc0e705ca352420d8a7d038e349c6a78579022625da062c0d901521b24a83878f1aa2034c6928adf1a6e0b946a486a101f2011ca9080c481f3039c33c867b007203e453640c58152036436480d31a4a2b7c69b95070f1e35441728d490d421ca43de867b1a5603146a183bf17ea0ea40e58d4481f31a0c69a40c581f200dc2c280a901b21b240698d2515be34dca83878f1aa20b946a486a101ce0ab469a868307ea1ebc38f87290f7a19e433d8d4507822fd40e680c510a6382459140f981b202a469581831a4d02a636480e1015213744e4804715be393c70a80f9046219fc33c8ccb1c0652ec6c29413052631ba118c0e101521b2426e89c91c9e061c6e040f981c202a436484dd15be38540238035011648ac07c89c900b222a41e28da1283a08c41b98e5907f638fa1e2c03511ea1614a84423180b20dd4a0e40a98d92275406980a90462223c6b380e70d921e3c6b7867f0cf2332c6ae86831abe1a842098d6b1ade1ebc33c867b0f4e20b46b188031a1908c606980a9111e359c07386c90f1e35bc33f8679199635743418035019e19ec24982311aaa27546af86a114de47ac6b18373176508c624983c501ce034c054888f1ace106c364878f1ade19fc33c8ccb1aba1a0c01a805d019e19ec024815b23d6020c6b1825f1abe1a846388231120e10cc2a094c30a324f7c42c89111ada0b8430e8452846307b402e805b117222c449f82312a620e1436e43c581ce034c054888f1ace106c364878f1ade19fc33c8ccb1aba1a0c01a805d019e1c7c39384bb09d6227402483c509264f7c0ad8541010610cc12f88ff1abe242ca0f43c5806a02a433f86c90cf2332c0698d5d111e227402484bb1ace039c3c78d6f0d060174067842b0f761ef43d38d6b078a10146af825f2e62020c6b1815509d2354a202c0e708361a0ca0f890d11562404a988433066a15042a691bf1aa50f1601a80a90cfe1b2433c8ccb01a63574447889d11ea12ec6b380e70f1e35bc34187290f7a19ec2838509129a5cc42028d5f1aca0efca0f86a1121a2fd44559531078a43c24a6c0d301521b243c78d6f0f5e1e9c41681df1779227625d80d31ace039c364878f1ade1a0c3d787bb0cf2355444e84930a0e35ac2d0857503be32f244ec0d31aaa039c364878f1ade1a0c33c867b113a35aca728575198e1a844ea8d5e913b034c6aa80e70d061b2402d80cf0cf219ec4ea8d5f283e1a844888a6f117247ac9e38d62889f016402e844e911f039c364878f01a602a46b7867f0cf2332c6ae8683019e27b4243882b09a235b4073842b0f7619e43d3919f111e23d4b878d571ad6157c2f185491915223e0ee881da792074a054c0a905cb135441540a98d9202a4073804729761eec0e388f5006a2b7c3c7867f0cf2332c3d7867b0b4a52f40cd8d711b1235dc6bc8d830d061a842bc8cc682e71fac19385248153011c01a808b24561b2456f878f0cfe19e46658051019e1ef4172881d019a0b344a6888f105602a407c80e70e4e1eec33d8d8f1b2636546cf8e3303da106c9f78bf50be205cc459482b8cf619f441540a981161b2401a858501525422447c6c901160b9401a878f111d2076172803501161b243c7881d111f36a46e685850306363240ec67f0d9219e466582e50976135c26a881d15be039c3d7871f0e521ef433d8db11b5e363c6df941f03da072c350891110a60f046dd8bf511720b841ee93ee903b19fc364867919961e3c0458047006a48ac07c82e50976135c26a881d0f7a1e9c3d787bb2c122b7c44e81cb111d227607386790cf6364c71986830bc6337a447c0cb011600d425d84d709aa1ef43d387af0f7658240ee871f0e52214c0ea83c105c2161444781831b05223e0238035011648ac07c86c915be19fc33c8ccb00a2223c0c18d78911f039c20d867b0d42507c5fa890d02e637fc1ee83db15d105ce07380330cf219ec0f6868310d205cc66f481d8f7a1e9c3d787bb2c121b2456f805101ce00cc39486790cf638647038dc91b4a39ac73c81ed08361a0c350941f19be24340e58869078205cc5f7478f892a1e3a172c6c90116011c01a922b01f22b7c02c805d019e039c17280cd0976135c26a881d1c32384c20d8579089f113c097481d8f761ef4094811101f21b2402c80cf111e53ac096832506e620741358e430af238f2447c05d1136243c0c480e71b9255e46df42e58cfe1b2433c8ccb0116011c01a922b0f761ef4094811115be016c16682e5164e22740c488b91b6236bc56b888e964f03e43648adf008e016406794eb025a15ac4f68b2706ea0dcc72b8e39283209ac0af927b1cb5) (ReplayFast.packedGroup 6 0x3ce4171901901f61c6c8198da71b4a1acc81c803d29d21cfc8f6939520163ae414b89af045f1a0c0fad02f02c71214435403da066010c80986b3207200fc79c82e9268a1a7c81582e3203200f43b88131a06a04be075812e807b0b34028805700aa00fc01e8043008a2784543899f07b61fac18289f9119e486c9af948b1206288c4e78a4d0dbe1d5c190849f070a133448d837a81f700fc79c80fb018200fc79c80fb01d640d40728eb901d2406403c8043202640cc11e8243111a07d435a86b320160b1481c8793052e03144da40fb807e3ce402190132066369c6d280fb026254fc0fa81630479031606287712031058e81980432026058c35990391b4e00fc79c80fb0262118c35b8da52a7e09cc26f84d5206a097c80c87930ee2270c51e89e10fe208bc64f8a86845f00fc02183df0eb20b6c905884482c740cc021901301f6369c01f8f3902623694a1f953e826303340118021012a025c8f895f508cd03ee01f8f390086404c819803d1b4e369417382e305d20bac80a953f203240ac39884992a76109481c80fb02621e4c276848725d2119435b823904764d140b189a101064e840b28161200e066c7be4163a066058c4ec899d07b6564c0f689ee82c700fc01e8045098e1d5c48c8995107a5b643f5899b13c6020c2e593a0826340cc2128499007a267c511813102c6462411d934513c200ac54383db13f207b60ba83312a51058e01f8043008a116c9a38a77150e1d4ca344131933e109401e92e708ca1adc11c823b268a020c9d0959313c22a1c0b283db03aa05d44fc40fb807e3ce4819876f0ee204bc81a40c58086404c01f8f391b4a369c81980fb05ba031207dc76f0086404c01f8f3905c6097c07480fb063904be243811389aa146207dc2b71d720ad4813819d082e401a062c2e32a7e4fc435a82de81670b44180405ba73212b41ac40598aa6156c3e0400f867a3f4a006c0a9001a364420b840f1b2e366c06a8d55035a06546c7400d801e016433780e708561e9c3dd81350ace003c02d8059001a02cc9f180c5009a0b94a6d94bb02c5031602c800f0f5e1eec2d2863f27ad02ce02d8059019e217c9f5405b81ce10ac3dd87a70abe04d202cc00d00b2033c073842b0e4e1eec3d38567279217c49624059801a003c05980cf29e205743de86790cfe1e9c02c812100b6332c20583628167003c00680fb00b2104402dd5111ac2035c715400f801a02a406280a9022636ac07e800d019e53c40548dab001a19e433f80591ab203540448dd319961e3c6e789d5001e20ac26881d2801f039c0548de5083637d4028805b00663744b9981ed001e21a448988b3283e02cc1174113801a033c9e440fb803e033c055800c818b033c6f480d71ab2017604580aa80b300d433f867d1b39003606280db01f6044c09780f913da00347138d9701b638bc2ba80e7083603446b080a91ba61ebc38f87bb0f7a1e9c02c8a7d1b6603f40dd81b9089e08c4718405981b603446b080a91ba635ec0c581ad1b650036097811301f227b406280d10152039c21586790cf61e3c170800d13aa10446c88d591bda37d46e897331bca0dd42ba8ddf198e53b40e295011ae5003617080c501a202a40068adf08223562006c2e1025e1e3c08980f913da02a402c805d00b6039c1df84111bda3744b998de5083615d4229813112220034a9a43bf85c202a42088d9085c304bc3c7811301f227b405489d505c2105c3d787a7105a375c33d8ded1bea5ccc4018bb885c3275420b8a7e81f31ebc3dd80f90b4104be09780c482270314089812f81ba02a46f480db082e38aa089c0fb018a036c06880cf0926044c0978d6105ca0b8428e885f0f5e1eec9fe81bb0b490b86073812f018a036c0688d6105ca389c6cb811302ca124c07d87af0f7612ec26b85a51c62175c2bc8541096e5522097c4170227124c07d80c501b6034405480cf1ab2374c08984d71259044e17280a90f1e2b7cb998df51bca011c6c88493019e039c21587af0f7619e433d8df30b4a15e46638a3929da47ac13289d702c249ea07dc0c501b6034406e80a901ce19ec07d812f022619ac4f6865d1b2235646e98de51be61e3c56f8579096e5ccc60d411381ba02a4089412f82261ebc3dd866b0cba356417285a4822719b46f440fb818a037405487af0f7603ec2d0859f0c5220ac3338de881f7031406d80d10152039c21587bb0f4e03ec09783bf05c23644332832502250efe073867b1bda35ac71786650f1e2b7c19293a3096e306a170c64701b60344054805900ba039c33c867b0cde35646e98de50f1e2b7c20d85752e66114c60d8cc7121610b449385b2825f03ec06280dd1b42399c73785751cde039c21587bb0f4e044e2af84b70a92303a07dc0c501ba02a44f681e71bd103e624394e4818b03146a480a91a6203ec69280d501f103ee0548d3105ca04ba062cd29018a03ec089423190a6582465882e081f715e43048d2701f6039c20d8447015234c42278e0f1a4a06b40c78d2a822702a46988d4f022606ec69241139a9e031469380e7015234c421587bb0f4e035c06a8d4b1a7219943c78d510ace044c3418d350822275a089c0e70a9e19e460840c59a5202a4698805d00b6033c07380c50ad615e42ba8d4f1a9a19840898d2501ae03546a58d3909262fcc3c789d51002354469b86a10a2e)) (q (ReplayFast.packedGroup 6 0x12cc0278037006a005403984cd00aa03ec26e89d100e212bc14b820114e60b842038a31047e046474a82cf07f23a72257c07109660fe42078ee308170f7c4f3407190be03ec26e89d100aa1334038803500ea2a2c2058297040229cc43182e11462177c9018f0e881703ec26e8071007201cc1d280c521b103ee266803700720f0c42f8a8b01f6274425691ab0815015602a83c3006e00e425789d1095a0d848d589e7073627f408a8a8a895f015426680fb866a5c1202ac4b3099a09d43b784dd00aa03ec5398407095e29e2274c323277d12be54587df13a21d644f380c507be0c8446f405589ba274425984cd04ea1d64417873b04024b8402a88bd1212466c2578037006a00e4207840d20d63e740cb8edc895f00d401c8ee1095e285a26ec4b3099a09d4268c759089e279c97989fc899b133401a803912e226e2266c9b9099a217c54544cd806a00e4263896d13f9131e3ef83c309664efc19183d313a112ce02789c4801f0cdc00744078e7e101a229c3c32585113e01b8039095a0f348d54407807200ec37044059f323f9432d8fe8877f04f40ec404f942e181c027422f8e961dd2089c039007608ba07dc03b14e61a54541404f81f628c42e7804e81f728c407d803b006e013c3e885670a62291c2ff8a0681f7013c3e88037007617e41df8a5280a3217c28f404f942e013c5188a8b0f8e03ec3ef882f00e200dc01a803b00e6279c089935f13a20e9406280511dfe3a6469e85470a9a5202028c04f14622a2c089935f018a01cc03883a513a200dc01d84b702323f02027c04f00a2114c3ea8a73040212b450b80a300e200d401c8073074a031476f43f585e6482417640519516113c4e887c91516113c1fa805114a6101c52180fb0c3210140628ca710c62a0a227c4cd01f5102e4fe811513cd101601d80390d8615741fa8a8b10c61012203c037007614bc2dd8564880b29cc3698a82809f013c43183f4809f00e401d804f0faa1a743a189b880a300dc01d83be809f03ec54587df07ea101402889b3135226b436991a5081626940279225134d014601a803904fe014418482c50e36101c208c5310c4e17aa203c0fb13e604544ed440580e601d437f8a8314e6285c07d8a8b07ea00dc01d84070da61d2c39c87c50fbe00d49ce947928d618644c289590ee612cc52185bb1e450fd650b844f1516104436386c3098e10140388037007601d42b083f50bba4e2c5254405889e2a2c20886d314ca01bc03a8517080a13449568a82880b12b420244d180e200e403989d11372289410084ef074a031486d441194ca03ec54587df089e137420584d10822289226ec0fb10764ab443244d1898e2a2c22780fb07ea26a44ed811513e64d7c4e6938712de5b2a151c6310546468a266c9e7022a4d7c4fe440b8f8a00dc01d8993128a102a263c5f714c9114e25689d0889f03ec41d8a7305c22192208c6152db1102e40284078b4e1582202c071006e00ec03a85612892159a170c03900761f5439f869c81f703ec1708a9087eb01c401b803b00ea15848cf85dc878b19cc94c43bf8a62159a175c29921a90b8642e885700e200dc01d8075268e0b82174c85b15050b862ee856085bb1eac16e4051879e014216ec7bf0acd0ad63d287b10acd03ee07d823190ae2a42117c7cf268507d674d8f8f030a3e0a098c14f1f8d03ee54580fb1462044e4f3956513f903ee548935f10ba01c403a85df00e60e9401b803b1462152c062c9e713a20e1454540a58f8a1f4a02ac673126e22ec970405388ce1692028c3092b99013e01b803b0b76158201ec04b008e1cbc39182f6800703ec81980030e7e07d401e90350086404c02980fb00061cfc8f6900b009e3ae425989a314160a5c34190190f0640e201ec0432026014c07d80030e7e47b4805804f1d7240cc24387890f0221ac80c9039205e0a5c34189ae800700fc79c90330262000c81c80c500a1000e01e8053009e3ae400180fb007e3ce4021901304c61a2c346902f201612cc4d18297203203a418e405180a6013c75c89b50146284201ec053009e3ae40219013206647b4028900b207203145388a110d0600f4435902e80a7013c75c80fb0086404c81987410e86014481c8053090e00f481a80c51421014e07d87430e8200fc79c903310d640bc029903501d6044a029d0330086404c07d87410e86014481c804f1d7203142598a10809f000c07d803f1e72010c8099033269e135481a804f057a1d043a1900b00a240e4062822f14e10146131848b0d661be2027c03f272a3ce201ec487090a40d4259902e800700fc79c804320260b8c01e91c904625a4c027823101f60afc75c82930086404c01e91c9201600fc79c82e320320b34001805100aa0c04466887f0c0a0292027c231052600fc79c804320260b8c80c82cd00a2014c02a804f200e015e6b481e0809f08c407d82bf1d720a4c0219013007a4724805803f1e720b8c80c82cd009e0144029805707a6101c002901f067a3df40ae91e103263fda118c043202600f48e4900b007e3ce4171901904620a5c9ca8eb8846308c401e803f1e72010c80982e901f61c5481989b1136a0ad44df885325061fec4db85950d9640e215ac043008a5902118c043202600f48e4900b007e3ce4171901901f61c6c6d38da529d24e5475c8297137500f60219013007e) (q (ReplayFast.packedGroup 6 0x44b0548d78022581a372c0110dc92356008950a91a70044a0148cd80225b4245ec0112ccd22ee008961688c3004423048b98022522a459c011236d22c600894fe91530044b1a453d802214f244ec0112bd1226e008923091270044919488f802228b2288c0110a21221e008889290ff0044482487b802252f2438c011298121ae008944690d300449994859802246ca3edc011251d14e60088538861f004418747d98022263a3e9c01125d91e7e008925e8f37004493a478f802246323c4c01124791e0e00892448f0300444c4473f8022478a39ec01123ad00ae008802a8107004404146ed84561bb2002c29700091cee57683df07ba2e0a255c09b09551ce63dd88d701cd1536b65854d12f91be641a96388ddb484c91695da8dc30bd49f5412d828a04b2281c47f0a05016e0b0805a8dbf0ca49bd45258fd21492267c623099d092601882488dbb191c63246c98f8a1f6235bc20717350b863db82e0826713c409946b38bf22bc234cc72329b91a563ac879a8d1b0f64b26403b894a00ea01ac489006919ae31c93028ccf0fc465243eb87d649a2332c74b194113761f584dc8cc312b49a44631895a221a1b1c4ad06c50da6256836886cb12b41b245e3895a1f6a266c52f0999000e02080028b9f18ccb8045b390661e7a2cac4ad276d144e3e485128b0b12b4b47454d8f9221ea2a5c7c92709151e019944c8a1312b4a2744dd84fe499a268c52f0b7e1642059c24b11a602ca266c04d009216fc263c7f70b4112ce02680490a6e24ba257c65521890d9e256836688eb12bc78f84751e3512be239847f1e3901660b0805900b5114e67885ff188510ce20d84710865113e29787f7128d102e03d80790df9101e3f1874d089a1b2c1f7c6a30dda131219fc0cb0eda0fbc9834337892635fa174c479090245da170c1610aa6016a16ac61d27390b2639987e30b5a4aba11fc7e30b5a51e2118c74d12b2246427893288267126c3a684c48193561409940c58c0a342a04ec30926fa0bb4903898a80eb05bc1d840558046009c0c0404f81d64fa201dc28b0192027201cc4f709e22f5201bd0971e8e12fc84a40358b1a4f3c0138468802b1c5439282c8802300442278015142e013c4e289fd04f2279c01a8cc511e222fc01b89b92b8e005401b8039137100de01b80108073013c4e2805515220bf4174403593fa005401a803907860b041e489b8802b004403a803b266e005418b8a8280eb0be450b804f138a00444dc844f13fa279c039c2750792571c4388cc480df41ac8438683211d005602789c50022005417c82fd137200de1e995cc802b29cc3b7807300ea00dc37f804f138a1d3c02a8a9100220054039844f13fa08f44f3827907b2575495f8a78806f01541184011942e031451284b3067e08fc170801109e213bc42e8a5e802301bc170804f00e60b5418e8075018a146400880cd13a200d42038337052e00dc74544078e7a09d403782e1009e01cc16a831d0eb6126c03a80c50a3238b4714895d12ce1ddc541433f85aa26e201bc04f006e00d400a80391d463b9c77b833d05a23bb216ac2e105aa2a0a19bc2e100de01d40628519006a00e401d90ed096e3b9a16ac06f00ea0b840628519047e004402780cd007213c419b8e011c0a3d5416a83ed21c90b5639a82d305aa2944b258964866f0044037804f018a03344e88037006a00e419f8f31080e0b047e78413066e3f12203c3f9081a3f5c1698fb8867f274419f833d080e44ec01a8f01081e065c84b4407806a00e420484130581031611f82e11506013c4e289d107da190c42b934513ce2a2c0628a79068f1f24aa742e190b608fe02a8a9084031ccc4a1411384f225d2007c00f22820cfc7e540fb9f6a3bd40cb908480e30f1c2744055896600dc01c8055089e279c4fe8279022a0b842298a8a80ab2744100807100aa013c037803900e603ec4dc831d068e5c1486840fb81f62a2c3e48055150612cc01c803b022629cc3a1823f0d3103ee1008055009e01bc039840701f60c72203c20100e212cc01b80391f3a0d1c8688339219e0ffc4f383df21a50d1e01a80391dba00dc7ce840f032e41aa100c07100aa2a0c2598759006e00ec17c82fd137257341e183cf13fa0f7413c84c7064613a441f8a8b0f2a1fa446a8a4304020d1a170c4d1096508fe361851313cd01c602a8a830966013c0378037007200ec039807105f20c74206841306c2274407d8a8b0fbe1f240898a730e861a64a8a86c3050627f41ee84e9066e5222089c7c92946279a07dc055150612cc3ac88610226299453982e10e66259411f407180aa2a0c2598037006a01c417e89b92b9a0fe420783cf13fa0f74963407180e212cc20380fb12c9101e2058055150612cc3ac8406881701545418735142d101e3bb84b5142d0b8607d84b2847f1ddc27b8a16840354bc08c8a3080e3015454184b3006e00d401c807104021034209836113a20cfc19e8efa840300d410082fd137257341e783d308120fe44fe89d107ba0cf477e4201806e00d401c820105823bcc4dc83c92e0a27f425691aa840300d41fc840b1de903ee51989e680e3015454184b3006e00d40388e9b01f627f422789d12e0a0cdc4dc8e990826573207dc035006e3a6c01c83dd078e3a74b7489d080e300dc01a840d07f23a5c74e82fd07ba26e41e789fc80ab) (ReplayFast.packedGroup 6 0xdaa628c04118a111a627184a108d1314e0208c5297db037c5f64ca7a68a1dac97f4c8399063e52652c36f1ff12ece5d98bec994318f43fd934519412fbe0a48bee994348042d24c9f84a2095c8364bb381c62eca645c25904a2095c64890dc9807322c6014c879922321a649c67f0f81324612394ab049d322e23c84812259321e129825b21ad320e7c587711f3531967d887711f95316e84087712139316607384b711f700c4341847d11f5314e0228043201d3146021803f1e6d13ee27d925c936f26dc837425f8096097c0414ad795ae1682593c25b164d04c65388130979b1dbc5e68bd597aa34220a0c14b029205047fe49fd808e27f2601d13308fa44aa27ec215072e0d8227cc4fd09f213d460140dd81ba03640708ef681bb3b2406e908898371e248dd40d381a63d140688ec8982308341b34bef829e050c7ba4beda75a4ea47af4bd58d9633da5e6cab90da657ba5e4c657225d2ef6132826b06cd2ee67dd8f2b09863eda069c0d901a63a1257fc4970bb92bf63b395f6829b05240a649d58ede2bf44ea8afe976703547a74485809a12140414bb1948e47241b44b9b8df21c7c4294b9183363f9a5c3c7fd23912e0e75a81851fe92da632c865723052d160258b44852f0a5c5644b6581aa036c7404b63a63a1194213856696bb4dbc0664b45910e00ac0f78368967f0e6c432414d829a05048024b29828605447bd4b278906544a591c2cf05a63ca2482c82d0ba616fc09e40fd81fa2412175c7430f9e46a214dc2eb05352c46244858d02b617723ebc60f0c2a1f5c63047b78f6e1eb424b848b0b352c1e41b86b295eb4804294816295e30a544d34aed895a0d443e04ae9855e526a573c043007e3d0a127cae7049e096412590fa849f2b9c877824f22292b9e126825b04ae43d256fc1012cad2b6e372849726452b5e0e1859a9587097c11e4abfa6c600aa55ed113229a1dc48a8497b83ea06744bd4ab99a3e13dc2798c0a956f0f94a4a4aaf8cea1b2c2a64aa9831a064474841f5a56a07d2004c2d1001115c62b884bd189902ce7f08fdf01663eba442c8852b052a8e4b49250953f10e434d4a9b891a147a54bc74110c92a5609e81d09523027416080e527912a2e1e9967c950f0604a43802a950709fc33c87430e6129fe8da898d064e0f6ca33434d895a0d3253cd36924810046023801094ef1234a044a738f561efc2af4a71829a05440a98f8c89cb1c9c38f84e494df024c04c82f291231a4c44893d894db1ba404144ff892a4f12218c479086213fa532c1650bad297e44682631169294ea1b8771121529363b395a6949701f4b48452582de14924f1c76d13c526a67c29041032e3b0a4d3c9a71351291e0fb82409487549c07b4a3da17212dc76a4a399e9e41ec168908892fb20ec511897c94670c8c1938b3e9463020428f4a2d80fe04844af497d92fa2afa512cb110c322c52511ca230c1e184c55b4a239586182c55e4a1783a20754065864493df0c8c4f74a1187b20f745c849a993522aa2505c2fd022522f6a8788bc940f062c0c28f9082d3078c0b449fd81d2020a4fcd46503010cf67528f05067a3ba24f9c27925e527be1908b7e93cf012c131808293c7032c97f49e192b225b24edc2772d2d27663a7874d0e922c1a4ebc1a3033a3e624bec61915711436286850701050bae175860f0c262d72175cb650c322d7a14dcb6f16d2182c5b14295a1c20bac14a829b1df10bae1758ee880e70bf4039470b8e163b3c84f81a31f211c2e385819912f9275658e84f1160927463e58686939f3c447e88197214d273614d86831591272603d8081063927163fb96ce938700e45e68be8807300e45e584f3179126a654b83df153d269e4d389a8937f00cc018802d1dc926ee4dd8bed17620f6459049bb93762bd41ef8b7e93770f741ed8ae693731fac1bb46dd98b21b724dbd0b50d0642aa4dad09320de0cf47c840b388e202ca4d9d56d2ae206024d8c08100fa175a36ecdfb0dba33724d7cfdd067a45224d6cb8706422d124d4caa307b22a6a4d3c3dd07b62a52385c70b1f9926969a781d09347129c254802a93430cac10f43af84f20f741d7499f894e235a4ced2012c1d266e3e0855f0856039a348c6912b690d6e1ad84ad00fa099c1ac836493331b149c346a38fc648644a2937f0d4615b4402498f866205d41dd49898eaa58b24becf91033a3a724bbc3850fca20224bac605155d230613a88c092e3222c2bc86a692df01fc9a5496d8e6a13dc923495fa50a158a4aec7510e962ca2114d3d504521de436044418922108c2204953a4860f6c1ef8ada929b09fc4cc48b586c60cac11e44078c2e13c420346df879a1b7a116c74320a5002612588b5110a02d400380090459251e0b085592b15250e1ee9392874709941b143a18fea0dfc1d183a106ee089436086bb05ee0bbc074873c87670c9c0b783b2853b05bc14e444582c6550c222859a927f030c0f281d8925f125428f492d83ca078c041492b85fa56a2418c83112bd249e21c811d0055246e09080250439245e013802908521e0c0914913815a02bc00f938c9223204402d490f891a03c428c490d891a1462485c983245a4892483c0ef06391bb61ef86ec91370f9444d4905828a0dc4096958523bd240e3f6844d0ea6185c24f8527122e1312008c01124f523fe008972491bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c40c0808d0582349e0fe8b830fba343c6888d6308a534465da8d5918cf57bc63395ef09e230aa619cc33152231c61f681d49523024c06683ed07d647245484c3387da07625f7c7170e520b1a5c1c16123fa4f6c02c494d83720584abf841708020c24b3048819d9a064c81f481d903a067c0d08f12903b3b6c0d490a8901b02ac16041b990ba0bd404b81b902ca056c4a6881d06d506e642e880d012e177424782b5110250c423e885303720daa440c85d0bba123c15a82dd101a0bd404b888127922e0c20a840306ca076c42986a113152e0e17a93c907da075a440c47d1c360daa406c80d082e217404b88810bba056c0e9894da8620daa440c417012e123c15a888101160daa440c80d082e10040eb480d882e217417a80970fb34f241b546d39f9e060c82f45578aae06840cd8fd28aaf42a40d38f9a8aa31c6c9ae447d8e2a591a1f8c7831abd0dae1f8836b034e06a474843f18342066c0cf8e9a86d73b340d28f8e857f0fc40ec42bb8da61b2c6194097906a203432f884905ea025c2ad81610bba02041e98121003e47f4055840d0fb1025e406865f05ea213441a8739012e0afc48e414197de0502154d61d0c76452a0c5c15b2869025e406865f0aa24c6c2ee807d109221343b7840f081210340c582bb07a61ce414988352c3a0dac3ea874316c65804360847d05524f5439880971a5111f63a1894d05890daeb0e865f2636177409f876f05ea58cc06e885110762d6498c95d52a5a54cc1b58023019a0b34acb847d258e35cc85d8fed1102431a23ec02d0ee2096418088cf0aae010443b90bb08fa066c7ef45579706400a2a8c80d0cbe1dbca068851109221342078409081a062c15d8739106a587431d85510faa14ac3a1869708720aa4af187308aa30f3c235876f281a0bd4b1983d30a8220d441d8d11059a0fac1b585571a1e565c638848f0aa1155e235876f281a0bd4b1985410aae343c638959688d712242354c7181ba1b549638d7318e23fb4693888191024272688c2f5019a00843b7940d05ea58cc68782451ae6344215dc3cf0e721dbc15d931b0c76119641a805508ca4c643ea87432bb92e4606e8d2721110aee39c88350c7601545c882a9057612ac3984b918ede50346ae876f281a343c4d7cd731ad5062e406865f0ede1034204840f07a60bd4b19885102b62c440e186a118ca1774b00848f0a56565c0e684dd1a1e062c6bd8b911a4a275416989ae9af7066c799418b99063b6c0c590489a23320c688904303163b526bcc16125f135de9a2876b2cd1203642e82f507a6103c1fc880d279223ec0ea815b0bba123c15a808b03ad20361fc840f07a620340b091e111f7529c0ea480d90ba0fe4206840f07a6203447d87b110a61c5439282c50d42075247dc85d07a6103c20683f9101a23ec4af85dd02b60752406c85d079e0fe4206840f07a60bd447d880d12be35dc2ee87b302b64dbcb11480d85ea1ec4aab936f10a6026438a880c9aef21743b783d3081e10341fc83cf11f61ce49a282f5106a257c2b387c10bba211c03e815b1aee1d0caa091c907d6588a6bbcd770e3622dca2a94852cad35de2f58055087d23ee17a87a526de214c38a8725101b0b1435096229017039c0cf84b111f51e564058795101935ce0cd819f1d4d35c607b956c9adb55f40ec4d6b9db606947cd4d69834a3b226b3cc83034a3b6a6b2c27729e5358e39987c528da51e26b0d5470d6207dc3e04c798e9631e26afc7d529de00aa6accd5922dd35763ea94229ab3453c1b8903696ab34242798b549aaf2ce42798b3a935f26bc8754d55866200aa6a9cbaf09e62e5a6a6d01b22720dd487b4b5da0b6064c78348b78e3622da059c0b31e6115462a88b5d087d2ae655c8d089a9348741384d478cf22f34b8489d49a8b00ac3c1842897a705245e94903979a27548a4911505a63d8a37dcbcd0df634921d4cd0f0752240a632c82515fd0ea68b79069075245925e9c14f18c9261e0a4814f1f891a860ad8aff0bba0204247912308ef261c3ea8220801734dc64190c71472425c85e8f4f1a7a2ecc83d802f029611dc350800a96e32dc45ab8b7b16ea2f4c5b046c996662c2c5928b130d922caa69fc15b2af934f68628f4f098642f269ccbf517c22fc4b768bd88e0b1cdc3824d0fadca56cc687490397ea2f845ec890317c934de0228043007e3d6a016c02f006600b474f4d298faa554410885672dfa1e0a649c98727ba324a639c6690dc1037606e8c728dab1b54174917d08e245e247cc25704a23e7a440c04104ae0dc444088f907c105060a08f71028a3e32693cd27216e42f485c8ed5212e400c20d84b704ae05149884d27808a01048184d258ede2d2427992ea96b3125c37f8b5900fa11ca688cbcd13aa42d484782cf20fd343621580e72ace4c8267bc2470486093a643cc8b190d23ee47d8d3481bb037c06e4c7381ba038c06d8ed498e300bc018802d1d253176249851e989f5ca4b918ac896a7099c1d2447389124af2174c47305d11b5636a86d90d9a343239cc7a70e712abe5da8cdf09e62d4c6278c5d18e631c42938aae99bf337c8a1902906e6441266fccdf203a0dbc8084cdf86e20dd487c4cdd86e20dd483a4ccb8c864d3a663c143029e40725aec67d2561022e072808b16b932f67fd8771201122060a2888127e641c2658d49d0a56) (ReplayFast.packedGroup 6 0xbd405742418482093e0d084aa848322040ca81a91d75062e8e48a4706cd001642e8004812f025c0d081a91da9025e440818920bd01760d0819f1e19001615e818b02c2156442b84ad05ea13e463286e52c02001404b841506ae1a6c02e4097831600140b088570bba01b417a84f90dca31942ac85530ede31cc15e84ad001e253404b824106c60cac46a8afa84831dbc3a2816105ea13e437296010ab220d42d381fd223219fc5c187dd0c42343c8b281a91e41025e48d8afa800b062c0b088570bba11bc03682f509f21b946329601057a04742ac85530ede31cc25683350a82169c1a7835d081e0d544df869b07da10341e680972afe519436481d52c46214c54382cd050e1f740fd8225000a0904687819f1e4109063b78ab918ce1964a3c8985129e57c4680400581ba2e4462d8cbd179a18840a28edb000a423a04bc2bd095a062c0b08c650ab20d7434d835510ae0bd4207834f0bba01b427c86e52c0204742a9876f18e6150441a88490f8219fc10d8e650482539c1278096831721740c542a98552067c0cd8e968317062c37d491b895a246c34d46fb90ae0af437d836a92374b34109871b0be610a4459418b929a0fb49a282bd081a102442b86fb05ea12b439c818b0f661ec4423836712be47242ee815b2c460bbc39789a083170fb4256883510a6062c36446fba7fa105416ec40f091e0b741b242bd90ba25ec0b091e1150a215c4bd85530ab60584090810323a647842ac800f106a197c42484f918ca35e448d855d298a215c3b78c73082a103c37d8d0f057927f627c86a092f721744fe897b06d527f64a68857080627f2542d57715f527f69fe848f056a214c39189a1a4a62bea4bdc94d001e0f543338afa929b18ec57d494192820d924a4d495131e2afa4a0c9a106c124de4cf95868f331ca43cc4909831e410a481c88706c922b642b885d0ba92146a4f81d4909747245238362901b5254015480b80da01a42eb47e586e600223ecd51f1bbd1f4e1fc8852801f217400747cd82c24f32364c76b109e1da4b11400f801e215c2ea4255990e322c867825522291a860b383a483eb25ec0fa8aa92c323dfa310c76f179a2ae46b18c6689f30204a0544ab833e062476042ab80b20d3c6bc400f90ba003a09fc26d13f9003e3b78857001e1da409f84ab28620bd43708a85015504fe255800f05561da441a813f0ab6154c0b0957f0c6e215c2ee96fb0e361c9c27c85512ba610045c187b303aa4ce456f44f9801e1da4255813f02c2215c2ee96fb0e4e55fc2ad82ab106a0f4c8f08d791096075209fc00f05560dac3b788570dc212ac00782ab097620ec27c87a50f621fe415a895f0c6e50348ce85dd2dc604fcab3953d01ba4b2c34e86b303c2228449d8b770c411a766418d6705521dc4343c1a51da913e6255800f07f2551226ed5171bb206546d544ab8c86003a232d4db09c90ea643b88cf06020b3c1698f42856f067c75142ab8ed2105c336864310ae4ff417a806d01025bec466871b0e5e50c4456400f90ae003a154cd691f150a960cd8fb884930b045f78b828437070c0e687d2837314c4a7e96d4812f1dbc28a800d10f6025c63394c7029e202a04bc00d1a96380c6638c58801f20d404b81b90cbe2144424800f0e86092410d82a502ce059420c42a598ca1774247852a84931f5433c855917061a7210dc1b9001e1dbc04b865f082e2134424863b04924dac10d42498e8619e441a830905be105c3ea849715fe5034034815b2c3a119405e88af156e0fc210dc63b0e861f5433c884d0cbe20d4295869708720a9435084ab0551003e0dc865f0ede025c17a9633109a21244288293106a2d64007855b0aa615640b084730bba5804040846f04360aac19a9335056e10640d881bb26fa090c68782bd1a8e09245c187d8857b41a40ca916484931dbc27c89d5120600e455c8d5307120f64124910a856f0d5c1a580590e2e1ca416142ab8242324c00f880c843706e432f876f012e0c2420b800f02c22d64239960105ea214431d821b0556047415b961d1996017215bc16102790aae09094a7003e0334b0e421b82c21dbc5ac84732c02478408093350302023402ecd0f1039003e0dc865f012e214415b800f26364ff410d85dc801f0adc39c876f0372197c5ac809705ea58cc4268851106a169c02e841527fa06dc31d81b10376020424791b126fa0b7497183650486343c26e800f03fa0af415587310932242436487330d0e0ea43e687e48d931ccc33989d91282252449b86c904f234e23f2cb551aae1f946b14909a5c62abc67d400f8fb2003c6928d5916791f66825819521c5137616081fd2b96344426e890924321a1c3e68b7089bb572c4ec876f12d21dcc5ae8d2515720e146a9405d856e06e432f809705ea214420c81670bba0dac02e88510102212441a93c92c3a106439c83a5095a50d215bc1b9012e105c18482b719960daa15bc1b90cbe1dbc04b841716b2137415b931b26322c44b0e42b79a1e155a153c2a7056e1cc226ec2f50fb106e641a876f0372156c2ac84dd0cf21d0c29594910d3a125c37e87f91705137604b81b90ab6154c0b0957f106a253442e82f518ca177498d8c33082a100c26e8a912aee01745f985a705822fbc69344dd82c255fc2ee8081263601b45f988350b4e13740ed824323c20404a1e94fb266a)) (q (ReplayFast.packedGroup 6 0x34945f54d69872e2552655c1152aca32aa47fc7290f7a23fc9144d678bf234a26b1cb3725222ffa61bd395015a471404884e698234b2c1658c3692ab0cac60840dfae2e037c4aa4d259a4a342a6afc7fd0eb935762fc860518492b1e56382cf05a63a0a563cac71d1135666ac82cf05a63cea6accf4105a2413a591cb231f5a0b447974d57975e340453c8b1e9aab039c25b84b11a95351eaf68b6c908321044c888ed17d62db4a2d8ac49a73125c249879281b3037c06c8ef89a6f096412b91509a5333c4b788cf4855b1c7c33c87170cfe0ab4ab487929a4f045494d93bf15dd349608a8bae9a231f243e38b5a99fb085404146afa4d61aba64bc047009a138a63ac82f0fce4c249314c6797d62c7c0ff8bae873b0e740414b9b90be2e6a5dbd1a11285288e5118b1e973716fc0058d05171b180c6544b2997ee0f6c5df4b0586e62e32557c72b2bb9014e35d80528983130425e8f4c801710340054a9f993e2c121a6c34d2add28ce79a82d11ff1288e6858beb16da3e8468049d9a72a2a424eac9d500b11f863b88bb6814b1f8405245038cb6140a469c8d3234527563d58a228fcb4d5c3f2468783121a1a4d6c175155d04c60a48130925728cc4d642e78e6e24aa04ac09505cd11962328cfc8f331c7c3cc44fd87a613f246fc7d5153d22ee0a48b28912309a444843378cd20cda170c7b105c122c62e788de845b1bcc11646678c76199a1c5c735071522a63a793608003051c00045338a6654aa44ec63f2cb5213e3e28c7487df1d4c1f748478ffa22ea3e9c4ad115119ce256889c88c312b4230400b8812002a2adc1d92ac2041c01543b5a102052c7c5400b8ab6002c3b783b50b7e22c21dac40f0fa62194427876b0ed24d3c1da455b8ce622c42ad85bf0ede1f4c43287210e3e211c15548b1801622c246bc7210e5613aa3e9c8650ff619043e948b1ab4a4a8a444c7fb2c2519ce20786728d6f03cc28e467380162a422c4c82524f10ed60e8858903ad0c0616980388177342435b8c968073035405d88890601002e3b7800b038e06b40e281bf012600e42de85bf0ce620d43fd961b26de4d14429964f0116552c05980cd0e3e119c2058055076a016434e4673807216fc178c76f10c90a963b7869d016703acb1940398016024c0e281c700721fecb0d936f019a215c9a040398ede21943b78bb3001606fc0e380470b92209440892a3106e05dc29b919f014253f443888b10f821694233872303ee1aea005c40f0ede002c0b091e10f9a12b41a7852f0b7e0fe42c388650c822e6a005cafb00160fe42df876f2c9e2192005cafb0c6a53f4ae1800b26824f241fc8635233e1dbc28a81d9027249e434e400b95f6467c3b786350a2a028439387230e5e126438d94fd2c7614dc0bd8177106e05ac1e1881b0b9220942e5881109661f048d4802b11ae0c7cab781f704aa4e9c35d82f104e24b9c4ec808301ee549c149876f0a2a572c00589d518ce00e433994f2801734dc4df800b054a2f140cd80b299fb1c9c38f84e699231224233425599220952672c63f09c5161e2c3858f03b1334e41c937899973a040d28f24993f327c30a860f1605327e58d860d16192b1e1688eea94471ee43de82aa8a7b594429e497d92fa288c5634bfd809a00ac3c1841f0acd2f4e4129388978b2f4c4c34253993e41ac129908085cf0b9c8f44b358dfe1bd403c8263285a033239dc73b166a2ff41ec8bc4966b1cec59a4b7783362dda65bc2b923a201e410f4cb39ce238c43b88e7896ab32cc9d88ce519f90aee15d8b5498ab334c65b861b0c32315265bcc610c3a32da663d221244608ba47dc3f911f532f633e867b0e4e1c7cb70495592aa0782645d16d2c0a44a251ed0cd211a1dc486244b5896a28f2643cc8701c2037c8984c87a11a038c8624c73842e357262dcc5b0312067c7634c5ba08e064c76c4aa9a03240d43b890388ab3316c5548559032a3dfa62dcaa90ab23e3a62ccfbb1fd61dc47f24c3da242459c3b89162986f30dc823818f1f3130de0c4819b1f1130ce02e81a30ee220725f6c1a1031236e23f2c88d048a0cac1b1405d80ba1f9215ed49d057a088a199c101291e0ca40c041f9aade0ccc0fc82c2979b31bc1b54bb3903621924d1c9a32b0d2e4643d8df496ef067c7504a9195221a1c75d81a51efd1a1e0c9818f1d210ade15b86871f291a7615489af0ee21a7415bc19b056d2dc644383d529f23552116c217045923ae01788ea96cb06a40ca8ebc96bb263c2a2812096b300840554a118c0a2c045088bd096ab30f461b4b11820206022f9c5310be52b7e5f583c716d92afe2ff8ba8950b1a2c37a40d3950a034a25ac4b509623b424eac03904f2275255cc88706d126864d09016955f05e4197802a9553069c2ac818f207d287650e8dd29523066c0c4819f1d1d2a1606f8b64937f2fb45d949a186e60dd4888497b87360d8a48dca691213286c2fb8a56915b540c3cf95988fcb3b540d490a28df7156c15546eb80da01a42ee46378c6e24247ca46c98f3e0f5234dc7230be118de0cd81891f0d188637580828ab3066c0d081891f0512ae3188d78800b0014456885d09562bea0d1d57b034206a4764400f8346003c74b819d1f65068e8418ec903463e2a255c5310c6d0af6014810e850f05143f2400f832e06647794005915a217442b8005001e) (ReplayFast.packedGroup 6 0xf8c2d84b5f80fe01dc28e45b1981e16c460f4b458f4e1ebc4164297a2a6437c14b8f088de31bc43778082962307c4b854ad3891a568a541c08917f129de53b80d501a23af253bcf3d01b639fa512c71b0e461e4a15ed49d057a506c96645a98922279a281c71d0e4a1e4a1f1c5ad0b523052022c045007e3d32096c37102590a0e04b87a70f6a1ef43dd87af13364a8c04b828324c21ef43d387bb0f6a1ebc4cd86790cfe58f41b58d852b824f345698362850749843de87a70f761ed43d7899b1b120a0c43291a7073653249e642839b121ca438b95ad042a1c7c42f9643062e22549e4879300f6571204bc503012d0a061419642820720e41f1830926561064160855108fa2a0c9f0409782060a0404b8afb2aee08222b8ccb51a0d0e7e5128b2085030a0457d435f811a2c42140c1030502082208cc11916bd0a060818281087a025c29892532d0a58f41af8dc51b02270c432839f263a01742b890a1033e3c2a4e1d0a7033e3c421afc10316d10a060bb817b012e2354a7e828106be0caca7d820f168a0d8cae092530e36515a1afc0970206082446a817729fa0d7c43285310fa235ac1cf435f86be494a251c1731a1510f656283c917d5025e04b8afa886f3494684417399b6330c5f58baf02de05ca04bc4370206128c104878f087a4cf46928d0910be145404b824f138622041e48ac48947040c1048103086e128c3c79587095234941af8d091b7e0e7c53b949f0e5e1c6ca2b8d251a121c8c24c94310156074403d83e92ace2234ad380c5198631b46828c2f2a3a34021afc31706bd128e251958704112f263b295a719f5285e1f48a16886f10dc281cd7f15f510de081843716d205ac081850296d3349442f8d0892c3292c20c47c38f0e1062281cac517d609dc5f58d0b1a0a2ebc3a5851a886f2bec08182090bce1f0c25685030ac64c9408f89610f3e10dc0bd88b3110e083c209836292c30b041ab81c908311f0e57d8d7f0a06182408187c3061205ac5f58b6d1a162c7c1e391ae9253427c0cf8f088f870b040e4841912c20daa281cafb2a4e35fc28140c5818a30c2281c7c32862040c28182088caf469c05d4503895a023499293bd038618e40e4931d0cae106459f8b69013a26ec3b7892922ae45647b29155097e140a5b4c09d1376068449447c38f86549a574cac507962db251ccd051a02355c3628cfa8f87040c10494310bce1824081863903921f0a494d0b1200242b47a58a388f8722549e48077062a478420c8dbf0ac621941bf8d090f8649cc3a089290f261b0c685961f100d28e62ba8c4c8caf03bc05546559792195c32c86551ea20b4483e49138ee22da2081c10315f5209e3b682f285d71ec42af422187ba4752081c103104e0bac2ac82211027244c21ec5312c790bae4138d9f106e3714ac385f10f521ec42ac835900fe01dc2f7851c8207209c6cf85591026040c59f94d08207209c6cf85591906088440988650f961e3c0818da5055e10641f481951ba508863e58db3012d040e41b8125024e009c012801f020a040c03f807d00ee17c440c843d0156574c17582209027367c4138559190621943e5878f106e14c4ac3839f14ee1c6c39787230952129c409943128ae247457481d127b201ec1f48b6928aa22349b5935914725aea641c8371b8a561c2f887a90f6225bc1ac4b8d823a268a53bc5ef106e14c4ac385910e361c8c409855108020c2416f81d0904f29dc6cf8d7d0f9621942098b3f104e47746df8c83171935f66cf8a7710ca0e6c8ee8dbc9aa736dc6be4a779afe354c6e6841918de29dc6d184af1b3e1f2c31c8dcf00ba13cc6f1cab307922f626e7cb291a41373653b8dce97932f246e690889b8b128c28a4d539b3e371453b84af1b4610641848315238618e46a94ddf878e2f626a9d3c900ba270c6b1920507b6354a53bcd9f1b8a29da6e9d72d0c062c3c5ce81ff17bd29de432841912de225453b839f1b6137166e28dcf839212ba587c603161d28e66e7865794722f2432b910d05a23dba641c1a70342320a6e7c7710cb2373632a908a9b93181462048199032203c3e04dc59b3e14544b788952d0a36c26dfc5310b2136f644a836a8d331fd434c4da39b46195432b90ae96d32da48638655219536e67818eb706e63bba4e6cf1722d245cc4e690e69b6f192432690b0964f054c5934db5939250226cfcd7f1b3d36ce0d081a90caa3b5a6d8d3cd06d510d614483e3086936beb44949a9b53123424384289b4f08341b14da586c6514c3df899f0be1368e8b58659216136866218601195917ee2fd8d229b3f217c6cacd950c0a36765e88d9badf2310a494c47d0e0e4f22403c7df2882201a1afc741106e1c8c25393f70aa2344c494807719764f6499285610f4a12b41af81209b2f2fec59981ff178536560628c449b2718146214d8f8b5a310a6c6d46329b21e4a6c4d439011a4f2a5f1c7e90fd62e7a5e5cbe30bfe2f2a6c2d4f72a4e0daa6c1c19f213d3606787819f214935fe0be878e9afb42cc32b91709ae71814610439f8fa24c921cec39f073912be6b984ae9af701fc9d747cb8f96195c32c91609af30a040154813a94e03fc4094d6b945a52bc21f44af9ad612bc86448138ce6204c4cf4d738c92193432590c29ad7195c32c918087a30f440e493348f97429432a90a28f471f2c19387a29a4b))) (q (q (ReplayFast.packedGroup 6 0xaf2085c03507ca035c1fc810b087a549c4e18c3312fd042e01a83f9103620440e283e501ae042c9e6948f0202174408c8181002e023416080f719f904662a9883724a60924a81899e821700d41fc83e501ae042c27e91a726d61efc086832b0232202c8de85d70dca123c543808d06d5046606b8035103607141f285d1037206040468d70821700d41fc83e502132b7c68281571879038636e8c3d0255009e01a83e50092070409e949f03965a94013801f021604241fc89031022206c56f96090dba0a1a01ac8250069031e6b681d6806b217c13880350926502201ac82901ae558406388b9006a174c9514035818e20e41a6827101ae03840ea81d7238204f406589c9021604241e093ed0e4a1cbc01a84e081c3035cab080c711720d341388d3f02ea05e4b24893f01c226c42eb86e5063a123c1e79381292a1efc4d687890851038665e85d10f3e097c0418c6f04ca1034a4a881100561e0caac88df0c62523c5748227139d031e1a68cbd04e2035c063815b0ba605840ec96491376292c20680e106c20abc38540e195be0464724870b09b6137c15340c7869a09c406b956101c207540eb813d293e03a4063810b02124eec19c85d125450ce63cf8083239a2ef436481f481c30d3413880d72ac234fc0ec9649127e26ec07093cd0671046656f915b20423f348aa85790231038640085d10f3e097c041843d048e09942069157213e43f481090df22ba44e424080e1008600c4945434d84e2035c1a681d503ae056c09e949f01d2007c066830913b10e4e2e985d1061d0d36138840d01ae34fc0ec80e92cc20c241659561069a05841b5434d86121034165830f0ba236c2138c825105209c219cd431258d09c606b827100ee0ce4061893f2afa075a19cc271237a01dc06b881110be2ecc19c81d503ae0e7c059834c867309c403b80d7067203ac6b6433984e201dc06b881110be10645d9956110020ce441b88b910e20aaca1a81d901ca03044dd92c686731b746828339157a096c69b913682573304683857102550d3636e8d05147a32cca1a949f1b96060c6c5427184e22bea19cc6dd1a0a322c55e833906e234fc5544339990e2af451e814f0726496c0f042718412174c06b95610ba2020c408885f08322ecc41b88b90a620ce43e0839f02ee0d3413881f711a90eee5918197158d0e7eab08531067220dca1a81d481af105406b4091a79202ac04885f286731ef44389608857b33046838bad163a31ac3769198853731945124287a2c630f48af869b1ed5035e20180d684b33dac89f90272242085488140d784b237f406b4259926e035a113c571073e25f414d8b5525564a8426c421581aa0a1a071c7d1286902fe90480be81af035c42d80d701c608540ba817902ca105c2078c6510be2894a4a93fd0dd61754244848f1a8908560b28417081e31944e040e3886e217c06bc16501c6319406b412b97d233648d68b1c81c7001468240d783ca119406b8c9701c604ac9fe84f90baa122424788cd035a031ca7c8bd5081e263a095c40f01ae119464b80e3131e525465e81e502ca105c408881b025606b40bc84e3119a00ac21389b10c6247845fe412b992e263ca4a8789249a07940b28949238215141de83bb0e3a1c94b7d84e114ca020c15e845f1a91038e432840f08ca035c64b81e51022206c07181ad119a26c4b4284e3091232f402a810f2dbe1ad4273871b155d038e40d8811082e119406b8c97197a07940b282330ba2020c123821501c6076ca1a87210e56139a071c4bb0366032c4dd915d222e455c89c902109021dc40718041028a297494a40d788ca103c60f80d702fa263ca4a81790dba089c9fe86eb0baa12242478d450e361cbc39192cd077247ec3d983330d7204aa113cc1f01ae05f40bc840f08ca06ac36e8417102230c468288391966089c1998058844f2af43308c5906722db2095c227230a3fac8b3915106722d2206bcc1f035606b42078465082e055c0018c31087a0a4c04e89bb1eda45b48ba9129191640ac06b8259090229746608bad02564842618d15b227e30f481383711759307e20781e508ca059460f924f131e0ef409e828f019a076a60fc865183e08ca08cc1191909307e20b8465291a103c0f281650ba2020c10a8c1f2aee1b7260fd15b187a341c5f483db1759085656f843d042a13f4160949f2862076a4bfcd0719821874635446588ca4f8c42f8465126f124c44b4297852e445a29ec531106e24dcab144658376059420b8c6508ca11cc29e8a5b12fd2f563c48d4494b7001442d8d0492ff19144328a2512fd14f623281b10c7614f24e0c503077914f62ea816518ca105c4328a252b0d1366b9a8d0288cb2bec20781b108ca51cc1de87bf0e5e02da232c4650ba208ca232c63910be206c408885702ca319420b81e5081e06c40dd8a650a62119426c80b688cb14f45328531106e059452d8adf087a270412484650be330542f849c186c213f444680830d7e270252dc9bb222e45748ab8f6522aa1dc434dc4bf18d514f653285310a79089e6848bd5044d14f6176804b296220dc34d853c88cb498423286449383296c51a89df14d6288437689c0982b20dc38d87231239303e1308bb107492fbe45d814d1f2d2bb65f78aed058118063d387bd0f76266a2d8c25704b245021f1c3e30c0232242d68da087c7) (ReplayFast.packedGroup 6 0x1b2cb6586a3173d0e7e5b6863b07da4d1458f8d050f920e7c5bf968317e90e7e6809293175d04661ee8118869b10e42b2407580ea0d3403a8afb004e0f948e1817d0412561c39784a9094e0f041989249024201a45b89602807b12a4253803d00550d36ad88afa857b05f492a42af87ca4cd2118c735046109fe27896fe84e711341f741cd831217920c1c3230f9220ccaff417f82de56fa0b9c6cb1215055e3d7860080eb2da403a40c5889a590203acd0b17d601d41eb8027198629a468287e92442265449180c5078610f456f83e9095a349413f80e102e634240b587f507360e7c0e6882d19f6224c36182bd0e660d8c64a81fd13a1031603a83d71a0a330c3f49221132223b41f48b1f198a2eba03ac865018a2fac68282af0306055c304874b107a26444768cc31a0201d45d783db2cfe05cc562863918da242c36186c502fd01d615781571a02330c0c186090e9620f44ca8959129e248c56f8b6d14460c8c1a68cfb0f9e01d43618baf07b64bcc0b988410e2218e4a548c6d263a11345299155081a449203ac609107a26444768995129e242c3528c6d044a18e498f8cdb04e601d21a6c6c52dda1ccc4cc877518da2b1417c80cb2ce10abe0ab8beb039b34145f187f50c12009c3a5883d132a0d341cf8baf19f60f6c193873302e618e463682af01c2073458f42af8ece0aba1cfcb3f05350d365f186090e9620f44c888ed132a1fd456f8baf25360f6c0b987011a8e18e43b38c6d055f08c46174221a21215cc88341578442055c56f8d0b087a330c6828beb175e3404ada8995129e09fcb59966f18da5bb467d427f9472575c6ab41578442330c6858d0517d62ebc68087f10e960f6c19392f32cf64efc3888ac5163e0c24b59815718da294c894422781964cf433595eb02ee25bc2438897077d088611382211a0a0e6c56f87671a162fac5d78be30e964a6c1ed92f32c4e09cc46e83a08443089c3b387f515fa009c157843d15be0c2413f937d095a088417780c1105a078c11c8a6c855f3414013829b055e330c6858beb175e325467d83db0f450abe013829b044e1fd43e8882d0d86342c5f58baf19f61d2c53f967b0e66259456288672d662d42113ccc3044e0e6c56f8d0b17d60abc58f422793761fd433d80270536089c1e18adf095a20b43618d0b14d234140b98cfb01c22f8c41b873302d6224c66382bd234e0be4a138220844f342c5f58b1f175e089c4f942bd8fea19ec99e85f313021c8c34c953b26250abe3f484e916d90a6e3fa87cf28c10a1ea4f89d8825707540eb949f0255009e52d8026849f127c4984027804e2bea06bc1d109ae0752013c2af050e009c17a86eb01ae0af414d8317015e093c3c7843d11010a6e01385d5057a035c157828705ea4cf4b0a829b0ab10af62068027050e0abc17a80d7057a02bc2ea82f5267a5854548829b82c20a6cac342af855e0ce60be8afa857b0f3c157c027086d0a9e0b08d390bb90a1e432802790ae009a138c3e50a89009e01380c484cb498457d425f907212aa0fdd5091bb1060e3f487e7197d009e42f8026820b0f745db8978804f009c10440e38f6650d2013c1fb004e182406b80e307ca47042a281050c8a060c6618227105e1fa46828cdb175e2c7c5b68ac50a4e0f7c190827505fa210c8c58993044a08ac1e28bc91a01089e3a592ee820b0f94b45854529f247043048639020a07b44d14105ad1a2c7c11388432d0e0f7c0824227932a22fc6828c2f16da5a7c56240e381c6089c1eb84a2844f009c07186450ba2174c0fd860901ae5a2c12f81831796089c0b78cda83075a2c3e885d3142e1db41c980cb05e6204439687292869038e01386090c725a340c180e307ae0fa458f884317d64a340e6c99111da065452a40e3830607ec2e885d301ae5a2c12f8beb198607ec06b968b004e18241328b1f1022038c0e894310d0e174c930853c81c7073407142658fd20f744a1899111da4a3452a425f887a1e7c1104183804e18245f5818307d22c7c9468be30395060e66181fb01ae5a2c013825f03a250c4408818307b62eba0c1c5d31b7614f40c1425f8fd218242d38129039a038c58f8695247e250a071c5d30726204407187290e3e0bca071c83701c507ee104885f03f62bea113d1af163d08861e18adf073610620fdccc302fa2fac0fd80270c7205ac30482211a162c7c3f4928d039508861848393135629ac13b968d0a36277a0fdc17d17d6035c01381c9102218e441b81c702d618246858a690fd221c44c0831f03962c7c176822518da20443e885d1105220949128419132a1bec4a78b6324264c8c68041cb92864684110402790ae009a0c1c9a9140e3b3c0c18e9c838b1dc44d741098212273a08cd62b23420eba013c85f004d00d646a92530e5e07ea013c0350802009a084c9d71db206647524027904a009a082c7e9173d009e06b80270212071408c855902c2048c082810a838b0424013803507ca0f5c99e84a282574e540fa411987f200d2085d3d32545042601a83e907ca05ac070cc671a15009e28a802702c2174c034803501ae0f941f483f91a0a042432b832b02162354070410b82ae31640cc8a3c804f20a401a83e507d2035c013810b03a6274c023881110360fe408c843d01c207d441b812b112658243dd8058825755dc9cc4119858211f444686bb1866)) (q (ReplayFast.packedGroup 6 0xd341df80c50dae33bc1008c5e818b03142ff852725be30fc33a8b8f08a61b2c2a68b4d12162d1a062cc2719d22afc0628b0304fe2c6a062c22b018a1b2c53c8cf4818b315463080c519e50efe1e7949308b21094464949705820c4c8ec823d0d750d363df87ab08fa0054189966127ba527c69f834c874350c49e48077018d0dfe1bf92f485431cdc17e827505410e7e33a8c74816b220c05a436d8fbe1fac5d0410789e2230201ac107004e00d41b696a117bd0db68d2836c820f009c42e810685df064c82e420399a2080c644410785de009c01a81070bf6060c3038d9a8717343cadb437ba512358a184c3c707922a72083c3090eda032c8d2862d03ce5acc1f485a32c9230dcab096af00aa041c2ad878914de4934186850d02aa0d0a1bcc61917450d0e206836a86134694430830902fe2cda184c45304f20d0c1bc8cd5178e358c18483b286f30d0c2ff8d9a86875b9c67a430982de1c2417bc5ff18890b561ee82d4831f127c29395db132248d42f281cd02d6063c0c98f91073e3b3a01ac02710c600d20c1d6f3195905fe5778115166501d6b60823b00e905ce5868b09022a2b82099c16b016204a40ed4035804e217401a8cd5006a060c0134035806a04cc68e8c811a421d4c1778d230d965ac490c89691a421074622413382660bbc5fb86851a3d04ce01a802710c204cc5ec8bf502e62fea099c027006a21840bf82f7089a1874912890b132a1b2c48c813318850bdeb5a8d1885df218401342d587b62baa100cce7174e1bb458b4035804e00d466a818397c22e8c08a886119a100d601a802682ff58a463e403583060f5c1f48035178e32045ff8d21166e09e410088610bf60b5467a83b324da05fa16acbc7064e0fa459b8a9307ae189c2088c4511aa1c6cb4e8ad907a65b22100c03517fe060c1f48b3704f234843328833178e32041eb8b7d29ae25e4479926b10da05fc67a88611a4617ec1c28411188a12641fc83ff0e6a38d4389417f8c2e05fa01ac18307d20f5c10082ef17ee0bdc5ec95db132625144928995118e187457c8bf70cf621845fd803517be16ac2be9595232a0b541b986c317e225ac9b58aa6806b576c4c98945132a248c3f4803506d90bde5a1832117b2576c4c9894511ba265448c861d0fd221845fd87c9070a25dc1bc857502662f42177c6e70fd2487c4c888ed022a21846cb8b33032a3312100c201177e2e145cb86e715de1874aed8991246a05fc5d488ed132625144ca87e905de0f24550886117860efc5ce85ab232a0b54aec42ef84f22e3c39a93c084031fa45c28b9715de2cf430e8104830721841d0818305ee2ffc69185fb190234843a687f103ce080467a816f093e185c0bf8935126624e44a2926b12c616cc59b8ad906120f4cb3784191a2a0dfc3e29476840334845498c8103ce189cb56841111aa1c6c24c872f0e4608041e183c915b2083cad64201988a1cd40b5874d064e080459b823b15160bbc56c9527081a35940518d4085ef1fc433d882f05ee2f643ab861d107a26544c9892306860db65f285ff17a10d0e4a2892517f61fc4313803517be148c3e3857d2b2a0db41b88e5d252d00d6313883717f62fdc50084ad2d5a1044298817b29fa235438d96c5110e2fc410986971ac200d217bc1e7022a0c9c1ed8c7d0a4a576c30e8cf11322189c47690b32cfe2b541e981a122b5060e1d087f110c2079c1a18c8117fe2df469185fb1256535c1c2818305ee33d20c1c52702de185c0c1817e85ef34845498c8103ce189c20896ad11aa1c6c24c872f0e4605ac6228201166e08ec17b82ef037e104c2068d4c840313c439a874d04f20f64662820129e623c468a8ddd122a25643ea819f07150d0e3f8869f105e0f044fd89ff17b22fdc5a18bfb0eae18743e48321070a20f4403899513261b6c36c891912b223744a288090b5e2f4424d84f114a204cc264856d0aea03542a5837906f621d433b83df06850f0608a832707b631f45bd85252bb618741e38cf11322189c47690b303124d6a1d0c86107422f1c5c287e9066a079c5e18b970eae187491289951326264448c8925128a48d4476817f177e27a44f28ba90c4e0efc5ce857d0af656548ca8129028a112436d81d92a6e02c427a8b8f093613221dfc62713d6256448a8923095a494c29896ad0e36126439788d52d8a2e3c0b58bb509e229442d9821307160be49178aa087432f1c1d08b84820b0f1c08243a18fd220bc1d0886103ce2f0c5cb8b3d25362e742fe8d110c3a48941e385231752264c4c892970c4e23b43878df103120ec21d0c861178e2e145df87e917862e5c4f58b3d244a18741e389951322349c4ac92350ece05fc5d4862724a61cbc46a8b8f04764994528439fa94e2692185d5752b7901d618592732d8253a4a1891c9116d009e03a885b004d089eb2e957505cd009e03a80270cce2bea110d32d10d218c2013c209004e0e82088c11d0221009e1cf8075004e18ec6618d05185e1cd442b8d09282e34043a486cb04420fcc1138c6d16a25ac4aba8772844334043658beb175e0c9c58f929307b208aca1483c30fca0fb411043af91e21d8c454439f84120e7c1d0cb7319b50e7e03a88571a122b7c31d83ed268a0e7c1138d0516da0e843a6874918d10e861d789ef07410ebe4198bea874330bc6808b510e6a1b2c91d89450f92) (q (ReplayFast.packedGroup 6 0x142c28386fc8187558422f86c10d7a13ac27087b10186227c21493f508320e648c7400f818a00d40078026820727248e7400f90c607b408183e52ab64b7c1f2955b03ce18b44308109001e2dec59e8b7915ba088c5ba400f8c5a079c1f2955b10c2042411c800f23824e040b5831f02562c4c58c81c5165d04ae0958d1f177e333c6768d170f92149c0c7412b847204ac0e28cd117460c341a38ccc838b149c30c9659132626442ff92350bca1c3494b87c9188504ae6788ba919d21f24b41410987ca07140078b61167a2de456e8b67153a1864b2c83df0e961cdc13a89951cba20c45a5400f8472003c5898aef16322cbc59985270c32596419087c91326264494b92350e1a07346f8400f87ca003c68f8bbf199e33b41ef92410a4e186413f400f87ca087414483cb05fa003c171830d0c320bdc2068a4b131e04ac0908c6f02110c36668838517450bde17e83cb0eb2186495b908d132a22fc0cf82a085c70bdc206913f05c644e217bd11122260b8e1ef837885131d6455d8ad51542149c30c92b707be09fe72e827e843b33c45d48ac1070a0f7c1e582fd001e44e42069110820721841f2955b19ea4b7c0f3862d10c6040c0f6c1ed0439040e5be8d23178e0e1469087c919aa1f8c29383e5166e553c68e81c502062b6417e800f051238d42068e1c851309d439b874f06421f2443e88311889003e20984090e0e004c09592fd0596003a13fc54b1325093e0cd8fda831f08ac1ef87510cea0c843f4818f12e6517c46d857906f908e63f4836c84471b2c53c421d87ca486c19f840d061a464c97d41ed87ca18b40f3956103da032c19f95fb047605e42ad845f183507161f295610eca47049c083a10f660cbc1df89ac818b009c42e80c4831f1d641ef832126ce59da081cb7d07962b62062c027006a0314431810326be09c4ad8816b031e0714293821d093e185c2f2893510da25644cb92251a422b6459b95e71889087663d821d1901071663181c5244a33d20e2c99512b22b0458c8c272bce33b2081c027006a031443183e503ce040c11181c5249e07d45ae815f12c107160f383e5018a088cb45889b031e102420683c303ce0f94b45889b10c2218c0e282f70dae186429392df0e96087495b8993132248d42ff8453181a2d2c24f81cd032634bc2a58b8e844702b40579395003e01dc54a41c599da071467a83c50512041ca94876728621ecc1db8c61169e088c5c983851d9608060c48ebe8207009c01a817d0206063c0be816b10c6080411c82f7043b1d2c127420187ca5254062952702fa05e40ba886110c6079c10093550e0a33d43f4874b24ee09fc41e865f132a0dac4ac966323c2477403e80690832087401582f914961dd497d86c30f561ecc46f926f2646343a13fc17507ca52540bc9561005605f43f4874b24ee042441e9663294e47848ee82b5132a076403e841905124bec4ac82e305f21ecc3ba945919d214cc36586c519c108061f29495018a549c0be817902ea218443181e7107233b410081c50cbe0dacb3191e123ba01fc03484190056292c144876725f60f04539420182fa071467a817507ca52540bc95610056549c0be8839078a0a243b392fb04021eac3d987bf04fe104c19e83b78c3a48944ca83a58462309a19ecc61169e088ca3f8b9284ff1d9c20c942d23ba098435083a50aca01fc1e04103806a05f40b58027018a218443183e5078610341db8103038e063c13f8239067a041c332824f05ed09fe67681c5078a041e3b382f2820700d41db840d0786009c062817d02d6218443183e50206063c13f823904fe0cf4a178665049e2b646228c81020e2cda13fcced038a50bc1e24103806a009c0f380c52a4e05f40c7810329ee4b2c13f86190c2e320213fc27f0c3a30a43038c8e84ff30043038c46831f32e42ff8c2082070f940f3956111fe10340be817902ea05ac062886110c6063c13f8103047331ec6908757049d040e3c1802b076e05ac41c833d285a1d9c11c91e502061e943ea87450e6210842129323166a2f4c03f881e820752743c1802b076e20e40818cd2867b31e41278d1d188a3204691849d080d093e29392b70c32093c1fe427f99da0cf43ea827e867b1e0c01583b71072334c0e2942d0ece5274081c6b10206237c3a287310842157a13fcac119e22ea45b394a519c5088e60080a3156107166748cf518c609fc613418f82f20f940f395610f0623fc1db8409081a0314a93817510c2218c41c82b507de088c66987ff038a2efc5978c7b1a4218741ef818e838b07149ff42238faa088c19e861925950cf656c8c4516fa3204051861706790fbe1e1817d018a218c1e28cec838b549c3348103056e0aa435481c4878b2b0458c8c63020e309a1e0c4391a190ad6a5391e100ee588a081c5cd291e0fc468682b4818b21841f281e7266a0f3c8e0834d018a4f2408140c583ce0f944309335079e0d349c091c110c6031432f87bf0f661eac0bc9495131e02ac1b5966323c229cc516807d00d24c7411e89ad08721bfc35f838b10390d3618a8688818b218443181e7018a0f949c091c12ac226b43d983cf292a4cd41d08201069a0efc6678cd119aa2c4c5d18b61199a1b2c28940c587ca47040f383cf266a218443180c50403598c1d0836a818b079c1f29381238255844d687b3079e52548e193350742) (ReplayFast.packedGroup 6 0x4048ee83fd0ad6191c3158861112a0494462859d0f5a1ff42af926f07e6391c37e84d303b22074a6c83e907ca1004121965701a633dc628874304fe0edc22984831006000480d444b883a0ff46de44238fee21921fec41d00ca0ff44308423294e53dc8f089c50c7e2d7a211c3fd00ca218421143fd819a21941fc841d00ca18ac33495610896529c09294f7020251940ec859d0f4a1ff4937802b09aa0ff2225c41d0cd2112c03293512589112e032841d0f5219a43d28ad7258a1584224c7d502c5107620e8afa884f2e6c4324425a8620742211c4d1254510862c58580883f1004ab0879e883b01943158671082316ec96243f1898234f20a6c0eb0459051e0a68bef028e3dc21c8c39120750f1e1b683c680af0eec02b4131826229c41f844078416020a16acb8105aa2f02092d24b02490ff6014802508ce01fc09043f3a4961ff4b5c846700fe4782116c4d50645029e20f81632a0608b4a578485014e00aa1f8d0990296053c7cb43b7876e447a1f7c5cb0b92020a1e5c6e90c410f1e36990a2878b34245b78b3b022a2d021e0cca51ff90efe9e4834d2a4d0de689d9023223a0de47b343b7a27a40947b4821522010e960a885b687430b4c7ac4391831a3e2a1bcc21521fd00267a48fff20ee0024841436d86da061c0cc8f8686db410c0c68f94819b216c066435ba122066c7de40cd80ca5b4c03283ed2c9e0332190d1ef1951033642e92a300ca0fb4b278065019a19041f693472cea217490a835b06da4784190800b1aba34121b6c3ed00ca1fec3208c7103ae529c0458a9086b7019432083ed268e59d442b87fb06b647841b5808d0116076409d818128ea0d349e4435b80ca190463894a70ab10d1e29796b72c1d0cfe84d81971e0904de021803f1ead04960938125273204da066c0652da60332198d4952d5d0c8e243851c819b100c42e80cd035601943fd864110a61c8cb1b8afa819b103c0328641268e59d442e88570ff6214c39280cd131e0ee409087ab0f7e167c65085a50912159c2ef40cd83ca019411987fb0c82214c3919281268e14bcaa5859f0912119c01180cd03b6115402a43218a5e26742b0430d8b3a4b542cf848b28850c26298856284fb52647ae427ba27e5a5489e42318c062e720c1d2190e062a8a095c4f3171103163028bce80cb060c5b0818300ca04ac06282310ade2d5c5ba844d0c2218ec42d885716f22dec00285ad0d9645fca00918684630fb49a2863b0add060e09580650306031468d885707da18ec42d9345199e333466886cb17465b2c4c289e11841060e032812b030603142fc88570462031413d827d25a6031430886470c76216c68b8d1f089a16b428a8c4109de1144235917a84fb0314301827d19e233a43e485ad261d09f631d80050ede031413e87c90b5a4c3c2288c3e84fb18ec06284f30ede18443238bfb1a3232b41e3844d0a2a310c8b1917b2e060f5498e86c30a560e2a13dc3ed268a18ec3594231818a215c2fc866719e21f242d6823119d24c3c96942318cce1d8c3fc885b19da16b43e48611175225dc1d289848307019409580c50c8e2b2c1f6863b0cce216c9a2885717b231ec63b8c7d10660c8c3a486cb0f921a8c4b4816d92da3032032c12b00ca5b1c062406582560194198410583062f7a032c12b018a0c24032830d244a264c4a28d930f9216b44bb80b58c0a2e3a032c321061201945f0885f078e0c8c0958c5714822914062864725ae333c279810525b2333492b8995132224644ac88ed17461d5c03883db25e61c041d6871104fa09ec3bb816d098a132422580d5016904163ab8323078e01c45898ccf0fea2e8c3b395b5132a08c4610407187ba1abc52a406586420c2419f885f025601946e480c480cb04ac06286130fd20d1c08296db09e6265448c894f12b218140328757187e2c04226943724260fa42658703044a02c4b35877680cb0314b6d86130fd20d1c08280710fea26544ac891909e61d5c4008a1514322c041f4876706b630e4ae5806524a21ddc55686c305f24c8c9be84470162132a1adc6e326e6293498e8cb10ab901c63fa96db0c06265430980710ece08c460b4347818a18145e8433f82560c3219ed2d111e10c86095830906420cc66b980c486430cc419080c507ca470c186885f0eae184c91289951232253c4ac8dc909e61c143bb82f9067a113437b921309962e3c112822b01620bb4580433d8c0a30fa190c32106631acc0624321818a0f94301817d29f21fd433d80c50722260419886051436268a186d6a301890c2609580c50c0a311217bcbfb15aa347c5998bc314163462171c60515490af62fc8cf0851318142fc8c2882ff05fc57c4071961e1fa43018b5b00e22f7a01cc2d1007109fe13f8309168509fe1e583c7154d04ae13f86b3025509fe09586030c0a5a1460b413f827e139a11cc7150d2d089e1f282bc844759e44b6421d963633ac1158baa84033bc40cf908083db07b40cf81891d7907b681d81931d9106760ce819f040106760ce903c839b3efc0cd9092838b5a640cd819f1d3106760c98eca831f56740c3819d1d7904ae013810990ba003a061c6cb044d003e0138035018a003c1f2862d03ce55841e6898f265a0a3c146802b10c21cbc39487250e3a0ca49c0827126be20e4ac880c30ffe18c4110835b0846109c2c284e12232))))) (q (q (q (ReplayFast.packedGroup 6 0x17a20b9d26102e5061612a837106de3ab47f781851ff1095612a83731dd641e40c2904e831f063c4114153828a054c8024255a0023acc0c28ff284a753140ab94f704a3532c67c414b8296332a127d09306e641e211bc75f1a2508b65fc8a83010a3b1210ac6050417367462241a596ee3e4c0d28ed2840b0bd405541f983363a320ccc8210722061c0cc8f8083e7095c12890d883df002c00241eb83d63b140cf904483d706240c98ed6839b1cb416341738e724a8a0a4c11b237105064a48179005502ce059827c824f0b4c167814882433f6c0cb90b2822f02f4aef40dfa60a0ee2016c02d1a9a40841b990fc80eb18543078c6080cb05cc57940459cfa2a0c754400999e6183463f400180ea002400080650802105c2068311062e55840228bcd294e53dc080948f056a51942ce80d7233e49bc066c80d030101160008009062e105c200807503ae4e5402240a1a132067c781407580ca18ac01bc63515f500b66a6837106de4032004c065024e0284397963b0c6a569400080cd10c6002401680370806103c0d685510ad209fc0678f09034a3f3201bc00900ca000409386352b4a218c01680a10e4e1c8c38d963b106e03341b5812107f2558496388d500ea033a016d19f294e53dc8f0948f1af6167406b8af526490026000885f10c6019409380a10e4e58ec31a95a50a6e1dbc066963d182a50c444a8501052601dc38391e100120fe415c9273019e073401b802d033619340a780df1f6900b6016864b215d00de067824f006d033e50889ba806f42cc508802c8013019409395a501421c9c60a807723c2000431a88952a06235442f8707019e1404a1885372c7a218cb1d919f019a4fdc1a681ef0382050401b835b04b20de408b864b033634241e28385001100de0d3957315be068401b86151f31078654f8c9f162a186c590417f881210541b5414b833e066c73d414987763d0a0a3cef5033e421209bc17f166d04c66b38436824f00044318afa822f3ddc7d58f2d042a3eca07bcf751f520dd47df40dd867e3f22059c2cf074101be1b7901280bf43f488b82d11ec9015e17696c12729014e45d8146805b0f144dd89b48003033403280010c6a00b405095a500a6105c2068057294e049ca7b40578e4e2f341b583151829014e00080652b4a00b406680572d3606ac0f181e5082a219405087230c6a53f48cf85370fee12cc268822d0b4a23542c485c907de4b9c11b805280af000403295a502ee028439387230e5e1c6c016919f0a2a58ec41b80cd10ca1fdc02b948f1736206c09082c32ade1e8202bc7f70c6a14dc2cf84af294e36fc10440458802105c20681d5294e07d201bcddf16ad00b60328001099e18d429b883703ce089c430920d2b4a53f438d87230e4e05dca7b8121052600dc02185c30b8e19a4ae1841f008a0dac15b802d116e0aa406e840907f207140a0956104ae55bc46a821103de082c2f186ff084226bc1748c532a0901160f38065000218d441b8227241a1c6c3918727099e5694a7b81210a6e00dc02185c70b86107c0bb88612862540c60a81d911aa01e41fc94af03f2178c37f93770716155a021c6710b3e57942ce4037800220dc03281e70c6a089c906871b0e461c9c26795a529ee04840bb94fd10c203340248139037e070446a81eb00ae170c33493cf2b86472c3cf8037116e03dc203403780ca4834391872f05e620dc0f38635044e1c6c39384cf2b4a53dc090829302ee467c3238c15077e01e438382b9008a1a042f186ff0f42095435c94ad008600dc0a78bc5029207347e48d1f05aa32aca2840438d024e9c4df805f03c2229c02188d118061b54183405f937e42dc4db80b300dd01164df829300ca5694a7b919f0c6a011401b814f130e05247e08fc31f9212c425e841b086100de02f83b5006e4b2479283011f2100de0a58117039a00dc4a98b38808b0194ad294f7274e26fc14986350bc215ac02281e11142228c453819b127622ac09b820502623e9423c8fa2826f23e47d38bb90c3d04c6102925d007e3c9a022c9bf216e0114129925d10e624f4455820520e60fc430f412187aa58341b540578002019431a804911aa56940e081bf099e53dc90687270e461cbc430822703ce191c41b867115a622541b58343258e00b420483d50552034c17981c502620a4c45b888d04ae07cc108820b00ae178c059859308de4db486040b395ce0ea2021c8a3114a22ac43b8043007e04dc7a993e71e510006059800100ca328ca5380cd03ce048431f8127938a2192090c001082a0794059815d024200640328ca30a5e529c09387f723f216fc2af85a1105a0f2c90040b380ca049c26880b3254508b63fb859d01ae0c3402683cb1059049e06680b310c9035e3d287a90b3d02ce0f38001819a019420e8001076e0fcc059824101ae4e642df886481af03c4a5380d70b3a08b40e940d781e2529c31f91db16be048429d84230b4102cea53812707f2074406b80b2824f529c1fe80eb045a02e45af851d0242049c246853b0b421e942af43fda94e0fe40e843f3876e000406680650ab2109c20e8001076e2a44a67856125450ede00080650c560edc1208559294e50c40e943b780ca18ac00088fb00ca18ac0008a9101f30fe4a1881d68003107422591e112de112c8f0807d00fe0194a7b852f0a821074a4794a701f2) (ReplayFast.packedGroup 6 0x1eec34740ff8b8a2e6a071c5490a9e361a06fc0e70cf22814514842d146d0036006886100a71c9c3dd8051816e2bea006c05310c2039c21587af0f761ef43da87170cfe037c24980e3001a03fca628829104a0cdc1b18aed223201e4028400d80a6038c0b080df092621845cd85d701fe531408e813d01ce19ec33e805310c22e6cb6f80e302c2037c24985d701fe04b423894c506ba0d5421587170a8200cc3948679001a539c0a18825066e0b14627817306a6057c4398901086505ce0cf8d5082bf039c341819f1a6904b667f8de481ff037c07893c910c2099206fc05310c2038c06f85bf0f9a099206fc72701be21843dd85eb15f5037e33d867d00a65b7c07180e70856057c731886110021ca43de88290002009c09680ff01be0d8c26e81c314fa0724a73879923921f6442b88611422009a07fc0e70856000419a80531052038c0af8e63100200cc33d867f06ba034c07f87cd14fa072400694e7028615043cc824512b605dc43a971511d2151c1ca8e3a825b218401380e310f2498435940e390c2000402987bd01c62e6c8d340e384a2000402987bd0cf219fc071808d10520d9465b836681c7014c00087bd0cf219fc096882906ce0ae465b9395043e007c03e80e282bf2094029411784d20d8a029c15f168a014c08b81010f6a055c091885f296d057e0298117073647720a9d28706f64a7a08bc8610f6a055c93092a280a71ef402981170002103c1b24117882a014e59688610e4e1eec02985eb2545014e0298251112a057a029c25102be023447a8b2d10c21ebc3dd80ab00f6014c2d0972f2545014e128815f2a4e039c04680ab2a0603bc50e807b052623d4029800d02a611ec01987af0f7a1ed433d87a725e2539c0b9882d172216e408b921082e7217cb88415f90c205ca0a9cb951bd904b60fd95091b5606346ba41178fc23992069c2ab1c41018603680670a3d015e42d800100ae09c402b8007012e018205dcd09040e12e2050c01900d2048a030c06100ae061400385592a060a0c13e82f5046e191204bcbed1b5a06546ed405780c2001c000805703920f44a3a405780c202ec02b831718dd015e050835f0c6a009c41b8001023e02340e381c9000e10641a58153040a025c02580570caa271a050c00701420c5c5e640a1800e00040469557095a159c9de8563038e072420c8167014211cc38c87210e5a1eb43dc88370f260bcc1b496af262a08a2050c08d2aae0004256856312be02840b387b30bba18d408b40bb9b2a02ea050c56312be059c12c406190b6001c12080a10826001c00084ad01420c5c188812d02be086c08087c30efa1e340ce8363111a018406991a9006e0a0c02680690a861ffc15a4061ae162c44a4a806081a700042568b830afe034a0cec8af06560ca4148806082bf20e40ce412d8802028600382410002001c0e484190142086c1a5947315f50286003821b0392106442d95c10002057c1a5816b038e06740a980a10a0615a40c28609001e033cb61812c814304040038001095a1de43bf965700c2179c31a80a10f820a0c3ff9325003a14a46c641538ef61e143c58101000e000425681532cae4c9431a8639056a4c7414187ff0096150a10dc00706d503fe024825101fe086a156c06d00d65712155c189033e34aa0bbc0e7085619e46eb8d912e5212d45828dd08287050c6eb81451b21050e0a1814f1b31001e003894d10c9001e00083cd10b6061400382ab0002216c322840907a61ef415b82ad06ce49843d787bb0f7a1ed433f867d000212b4459817700d21bac4cd8122856f001c33e82ab10b6191433f9261116601b403385168557216c0008639079a04c2153c76125fd001e207800684ab2b542d68aba838b14c499d830881a7034c3ff406184aa595a003c1c500c20004003834f04fe12b4153884905561f0457d88130c6614c415b8208854f0a9c57d42b787c607aa153c635004e00041e68d9484b315fc2ee420189ae1452030c94d00c1067641b813080c3219400083cd038e01841e1840d0339071641b8afa833b2bec0e4856902d6182431a8027025b181412c40e387f22a52003c27f000e4e54a9380af015a007c03b83f903a200dc09e400780c22a440e481c70386001c31d8641004e10340a592c705520b4c42682f30bd9025625680e280c31c74392872d04fe58344a68061000204b41aa83cd04fe0fe404a81858c6a04c204ad49f004e06740e88095030a02d2050c72d0afe02820a9c57f17e50186000812d06ba0d3c1aa83cd04fe103403040d382c211cc57f86bc80c31cb438e87250202595c31a88650142000425685e70f82009c0e381c900c2140c06991f305d9034e0678da281431c9438e82a680c321943b781c70e5a1c7439281012cae18d40138639038607244578001095a0cd45f98d7b0f164f3403093251b1a00a414882cd014208040a380b506e23abc0cf8ffa814302843028c430c0a2f4408a8c448143034c0a980a11ae618146c7415382a607e2096ca910392071c0e18007881a21943b7800708120712003c14b258e0aa4169812d04ae001c5fc42b58aaa0d620fcc257060a23941c64153829e054a064c0c923bd04b61548257258e034c0a5830517f2233c0428899025a07e4755427f87a6000213ec2e105ea17c2086c7b9021a595a12ccbd1188a46bc5804255906e)) (q (ReplayFast.packedGroup 6 0xb7e026815708d9035e2ce80d70a5e5afc98b42d5890e501212dc25704b61dd2142c439050900ee103803a850301dc14042cd8f4a0baa14cc34f02ed095605e95de849709d417e88a8845b03fcb6e420f9a0a16b468f41f9861659720f9c04925b906f63fb8236837714dc4cf922682cb0594084c647021105966b98c18808b001c02240d18fee1f44297817681470cac1074085a276417c88e80fd2045011642d8001059a06f40228741062e4cbc038885f03624d9416784ad026204d431a8b8d038901c6167891b0c6a01440134045859a105c00082cf059a011402581bd03624d940dd860905da246c31d89c713d6280454982d5064e01c2028c605143501161668415059a00040de81b1036e06ec0289397082e06a45b28335010a1dbc0228087832a3b0a022c257008a03f40a2837114ee07e473f40858ede059416f8085032a3afa042c19101a20214828829905a6232c1814051859a07940f18051272e217c0db81bb036206f4167876f10b6105c57d86350146415c77d8f612272443c0438bf90b62092c0f986f123da43da051d3970ede000419a822d01463c247588ec101fa3bca051c001004e4d94051422da23e45647b482570459028e12a80a3041507e616981f885bf3cfc0c88e8682cb3bf40c8905880a30b340b2885f059e1054028803715fd014642f82cf00a200dc27c405180020b3c16684ad125a123c24996451282091c20b8a2500a10b561e489bc859b0b34167c62f02bd0b3642f8056850b0a146bc42c7975233c4ab28be485775c2c1b1420f841e0d8a15bd49f06c909ce297960e821b1fb4139400d801a043204ac00d0129015e0068056856b0034210425f801a097a110c00d04410ab60068dae8557003440c4291801a2752140c00d123909f6006943484d30034aee4265801a2e0a12cc00d2cad094e006891084a3003437c4247801a0b8202cc00d00b1016e006805a846f00343d04229801a22ba10dc00d05bd081e0069552817b003405e4205801a0d620fdc00d069106860068592833b00349c7418d801a50ca0c2c00d130105de00687c082e7065c78a415f8c8e18ac0074157804600a4253878082a30c8468f4143879a19820a0d495028104b65fd83c915a904865ee8d1c819b0f9413883cd02f20332076c64710aa003a05fc0af2b3201e405f40e784c6062a071d301239e106205fd431015a02bc1768021017d037e0908f1880e31d64038401d80460072019c07f0065034e1e7828081771fc44b840ab8ab6075a054c7d11209007600e891680a72f342ac403381022b6a006c03300a60032019c00d0cda1ed40ab8143001b003433d80330096013415680a92e6629ea054c03301be06343048067002e02ac076403381be00cc05d8739001a039c21587270f761ed433c80a901c634c425b81770bf2034c12981a91bb2001c1ae85eb29da308a071c0df006602ec39c80a901c61934076c00d0342067c6a180071a9d038e06f800d01ce1c9c3dd87b50cf205dc25b85ff01a6094c0d08d4306ba001c0af85eb19ad00ce0198b90815352ec132403381c603b407180df006637d4071812d04d219e4006867b092e55740738de909622b3c06f87290f7a1ed438b81512e460b1455580d304a6192c1b180071be500ce43d812d04d2091c33c800d0cf6125caae86f50ede2b3c0a880330cb2312a019c7290e2e0b146aa80a901ce00cc5048aab033e5c646a5814f08f249fc0b94151801a19ec33c86f502a22bea0bbc00d1a1219e433d8c2b0d8e30b2096c00d2e39038e06f87b502ae038c05dc00d0cf619e405d86030c0a05da071cb91001a110c3da815701be535410440df81c604b4334800d055a013402480e70f6a19e46fb8157030a037c1fb819d085a29d20cec019002e003433c888f145e1b1c515412d81c604b40ce95031aa9067600686790cf6284c50786c7141906160268049001a0ab43da81571bee037c1fb804b0cf6284c50781770b564e8a096c047009a1394073800d055a39cc6b784b11c4a280a071c0e30cd2038c33d867d025a5b7c0fd8410825b0e0407380e3001a1c7c39386790cf604b46fa8de91bca12c432f84e11be612f46038c050d8e302a096c38101c6191c3dd86790cfa1e9c0ce812d0b762dac43185410152039c0c28d55096252ec0c48dc0830b1c9c38f84e10f7617ac073842b1cc6003433c867b030a39cc73882bb183a302430b8c24830b003407386790cf6061415d8e6d1cf2106cab5891f085d04b6096819d8cbe038a0c2c00d01ce19e433d84b102e630d461d8921070623f4a088e6c82ef003433c867b182505ce258850482a3498438f87bb2c7a4f24077815081c7218c0714151830a32ea071c647001a039c3d787bb0cf219ec37a80e302ee198c10289ed10560b942b5859f02aa06742868df51cee091c054847b0a9205440b9420582ee198c07187af0f76166c39385eb0f6a055ca86832528e232220fdc7270f7619ec33e920d0c4a11b20cec00d0cf219ec1c541778ce21ed40ab86272589038e006867b0cf21bd43da815701c605dc5c8418d801a0ab4026804b00921ebc3dd86790cf6483c3758325147e28d451b8a3b0d8e548cb994185801a5c6a0bbc00d0cf219ec64c800d0cf219ec64d417381ce00cc73b8d6f007e52ca0a1c7270f7604d4ac492c481c7038c073412d8e4e) (q (ReplayFast.packedGroup 6 0x1e6a030c0170f0500ae00b802a80a3005c041404d809a3374127404d87824002025c0df01ba0dc40374049809245c432d916c809319449934047a82e215c1f680730002011c0248b0b172e31f417480c317b24cfc559404980e631da023c07300024dbc9af93470f6200d463b935f0e922e5c63e8c5717b216b40238ab307d659bc112930d0a59011e365804712ca05b2023c27707921cdc41991b5102a17e44ab84992caa318a00dc7370495005e00b8051001e005c0288027008e01c4024803503ce0afa00ccb3f079a106200bc01703ce011c00b862b0092074cab081f301420134000806900ce01ac03683e5136614dc2d287b307fe0fe41b2401782be133405080170b6a000200bc1f902be133406980610036013400c8017008e0124672804b03020744142823f14c217e45274285944217e450f423f87ae006400b81810142018400d8285054605bc11f83f9078d0a1614282a393ee27d42fa89f0850b006400b81810142018400d92a514b2277411f836d0d2107e60698019002e011c02485cf030219040e9415f81a6006400b80470092057c2e781f9030258720fcc15f01a6011c0248641057d057e00d886481a7034c31a86410036219426692a281a7006c06985cf09662192069c06900ce000400d806b00da07e40d789b3079a47ec29f8865167e034a030c28500c20b3c0f3956080c3006c030864702be006c0338019002e01b41f28181006a14dc312851882bf100c00d8067008e012403683ed03a6057c28e86390c7e2424007428580360182069c7f7099a483c05087bf06c9012e034804d009201b431a84b30bbe167200dc2a30036540c069401b90b6019c00b91cd008e0a8c21a89c7009a006c549800107ca56c41e68a5713d60f7c02582851abe0af62fc800e8097012c77581a921f90a8e42f885b152627ac5008115151d0a164e38a7b045627aa11fca4909e6293a107c6d10d9a347a0fcc403291907ce2dd81f283b71d343a3418da7fe4d442b084490b3504ce3f789888207040c9c584972472098c3fe87652bee04cc513815b0106543c0998a2702b64e2c0fc92790ffa1d94afb84972472098c041850f00224e24a1d88d70faa12842528177031a076a0fcc8252715076e03f802b065e2272099c52f05464a8a081d38b092e48e413187fd0eca57dc2e3850d117902ee3f2802c816327e40ea40a5850a4cda03fc4ad110e05da039c85d2da6009c00080b10c860fb420783c32da65844052807f00e6586c3ee885b05c22cbc5fb9205177e345c13c87550456331444588f10252231cb1281d88163190c1f696d32c22029403f807310b60b843f280b1165e2fdc9028bbf1a2e2b4411583c921f902c61f696110c865b4c052807f0fca215c42d961b0f66076c1f696110c86216c42b86f52da6029403f807305c22cbc9028bbf1a2e0e2c5eb40a5816200041e980a507da01ccb0880ba816302941f680732c22000405880bb8fca0fb442b885b2c225b4c42e82e1165e48145df8ccf1a2e08ac10786e1220d02c605283ed10ae190c42d80731a3e586c3ee96112da60b8425d83c3238a2cbc5fb920515022efc6678d1715a209e43468cc50456044c3aa8389070e23c409986a701760becb8988c727f23c6444282da814b0fb4321885b2c365844b69885d0196029406589e32c5e01f413091c9018e103ca29800080e70fb432196110ed25b4c42e885b00e601fc05889e32ce628c2058c64307da5b4cb08807f0196217442d80a5882e25bc063407f81964934b298469082e01fc063407387da584442b82e1014a1cdc05882fd00e62fd45c281f917f501ce42b96d3020633440398ba28207190c42d83ed10ae5844b0d87dd2da6001405280b102061ec417082bd0b5a01cc5dd8ba90d9608fc9dd88f1130a05ac40283c90f2e58fa039c0b1014a0fb4b08864305d201cc61f42bd8526088e1e482f682070bf4149860b02060f648b891290b5a105c8e38d1904560b92081cbbb178616b436591350206461a058c0a507da586c3d8961110ae0b8457c8aef16562ccc19382770d960f240588b190bfe2c02058d3bb02d62c0411183b0814b5b4c002864307da586c3ee87b32c22215c42d82e101622bbc57c8a9916262ccc41983270b5a029400081db87a64dac99b92f5072e465a052cb2b16661b2c3a486f5164a461c4278577014902c61f6961101622eec42b8bc32da60fb4b0d87b30d962a845d181db047e26120edcc9d0f922cf41e981da847f1b2c4ac896d171d076e2d6823f0f2a0dfc5da40b187da584417082bd01622fd4365965d243225a44b68bd081630af4058864307da0f64b6980051aa6190c1f682e907b25b4c002961b0f66584442b885b081e10546668acd000216b497a8365228a0e2c37a949f06e640b2058c64307da0ba419383d904f21d3cb6980052c361f74b0881db02d6258c47888ef118e237416d837706fa02c41c2812903b2103c5ba8ccd0fca16b488341db8c860fb4174832707b209e4b0d87dd0f625844ad581db02520df417588da83b70fb417483d904f21d3c0ed80b105b6230c175c8ed076633a2099c32707b209e44a5895111da21bc470896305b604cc1be42e9864e0f6413c874f2cda1b2cb2e822b02d650a44a8812910de58940ed42e5a0f244243289106857b0fb4938885705790b86333885d15f5) (ReplayFast.packedGroup 6 0x508411e803100520084a868306807b00f4000807b27161f9201ec88d000222d4138801d137605b43eb8267193e0f645f3860d17b500ce0da81ab036e079c0f181e50066014439f823504ba00fc09d9347007a00041b0950d015256ec098407182761db418182f30b1a16641458070807b00f4913403f83c600e603d8000806706d40d98417036e079c0f181e5082a00040408ca700f604ec019886500f612b404080a90b925434b6e8337176100ce0408345054d002620a800880634d5c8c885bd0a5e0ac2004c001081e078c03d81b3036a105c00482ed081e06ac00081b703ce077401881bb0066025401c85ed032a017a01cc2ed20aa35642f64033800206ec1768271025200cc01f904f20ca3fc482a8d591e82078412b8af909760f2401c403f800209c40dd819500670bb48ad905d1eca44e488b90fd01120b4412b93c315f207843b7816f097648e410e8ae500722574b3d4031836606d420b800905da103c0d5800104e21fec3fb8033004253ecacd803f006204da019c40f00021ecc1b2950d0fee1fec09d81ab04e206dc0f38033026100fe88b905503223bd2018c0311ab20b4456381911ec900ce0ab85f3095200aa018d04f21fa064477540098002103c0f88009170e514a004c1f10002103c0db80092a1a0d941b087bf006500260f8813b081e06d400081b3035606dc0f381e303ca14bc054803306c60cac004858d0002021c01887e5268a1d744324031813a02fa004c1e303ca06dc0f8840f000214bc01983630442279c028832b0f7204ec0548417035606cc0da8167095a0cd40f3859b006201d4122936f2962027491b8009007601c2004c41708ce480400480232b360a4401f89cc80eb000419a8031268a5b34004803f22b20654831403f807e200c82c8195227100fe833819522b900266848075001100c67b69129228e43a48ba9171007e035401842678fae2eac3068b98844314bc04085bd0562291a019c25d111a47241978033056107c6000840f0353078c03d4167a44e14dc000872f0e460b94179888d28a5057e09a80a98fee113c05482630e7903ce4468a5f06c202a4a86407b80f60ada01dc76d0075021e07980871e1103ce0d482ee814313b420286530c9e3e5a037c21906420142008c85b00de217c194935f0ef61e2c431801101e6100c20a933523f64d9433083630e5e0a3c9d581f1014208844468da90ffe1af422f85168023218c42d806f00220a0a08bc399072e0142037c863065256e457d40598e5e0a3c1468304809f09bc08b401d84c209741b14011865212b441c95a107ca47ec9b281410e5e0a3c008816100b24f4400e804f056a204424985dd27c61974063401187ca124c19484ad06ca0da40b3826700a2057c00880f3105217742c3806e84d709ac1d142bb8b761f32156c161050503463d680d10fe60a0a126c76f16bd08a6256882d0fea062a10dc257049a43ca0c6c1050bf5019e000841706360c5c188840d0802218c3be885b0f0e217c02b821b04120ab40c682830a5e014c2098319095a047c98b80672b32121421d82410b360cc4b859452831b0a0c41b95770122467c92994fd0452063439780df077226ec21e8928855b218c42d821b04120ea4007421b882e217c4318057062e103402987910f0e1df4200841306220c6418d8b07095e0ab40b0824100ce1b943e682290b7a0c8415d96ef0436031a15dc16123c20cc419982ba875317042de806683e307c4624802b061204042a243a1809a196466f40b1857e02c2024c049216247dc859406b80d6106206dc0d1069e134205cc46301b602e21cfca331ff50e76ac381c924a5054e0a98d62872b0f6c34842ad8f0e0ab2190c7d5064100ee114803a84bf091c12f409586ea009a03dc7b9012900ce03d8032852f036ca3d429185820a5a124c29104910d0e3378342872717442e98050864310ec190964487235bdc5c2436f8242346207bc0f706de3eb41b98f7886df0dc41b78f72871b2b241e48bf087172fdc1e48ad087131d3c3a48b2a870f01cc1f5934e81af16ec06b412f8ede04ba1c2c32d06c50e0ea67855e861f059c18785dc870319bc35b437f8ede4fea1bdc76f12dd0de61368082834f56340cd81a7213d0dde04f96c31b050dd69a38b1f242a00043fd864110ae34241f3885b07da34145f58641175e0ba46804141931e05020c6c52f01ae529c0c6436d87ca000499a859504e10d6e194800086b3149c30c839e824b529c092403180622c9a1aac5c50ce10d4e379821920a50d369af8000820718a406dc4630205036606c908d01b63b621a5c327075502962ea84ae802f005c052407f802e01fa1a4c0170dbd06ee00b81ba82af005c0ab4141802e0502066c01701990cfe00b8b8c866f005c1e5432f802e24b2192c0170725088600b82208643005c378430f802e0e72141c01705050c3600b8da48617005c4d14309802e240a183c01715710c1600b8d448607005c60d4301802e2a1a17dc0170a190bae00b89268567005c15942e5802e267a15fc01711a90a8e00b934c850b005c469424f802e233211fc01708c107e600b87d283e7005c339416d802e224a0afc0170a21037e00b888681a7005c43f40c3802e21aa050c01710d1020e00b918e80e3005c42c406f802e1f6a036c0170a7101ae00b830e80d3005c3cf4067802e)))) (q (q (ReplayFast.packedGroup 6 0x1c5431e885d106a215c00a802100f609cc16a84af06e901ee29780e50b82106416181fb16a5008642b885d00424d0431e9633041201ec951402190ba022c31e801504120084b0782d5095d00863df853b0a6e4ce4aef40158ff6214c31e934510ba11f400a807f004600840ac820901121fec429876b08fa058431e808b062a58842c181d882c34d1431e87fb10a611f400a807f004600840ac816119221694a86836a82c3217410487fb0c7a05b20acc3130ff620d429780e52c1e4804233848b08ee12b40ce8351068d01fe3fd885310ae1dac31e808b268a217441a807e81cb17042de8068814310140508fe30ca23e5203fc47d062a588400a87232cea01a403f8211015601b40b9407f88fa005418a83132cea01a407282090e461bd42f196230a2a11142578583259e01fc64940e58a5e16f40b08ad68117022c03981d7268e4d3c120408b80e6075c42881f5269e022c3d980e510ae07549a2800106ca0da40ac8413181e35dc1c3933082a305f43e589bb02a105f60a996c282e74b3c22b8ad682df019c2009519055e0ca4135831c82db019c20b84af0b3603d419141678ede241a096d71f071604b4a22838c827f034c09f4165a6ea0a6c900405b88260d841c2836328a605943dc805b0656543420084170162035495141658a1216141c283fb0a890436279810d0306260a0b0c45700fe00020afc4f709e630320abc15f10be057c0ab866d004e05842f786b282c307943368c5d0056000425681b1035a388c1278353010226c40dc8afa82bf0004015866d082a4ff416e85d482af00ac336815727fa175420a82dd0001055e0f28157072608ca0abc001005610544aa866d1362055c00480270002057c0d886450a6202dc185415f857e1aca0abc85b0002001433684ad004e00ac42b85d5038a357202cc05923f5052e1f182088293191c021800e82772b54062c0c505fa2cca062c0c502762cca062c001018a1dbc1e6873b07f22194207840d0c8e42140a3800f0312066c021905506be3ed209dc0c5029204ec0a54151a22e0ddc6378f0882971dbc43281e70e9e2f0c691967b07be49045fd899507ca22fc1bb82a082770004149812d1786348c1f2822707be49049968cf1132a1c94463813b2be634643fe82bc829303143b782cf10c9031606283a705261dbc0a487f90445052606283c9018a0e9c599827505fa1cdc149876f17860bdc1ec83af0695031642e8d090bf203143338cf082771cdc463824b2be63462098c27907ba1d6441f4129858e3232093c3cd000104460cb8db8820b0bd44fe92cf061d02de196811080570794015403385ca02da015c417081e091c00081050c8e251c0938129023a02dc9e9871b0e46129c254802b006634e42e88497259a18146218165188230e41648c0c825320dc12985d4824f1acc08241178bf22b02082c66d004d040e1bc85a905d903463d9881101a103ce5fb8327177d038e2fb8c4081bf40040cb8eb281ab18ec06a40d78736000206ac6350505033e7ec8fdb0ca23e42064c49501c502fe10a84368173057415640b38172040c91c938b027219c413182fa8137026c6d681931a6502a66e381891bdd02966e181891bd5026e0c4809a813b379c25f8d5a8137067c69640898a2a12ba03dd64f014901d60ad827c80670084019811702c20c22032ca671a41010e431804280c742b40b98fd4808714dc02180630b1e0004172920c80c7010c42e8623044e00c429b883710c24834338919f28de53f415f871b0e46026c44a8001037e070403f823f0b32018a021c0310c4614dc0328043241901960328623044e4ed42dd81508067014408b803280cb0194311885d233e035c03a807b0c0e32ba03dc85d188901d68cf80650c46035ca3793b500ea05f4303810480eb51bc0be806510ba4ed41054065a8de07049068723111206fc0d5809b0e36188c15f963b29fa467c09d876f0a6e000425682e501be06f43fe91cb0b3219c444a806380c654340a592cb034a130c9638d69068605fc0c592ff0552049c0324063895a4c94a6c890d0426102cb6b405f8b8a18acad7403f8c7e51f422e8537234605ec03f403d8fee06ea01cc0b300bd00de2568298806b00c401a4017802e512a018c00103ce00dc01840338656369a018c1e715f647fc29b8415081e00240bd8031065e00cc1b283090f66129c967859e806700c419784ad0012078c0f293ab0b7a1674242932480631054207803300620d8a019c32b057d00c610682be803b0dc40a280c88013103c0da81ab006206cc20b801d05da00240f38039012a0d042f68033032a02ca01cc1ab000209c40d981b5082e0074176800903ce033a019cd59209a0b5c79e40318002078c207841500f50076207801c804b1c84a5c401d836a06dc0198039004a00cc4468009036a06ac0db81e7082e078c0f28031048a08f4130803d000200741b087b90f7e00fc03d838528a603cc576898b108e2a5c103403f911a269c0578294807b0ef44c78725051e211c09e4031911a2d64a7c82c115e10096019888d036a06dc0f181e5007200c498a965f13ce00940fb91910f6e018c1b4800080734d143f28000806300cc00481ab036e079c0f181e5006200f401c8245004a057c09e403980721fd409d80f3000100f639f93572322116c2e481488063223401e82610e7e) (ReplayFast.packedGroup 6 0x5aba068c30102f62bea010c02b01a20004ad0819700020f9401040d180560b843fb808790220a0a015c403006200cc01581e510ae05748fc80d1010e176c0c581730236157c08540d184662becb42815e810f00c4013802b00020794068936504662bec06b833f16b2021a068c1b101a204fc06bc605016a2f441ed8c4481a345ac324916c8067055c00080d1234e1ecc3df803281a304d40ab85310ab20dacb1e93c901de055c3e88559106e069406b80d1017a00040f9839c82af055c00085b5234e1ee43d9818882af4a8c00084d1234e055c9244189800212b42ac825506d504662fc8d1b051217b40c48be50fd204620d0cde11baa356c16985ec832707bc178417f812a02fa0afc15f032505f604a80ed09e618ec023414187ae04fc2a28000827f031c19c4139a7fe492a063c12701d2079c09f82cf0c8e0f5c1708839292a05044c78001001e12b41948545265a218499a81970e3a032409c80c70b2904e600084ad0c8e003c2dd926f2e0d0326397802300da000443084ad03ce472c0d081390ce210a4064958f103a0dac09182eb1a1d04fe32383d705c204fc00082a3001d04fe204812703ce0f5c20c81b506b603a4092834d02fa05fc1eb9495059e191c17083b9027e1ff4007413f8e5e1c94a4986bb01a604fc33896a52cc106d61eb834d0832525456141a581ae10620ccc0e915f5065e1f28348829321740a4418f8d864dac687412b82562e2a0c6c85d0bf231b2094c2e10251005613f801482e321745988cf082771cec09d8d231a520dbc5448bc307122ccc5fd8a8d253a509453c822b03fe09e4193899513261b0c3678d0f036a05c497988c711ba4dac16c837d13722dec17f814506760d6496d414fa17e065c23a41379a5217f40c6412d902206940bb4125855e000208ac96712ca23b44c692210f3a1fa41d68be080d70fa403540c585c20014062864100e61fec42e81ef106a000404a84ad022a095402384f30bb6017208ac85d000a19040f783ed011503163fd84550a6e0b94000409f831e049202bd4310481006e09980e900ad004e1f283e907da053c00d971f001e00c404f82f10292049420083f92106004c0d195df102d027e00d88611a15006e1f284ad0e96006c4308035887a00d45f5967b175d00d64308ac480370f941f4840107ae00d417883f9031e04dc0078149034634a404f801b15422a9c08a8ad480371cdc0628275296a1f7c4ca8991198e22fc47686c30d96553414f829d17ea04b40fe87fd0472006a0c7c13b026e0bf45508115154d053e1f6864705e20f941f483ed07ae100c1fc814f2e3e061e092811395b22cdc5ff8bc70e6e331408988f11a3a25643fa801b03b61d94640414f87360f941f4840107ae07140c38737029e2e1457c9425132a231c4ac95f303b62fd45ec87f50eca006a0a7c7370e960e6c400833504ee0f24887908325e620fc0a7838f13ca27a44b288e703be1ddc12d84fa830f1d2c5508aa7022e2a643f59425064e07fc4ca93bf02d6061c463803d031e06648409217272a527c1b98225073d07161f481c515420bf457741c587ca0fa41eb9425132223b40f081c505fa59fc57c41c5838a2a9a0f0c3e507d2078455393831531078617e83c915f107761e1812503960bf457c8cc915dd072e5509425132223b417181c5998a2a62092cad905fa2cda032c5bb262e0b342b084ad0249014607a8050809f013c032406f80de0192063c76f018d014e3b7805280431dbc01040f38ede03ca03fc76f00fd02263b78088802b1dbc00a412d8ede04b20ddc76f15090116022806481931dbc06441b98ede243a008c01100c906de3b78382836b1dbc10741b38ede0e020d2c76f176500663b7801880cf019c032419d8ede080202bc05700c905363b7814c8337140c03241958ede36d20c9c76f16a106463b796ea83171dbc54d41838ede2cfa0bfc76f149505f63b789c882e71dbc497416f8ede55020b6c76f081505863b7845082b31dbca67413390be0192076c85b00c903a64318064809f00041e68329265a019c0088503009e1514a4a836d0dde0cbca3a84192b8205fa037c3cd06524cb403380110a06013ca4a814308320d8c0ae81e500de087a063d4752abe0dac3e6968080a70b84432402185c2003c32383cd266a12b40798a4b01da272407480c70506014c2eb802104bd03ce170801881ab189c06a403f906e00fa076c3cd02dd01161678044819b56c406640b78a6a02da008c3cd0021039601b8aec81c718fc14b40898b7e1f4459f96dc80ff0fb4018801480f716fc98b40158c820052032ca6300f6019400084ad177e01fc69095b11652299c3f58bf701e6347c01e81bd02d60cac0e58b2f050a31ec3ab8845132223b44ed935b15a20f0c018839b0a4101fe41b80650a6e12b403d86350cce1fec9a388b104a22fdc07980bd165e48140b5817b06564754478894f00fe1d8c423407f965e2efc0328d17243a08ac0999109088e573a03dd45100ca01ec9a38b2f04f201cc63d875b0ff60e9c00081bb02d62efc902896311e2231c4a792151a2e08ac09984c305b501ee0328d210292341430a96a680cb019403f8d2080cb0194676807b01c6341203dc83b0c8e003a032c0652b620002032c07b00fe01940768d1e80ff217403dcdc91a09008642480d110c900563fd88530e4a)) (q (ReplayFast.packedGroup 6 0x2c29785372545002e0068001095a00643fb81770042000c012809b081a0fe413f939503ae07442cb863f001a000425680190fee05dc001809b037a0084005856b10022b2c95180a90abe05644df80a509e611fc1d2809c804b00c400cc021081e0094a4f800d10ae000c01083f904fe07449ca8019013604b200cc02110ae000c012949f07f207440ea8001081a0064013802b833a035c6d1402580060094548840f00410096010840f001a215c0008025003e060c1b3401f8002000c01082b91396004c0e8815b027a007c0564025801a0094015885703060002015c00100420d9c15c91c4804b009c0018021004a1034acb89130c6d0096010802504fe4e52012c027001a215c000800300420f0c20683f9055609c441b802502320682006c021000209fc009840f069e12b40018a91272a0744006859100564c2c951402b800200841a784ad000609fc009840f15224e540e887b30f7209f403b80ae801b1ecc3dc80ff00e9000e01083f9004209fc206816b0786215c0008127095a0e6c20780030fee002c11686c3001a00bc01a8033154200ac13f8974806700841e180330e6e2ffc5e38c81067a2bda01ac63f007e032cb2496af00e100ce010800b0fee000425683c300662e1413b803528ba2e3a01ac96712ca23b44c683b1063e1e740de92570c1e2ea2019ccc9006625944c685d90c2a183c5ec803f17c900cea2e8bd0805f008413f8857024e342c3a58034801b0084001812710ae05ac0708001095a0e6c11686c3024e09fc1e1800d12ea2a84015c39505c500360068bc715de0b9c4b281311709003601d8af905ce25940198bfe80070084000839b024e215c13f840d02d60f0c01380031a7e00bc006802b008200ec57c827505fa2ffc3f583df1342462a015c857004e016c010827f081e000c69f860903b24e5442b8027005e0034093840d005605ac1e1803b15f20bf4154403b872a054c0c3402f80062094010840f081a34fc13f802b005e0764b249395054900be00188250042103c2068811000212b4093885704fe00ac0e394b1004a02f401786392a4e176c34e402f830200ec32240038042103c13f802b007a000c0e1957d00ee3042001c0270042103c206802b000600ba020caef170a46bc5e3402f80020e6c19a812710ae09fc0b583c3001a1cdc0a981dd1f6a44448429017224e044c01781df00822c9c08a822e801b049c13f83c3134e072c4ba4003805600041cd8169007a009c010840f024e215c13f840d02d60f0c026800300960034553839515b1012e17681c7272a012a006c00101ce0a6c11d86ad23da01a41b394b1001a36fc3018063995e33245ef4003804200ac206827f00020e6c207803d009a05a401381270006039c14d823b0d5a47b40348367296200346df82308007009c40082ed2c5e071c9ca80c109fe0374001821b01b20cdc0509401029e23aa026c001095a20b4afc87f506ce472417681c7272a4b2a01ec0270042103c000839b024e215c13f840d0056182401e8049019e563c07d81dd00f6037c0ec9649029a03ac27f837f00c608a42bc804d174500f60138021024e215c01e8a1100f7008420681bf2afa01f43048001073600ac256812729620bb4012822901ce203c11d86ad057e09a201ec6090042103c000839b024e00ac01e8367065a0cac058406981ce4c540608336807b00842078001073612b40938857007a20b43fa91c900020e6c010827f10ae103c30481d9272a00ac013804d00b72f1c3098ba2809b013407b8651022100f60138a110c1207640139649018213fc257402b8042049c010803d10ae05ac1e1802b004d00f60008021069e12b43fb823715f500ce4c68a7f24822be2015c605016a2f441ca8c44804300ac000839b095a00cc04387f7007a0084034805b06a208dc95140698f9a000420c81f9254500860108087000212b403d4021810600f404387f700560084000839b10ae12b401993d1105a1244044811f014e01ac17c840104da01a40b3815081130e6c3fb84ad27a220b4a8680d10d2625ec3df939f15ae18fc0b24083810e0004015803301061fdc1cd88570b7e025c0444083807a00cc1bd93cc807b020c01e4097895a047c29781b701a602e2041c0010736021c3fb84ad006600ac051882d0106106400980a701a2025c120944b0d1608143928280814f0e6c20c80130fee047c297811d0172029c0e784c6810700041cd80870fee12b4019802b014620b413680c301a2047c04180ef04810346a8693750882131a061c4910d26016c08f88ad048100f60008087095a00cc015803d01464c5c95140a38b7e030a043c02b10ae021c019802b00020e6c05183e90832215c14183250f9a030e04b8252814700cc01580010736215c25680a3012e0a0c132830d15f5028e019802b10ae028c9e88282814700cc015802100020e6c42b80a301a102e620c801301ca1c640e640a3800202e4141810b0832072400980c301460afa061c101000212b41af805501861c64124410b892601a40ca40d18056008442b803301a202e414193cd104a1744085835f00aa5abc6198ac3021d042e019802b00020e6c42b80b9279a0a0c2e88247004e527cb4282e5030a0e7419581a500d231bc561805d074213dc09540d18066040401580210002215c05c8283279a091c068832b030a) (q (ReplayFast.packedGroup 6 0x2400783990b3a01640df8a430565003e1518329095a20e415a94e308720162004c00d0012003c0828048801b00140d7800d000e000420a8142801b001c002800302020574091969b266a10540374007800e000c07680e9017d002e001801a8013000c0744007800604ca002c003000a052409a957702660112002c1990007000c42e8007000a00240059431013600041678149021212b496285bb262e036c338848d01d6103413f83f9024e2e940f69539013d002e00283f90012001c00182cf03ad00260f38002800b000c0f38003059e000c0038241000a000408484ad001a00240e981d72a1a05542dd93170a5e19c424681b910c210049de82fb01c6008c047843f042e31cc0dd82c28013015c003c00310ba191c00780090006001415d862b000e06ac338950d0a5e529c2569317038206fc0aa804310ba218400588390e5a1eb43dc835f00aa166ca6c80150026121407a944b05e6027c0d140158e5a20e4001886110ba103413f82f3013e37540cf8d3a802709ac9fa400b8006001415d862b000e06ac33894a7095a543498b848d0a5e070402181010026002c0b194d923ea2b5c0148055024e0abc064932c8017000c002862b000e529ca8681ab03820aec33884ad262e1234009889510c200240df80430202217421c80cd0302096404c93e50e86002c40e801708260bcc00a400b8006218442e840d05e6002a00bc003000a0aec3158007035619c444a8861294e12b4a869317091a0554021885d00d6207400ac13b0d960482009c52f01661ff446c8191006e1062004c003000a0aec3158007035619c4a5384ad2a1a4c5c24681c1037e055402187150e421c9444a8861265a0154a6c8009002a1a5c00986ab23ea520a00ac35d0432014420c40138006218442e869701a605b408182c50017027c0a98146801312b41ab839711b205ba003c003000a0aec0008003000e079c315804310ba19c42ce939f025e07641fc83e507fe004c97a816300ca04da002c00303ce0012003c86100050016002855900122a42002c00500060b3c0848007037e002c049814910ba5abc036805f026d002e2dd8138800f000c0a482cf0002002c00a8005002e023416580552d5e02ac13f8006802f005400182cf000200642ac401586d6049c001814915225abc02a836b02120b3c0008861081a09fc1fc8409055202ac04c8015104e0bb41fa810701ce020412e84670d3a0d9c33491f4802b000c42e809e8017000c42e8079001619bc33180eb01ea03c4548836b02920aa400a80552d5e218413f83f9015602641fa809e802b000c005866f01e2049c1b5400b800607a4001885d059e0524084867106aa16ec00281368013000c00082cf0031001e1ff8308800b000c09383e5018e069a001c007081e000c20180068007001c0048015000600140b8863b00e6001c0188cd102fa0b840bf8415008e18442ed903522da45341b88bc2800b001c01880070006005c20b8415002a0b84000833502fe20ec00281a9001616b489e902522b2447c1b880fd028a477c83088e3035a23dc7b482d307c1002e0038015002e007c001841505c200040d48417066a05fc005801d004213cc62b4021810a455a00ec1a90366121c24a837f2c022e8c425802c8017001c00a8017003e000c20a82e1000206a40028417066a05fc0d681b1268a002c00e837f194e02ec121803915c5007613d9157223a0074811401f80e6005200bc01500e60084001801505c205fc00f8017268a0094013861100fe2f840158202804f000c003801505c205fc9a28001031e13cc03f8005004e052c2d68be10057005403f9345199a001c0f2841700060b840bf85f91972024417482c1162647241f54027a302461c24a81b2804b005417080010006063c0bf8bbb00fe2e8c308810c802f000c00a82e102fe008400f8001000e105c31d807f001206c42fc8129197202dc164801719c5007e00a801f0c76011c00a402180060054170817f000e00940398de3004e0084170863b00624d145f08bf50c221b2c0864027802a0b841c883c902d6000c0bf80071bc617e456081b1268a2b3455686cb2cda5c0c54c96311575009600a82e1000605fc0038025268a01cc0188de3000a009c1e48abb0b5a0584556402797ea2f84010844d0c2216b416f917e804b000c00a82e102fe18ec01083c9022d00862fc8be4803f0634631401580060bc2005c00305e205fc2798046800f007c00394310029001e00180530006001c01280d5003e0004256800b05e220d44248254802b000c0108014804b000c010c0c505e1005600f800b0006008425782f12b1e0fb4039801503b20934abe4021803e0004005800302fe0494637801301e5007e0008003003e00841e6817e80430084001801f000e12bc17880730bb500860018193003f000c17880730bb6057c02e400b8006002c120800705e2064c62d80950c9207aa005c00b0006007c17883ed01161904a4f8424803f00040018007003309fc006c0132b91002e00185591522001c07c40038042000c000800b0f7e00341cd840f0032091c548801f06cd0066001800d004209fc000800b004e0e6c13887bf10ae510c012801906ce22442b0401980060034010827f0002004c013840f0032215c138949f00560742012c3c30c0608c40318ab48033075414381d6801b) (ReplayFast.packedGroup 2 0x8007024a001c19484ad001a0014001806705c2050409983cd0022002c0bc8175019a0f9455b8419265a004c02780610e5e066c004800f24de001c006800302660f3400282e102ea03341f283290026013c0088067265a066c0a0800b083205e455b80610e5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33859 : (runProg 6 (evenMask 217) (s33859,get4 s33859 0) p33859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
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
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h62 h64 h78 h79 h91 h96 h102 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33859 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3052,Z7193,(R u1 Z5 1)⟩,⟨Z882,(R (R Z4416 u62 62) u126 126),Z882,Z882⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5655 u102 102),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u46 Z2359 46),Z6377,(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨(R u68 Z173 68),Z3382,Z7423,(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R (R Z4713 u62 62) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),(R (R Z5752 u62 62) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2560,Z6716,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z418 65),Z3633,Z7592,(R u65 Z418 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5256 u62 62) u102 102) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2053,(R (R Z5845 u62 62) u126 126),Z2053,Z2053⟩,⟨(R u53 Z2721 53),Z6833,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z650 u78 78),Z3860,Z7834,(R Z650 u78 78)⟩,⟨Z1396,(R Z5427 u91 91),Z1396,Z1396⟩,⟨Z2217,Z6138,Z2217,Z2217⟩,⟨Z2897,Z7056,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3093,Z7248,(R u65 Z29 65)⟩,⟨Z914,Z4528,Z914,Z914⟩,⟨(R u65 Z1692 65),(R (R (R Z5678 u62 62) u102 102) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2425 u15 15),Z6454,(R Z2425 u15 15),(R Z2425 u15 15)⟩⟩,⟨⟨(R u14 Z243 14),Z3469,Z7446,(R u14 Z243 14)⟩,⟨Z1100,(R (R (R Z5100 u62 62) u91 91) u126 126),Z1100,Z1100⟩,⟨(R u117 Z1909 117),Z5779,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2623,Z6741,Z2623,Z2623⟩⟩,⟨⟨(R Z487 u78 78),Z3691,Z7649,(R Z487 u78 78)⟩,⟨(R u57 Z1239 57),Z5297,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R (R Z5871 u62 62) u126 126),Z2083,Z2083⟩,⟨(R u117 Z2743 117),Z6872,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z3971,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u96 Z1438 96),(R Z5478 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2239,Z6210,Z2239,Z2239⟩,⟨(R u57 Z2928 57),Z7086,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3234 u64 64),Z7298,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4613 u62 62) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1762,(R (R (R Z5703 u62 62) u102 102) u126 126),Z1762,Z1762⟩,⟨(R u79 Z2446 79),Z6514,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u79 Z315 79),Z3534,Z7472,(R u79 Z315 79)⟩,⟨Z1123,(R (R Z5170 u62 62) u126 126),Z1123,Z1123⟩,⟨Z1986,Z5798,Z1986,Z1986⟩,⟨Z2665,Z6769,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z548 4),Z3775,Z7695,(R u4 Z548 4)⟩,⟨Z1310,Z5333,Z1310,Z1310⟩,⟨Z2136,Z5989,Z2136,Z2136⟩,⟨(R u117 Z2783 117),Z6923,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 Z743 79),Z4228,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1499,(R Z5505 u91 91),Z1499,Z1499⟩,⟨Z2272,Z6270,Z2272,Z2272⟩,⟨(R u121 Z2945 121),Z7120,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u128 (R u96 Z3309 96) 128),Z7357,(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),Z4660,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1805,Z5729,Z1805,Z1805⟩,⟨Z2487,Z6594,Z2487,Z2487⟩⟩,⟨⟨(R u4 Z352 4),Z3579,Z7528,(R u4 Z352 4)⟩,⟨Z1160,(R Z5211 u91 91),Z1160,Z1160⟩,⟨Z2024,Z5825,Z2024,Z2024⟩,⟨Z2693,Z6796,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z587 68),Z3809,Z7754,(R u68 Z587 68)⟩,⟨Z1335,(R (R Z5388 u62 62) u126 126),Z1335,Z1335⟩,⟨(R Z2184 u110 110),Z6054,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u117 Z2836 117),Z6982,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4355 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5557 u62 62) u126 126),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2295,Z6316,Z2295,Z2295⟩,⟨(R u57 Z3001 57),Z7152,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3075 u64 64),Z7200,(R u1 Z13 1)⟩,⟨Z890,(R Z4487 u102 102),Z890,Z890⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5659 u102 102),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2401,Z6394,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z186 1),Z3388,Z7428,(R u1 Z186 1)⟩,⟨(R u117 Z1064 117),(R (R Z4721 u62 62) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),(R (R Z5759 u62 62) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2585,Z6722,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z427 65),Z3641,Z7602,(R u65 Z427 65)⟩,⟨(R u96 Z1210 96),Z5265,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2062,(R (R Z5850 u62 62) u126 126),Z2062,Z2062⟩,⟨(R u53 Z2728 53),Z6839,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z3868,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1404,(R (R Z5443 u91 91) u102 102),Z1404,Z1404⟩,⟨Z2222,Z6158,Z2222,Z2222⟩,⟨Z2901,Z7065,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3097 128),Z7259,(R u65 Z33 65)⟩,⟨Z926,Z4556,Z926,Z926⟩,⟨Z1706,(R Z5686 u102 102),Z1706,Z1706⟩,⟨Z2432,Z6469,Z2432,Z2432⟩⟩,⟨⟨(R Z275 u78 78),Z3488,Z7451,(R Z275 u78 78)⟩,⟨Z1107,Z5114,Z1107,Z1107⟩,⟨(R u117 Z1917 117),(R (R Z5784 u62 62) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2644,Z6748,Z2644,Z2644⟩⟩,⟨⟨Z493,Z3727,Z7657,Z493⟩,⟨(R u121 Z1268 121),Z5303,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2099 57),Z5962,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2748 117),Z6888,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4158,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1450,(R (R (R Z5486 u62 62) u91 91) u126 126),Z1450,Z1450⟩,⟨Z2243,Z6226,Z2243,Z2243⟩,⟨(R u121 Z2933 121),Z7096,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u128 Z3243 128),Z7305,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),Z4624,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1770,(R (R Z5715 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u46 Z2455 46),Z6536,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z323,Z3543,Z7480,Z323⟩,⟨Z1127,(R (R Z5181 u62 62) u126 126),Z1127,Z1127⟩,⟨Z2001,(R (R Z5805 u62 62) u126 126),Z2001,Z2001⟩,⟨Z2669,Z6781,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z557 4),Z3784,Z7703,(R u4 Z557 4)⟩,⟨Z1316,(R Z5356 u102 102),Z1316,Z1316⟩,⟨(R u46 Z2147 46),Z6002,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u53 Z2807 53),Z6936,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z747 79),Z4250,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u14 Z1508 14),(R Z5521 u102 102),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2276,Z6282,Z2276,Z2276⟩,⟨(R u57 Z2950 57),Z7125,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3319,Z7386,(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R (R Z4668 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,Z5733,Z1815,Z1815⟩,⟨(R u128 Z2497 128),Z6634,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u68 Z366 68),Z3586,Z7536,(R u68 Z366 68)⟩,⟨Z1172,(R Z5217 u91 91),Z1172,Z1172⟩,⟨Z2028,(R (R Z5830 u62 62) u126 126),Z2028,Z2028⟩,⟨Z2700,Z6803,Z2700,Z2700⟩⟩,⟨⟨Z595,Z3828,Z7771,Z595⟩,⟨Z1339,Z5396,Z1339,Z1339⟩,⟨(R Z2188 u110 110),Z6078,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u117 Z2846 117),Z6996,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5568,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2336,Z6326,Z2336,Z2336⟩,⟨(R u57 Z3011 57),Z7164,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3084 128),Z7221,(R u65 Z20 65)⟩,⟨Z897,(R Z4499 u102 102),Z897,Z897⟩,⟨(R u96 Z1649 96),(R Z5666 u102 102),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2406,Z6414,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z208 65),Z3418,Z7434,(R u65 Z208 65)⟩,⟨Z1070,(R (R Z4730 u62 62) u126 126),Z1070,Z1070⟩,⟨(R u68 Z1860 68),Z5768,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2601,Z6733,Z2601,Z2601⟩⟩,⟨⟨Z436,Z3649,Z7634,Z436⟩,⟨(R u96 Z1217 96),Z5278,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2073,(R (R Z5858 u62 62) u126 126),Z2073,Z2073⟩,⟨(R u53 Z2735 53),Z6845,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u14 Z660 14),Z3882,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1418,(R (R Z5453 u91 91) u102 102),Z1418,Z1418⟩,⟨Z2226,Z6174,Z2226,Z2226⟩,⟨(R u128 Z2905 128),Z7073,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 (R u53 Z3122 53) 57),Z7272,(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R (R Z4582 u62 62) u126 126),Z941,Z941⟩,⟨Z1735,(R Z5692 u102 102),Z1735,Z1735⟩,⟨Z2438,Z6482,Z2438,Z2438⟩⟩,⟨⟨Z281,Z3495,Z7456,Z281⟩,⟨Z1115,Z5140,Z1115,Z1115⟩,⟨(R u46 Z1935 46),Z5789,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2648,Z6754,Z2648,Z2648⟩⟩,⟨⟨Z517,Z3735,Z7675,Z517⟩,⟨(R u121 Z1280 121),Z5309,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z5970,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2752 117),Z6895,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z735 79),Z4171,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1472,(R Z5493 u91 91),Z1472,Z1472⟩,⟨Z2254,Z6242,Z2254,Z2254⟩,⟨(R u121 Z2937 121),Z7107,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u128 Z3247 128),Z7332,(R u4 Z144 4)⟩,⟨(R u4 Z982 4),(R (R Z4641 u62 62) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,Z5720,Z1788,Z1788⟩,⟨Z2461,Z6550,Z2461,Z2461⟩⟩,⟨⟨(R u4 Z335 4),Z3548,Z7502,(R u4 Z335 4)⟩,⟨Z1135,(R (R Z5188 u62 62) u126 126),Z1135,Z1135⟩,⟨Z2008,(R (R Z5814 u62 62) u126 126),Z2008,Z2008⟩,⟨Z2674,Z6785,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z564 4),Z3792,Z7730,(R u4 Z564 4)⟩,⟨Z1322,Z5366,Z1322,Z1322⟩,⟨Z2164,Z6022,Z2164,Z2164⟩,⟨(R u53 Z2817 53),Z6941,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4306 u62 62) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1531,(R (R (R Z5530 u62 62) u102 102) u126 126),Z1531,Z1531⟩,⟨Z2282,Z6298,Z2282,Z2282⟩,⟨(R u121 Z2975 121),Z7134,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3341,Z7403,(R u68 Z165 68)⟩,⟨Z1018,Z4679,Z1018,Z1018⟩,⟨(R u4 Z1822 4),Z5738,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2502 u110 110),Z6662,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u68 Z373 68),Z3594,Z7568,(R u68 Z373 68)⟩,⟨Z1178,(R Z5221 u91 91),Z1178,Z1178⟩,⟨Z2033,(R (R Z5835 u62 62) u126 126),Z2033,Z2033⟩,⟨Z2705,Z6818,Z2705,Z2705⟩⟩,⟨⟨Z618,Z3833,Z7788,Z618⟩,⟨Z1347,(R (R Z5406 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2194,Z6102,Z2194,Z2194⟩,⟨Z2878,Z7038,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z843 65),Z4384,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u79 Z1595 79),(R (R Z5575 u62 62) u126 126),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2346 u110 110),Z6337,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3015 57),Z7177,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3089 128),Z7235,(R u65 Z25 65)⟩,⟨Z905,(R (R (R Z4507 u62 62) u102 102) u126 126),Z905,Z905⟩,⟨(R u96 Z1653 96),(R Z5673 u102 102),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2413,Z6438,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z218 65),Z3425,Z7439,(R u65 Z218 65)⟩,⟨Z1090,(R (R Z5071 u62 62) u126 126),Z1090,Z1090⟩,⟨Z1871,Z5774,Z1871,Z1871⟩,⟨Z2609,Z6737,Z2609,Z2609⟩⟩,⟨⟨(R u14 Z459 14),Z3684,Z7644,(R u14 Z459 14)⟩,⟨(R u96 Z1226 96),(R (R Z5290 u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2079 u102 102),(R (R Z5866 u62 62) u126 126),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u117 Z2739 117),Z6853,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u14 Z664 14),Z3886,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1432 96),(R Z5463 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2235,Z6190,Z2235,Z2235⟩,⟨(R u57 Z2920 57),Z7079,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 (R u117 Z3149 117) 121),Z7290,(R u68 (R u65 Z64 65) 68)⟩,⟨Z950,Z4602,Z950,Z950⟩,⟨Z1746,(R (R (R Z5696 u62 62) u102 102) u126 126),Z1746,Z1746⟩,⟨(R u79 Z2442 79),Z6498,(R u79 Z2442 79),(R u79 Z2442 79)⟩⟩,⟨⟨Z304,Z3505,Z7462,Z304⟩,⟨Z1119,Z5158,Z1119,Z1119⟩,⟨Z1947,(R (R Z5794 u62 62) u126 126),Z1947,Z1947⟩,⟨Z2660,Z6761,Z2660,Z2660⟩⟩,⟨⟨(R u79 Z526 79),Z3741,Z7688,(R u79 Z526 79)⟩,⟨Z1300,(R Z5316 u91 91),Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z5982,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2759 53),Z6914,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4182 u62 62) u126 126),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1495,(R Z5500 u91 91),Z1495,Z1495⟩,⟨Z2268,Z6256,Z2268,Z2268⟩,⟨(R u121 Z2941 121),Z7112,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u128 Z3298 128),Z7344,(R u4 Z152 4)⟩,⟨(R u4 Z989 4),Z4648,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1794,Z5724,Z1794,Z1794⟩,⟨(R u46 Z2469 46),Z6578,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u4 Z345 4),Z3566,Z7512,(R u4 Z345 4)⟩,⟨Z1151,(R (R Z5192 u62 62) u126 126),Z1151,Z1151⟩,⟨Z2014,Z5819,Z2014,Z2014⟩,⟨Z2683,Z6790,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z580 68),Z3799,Z7736,(R u68 Z580 68)⟩,⟨Z1329,Z5376,Z1329,Z1329⟩,⟨Z2177,Z6042,Z2177,Z2177⟩,⟨(R u53 Z2821 53),Z6961,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4327 u91 91),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1564,(R (R Z5540 u62 62) u126 126),Z1564,Z1564⟩,⟨Z2291,Z6310,Z2291,Z2291⟩,⟨(R u121 Z2982 121),Z7140,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3355,Z7414,(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),(R (R Z4702 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),Z5746,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6702,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z387,Z3610,Z7582,Z387⟩,⟨Z1182,(R (R Z5233 u62 62) u126 126),Z1182,Z1182⟩,⟨Z2046,Z5839,Z2046,Z2046⟩,⟨Z2715,Z6826,Z2715,Z2715⟩⟩,⟨⟨(R u79 Z639 79),Z3841,Z7806,(R u79 Z639 79)⟩,⟨Z1364,(R (R Z5413 u62 62) u126 126),Z1364,Z1364⟩,⟨Z2207,Z6118,Z2207,Z2207⟩,⟨(R u128 Z2890 128),Z7044,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4407,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5583,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6354,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u121 Z3036 121),Z7189,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3072,Z7196,(R u1 Z8 1)⟩,⟨Z885,(R Z4472 u102 102),Z885,Z885⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5656 u102 102),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6378,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩⟩,⟨⟨(R u68 Z174 68),Z3384,Z7424,(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R (R Z4714 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),Z5753,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2576,Z6718,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z421 65),Z3635,Z7594,(R u65 Z421 65)⟩,⟨(R Z1206 u32 32),Z5260,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2055,Z5846,Z2055,Z2055⟩,⟨(R u53 Z2724 53),Z6834,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u14 Z653 14),Z3861,Z7835,(R u14 Z653 14)⟩,⟨Z1397,(R Z5428 u91 91),Z1397,Z1397⟩,⟨Z2219,Z6142,Z2219,Z2219⟩,⟨Z2898,Z7058,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3094,Z7251,(R u65 Z30 65)⟩,⟨Z915,Z4539,Z915,Z915⟩,⟨(R u65 Z1694 65),(R Z5681 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,Z6456,Z2428,Z2428⟩⟩,⟨⟨(R u14 Z248 14),Z3470,Z7447,(R u14 Z248 14)⟩,⟨Z1101,(R Z5101 u91 91),Z1101,Z1101⟩,⟨(R u117 Z1911 117),Z5780,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2634,Z6742,Z2634,Z2634⟩⟩,⟨⟨(R Z488 u78 78),Z3692,Z7650,(R Z488 u78 78)⟩,⟨(R u57 Z1242 57),Z5298,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R (R Z5872 u62 62) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2744 117),Z6876,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4143 u102 102),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1439 96),(R (R (R Z5479 u62 62) u91 91) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2240,Z6214,Z2240,Z2240⟩,⟨(R u57 Z2929 57),Z7087,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3235 u64 64),Z7301,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4614 u62 62) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1763 u102 102),(R (R (R Z5705 u62 62) u102 102) u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u79 Z2447 79),Z6522,(R u79 Z2447 79),(R u79 Z2447 79)⟩⟩,⟨⟨(R u79 Z316 79),Z3538,Z7474,(R u79 Z316 79)⟩,⟨Z1124,Z5171,Z1124,Z1124⟩,⟨Z1995,(R (R Z5800 u62 62) u126 126),Z1995,Z1995⟩,⟨Z2666,Z6770,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z551 4),Z3776,Z7699,(R u4 Z551 4)⟩,⟨Z1311,(R (R Z5338 u62 62) u126 126),Z1311,Z1311⟩,⟨Z2138,Z5990,Z2138,Z2138⟩,⟨(R u117 Z2786 117),Z6933,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z744 79),Z4239,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1500,(R (R (R Z5506 u62 62) u91 91) u126 126),Z1500,Z1500⟩,⟨Z2273,Z6272,Z2273,Z2273⟩,⟨Z2946,Z7121,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u128 (R u96 Z3310 96) 128),Z7365,(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R (R Z4665 u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1808,(R (R Z5730 u62 62) u126 126),Z1808,Z1808⟩,⟨(R u128 Z2488 128),Z6606,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u4 Z353 4),Z3581,Z7529,(R u4 Z353 4)⟩,⟨Z1161,(R Z5213 u91 91),Z1161,Z1161⟩,⟨Z2025,(R (R Z5826 u62 62) u126 126),Z2025,Z2025⟩,⟨Z2694,Z6797,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z589 68),Z3823,Z7756,(R u68 Z589 68)⟩,⟨Z1336,Z5389,Z1336,Z1336⟩,⟨(R Z2185 u110 110),Z6058,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u117 Z2843 117),Z6990,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4359 u91 91),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1581 96),Z5559,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u46 Z2299 46),Z6318,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z3002 57),Z7158,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3077 u64 64),Z7212,(R u1 Z14 1)⟩,⟨Z891,(R Z4491 u102 102),Z891,Z891⟩,⟨(R u96 Z1646 96),(R Z5660 u102 102),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2402,Z6402,Z2402,Z2402⟩⟩,⟨⟨(R u65 Z202 65),Z3412,Z7429,(R u65 Z202 65)⟩,⟨(R u117 Z1065 117),(R (R Z4722 u62 62) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),Z5762,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2598,Z6725,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z428 65),Z3642,Z7603,(R u65 Z428 65)⟩,⟨Z1212,(R (R Z5266 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2064,(R (R Z5852 u62 62) u126 126),Z2064,Z2064⟩,⟨(R u53 Z2729 53),Z6841,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u14 Z657 14),Z3875,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1409,(R (R Z5447 u91 91) u102 102),Z1409,Z1409⟩,⟨Z2223,Z6160,Z2223,Z2223⟩,⟨(R u128 Z2902 128),Z7070,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3098,Z7262,(R u65 Z34 65)⟩,⟨Z935,Z4568,Z935,Z935⟩,⟨Z1712,(R Z5687 u102 102),Z1712,Z1712⟩,⟨(R u79 Z2434 79),Z6470,(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3489,Z7453,(R (R Z276 u78 78) u102 102)⟩,⟨Z1108,(R Z5131 u102 102),Z1108,Z1108⟩,⟨(R Z1919 u102 102),Z5785,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2645,Z6749,Z2645,Z2645⟩⟩,⟨⟨Z503,Z3729,Z7661,Z503⟩,⟨(R u121 Z1270 121),(R (R Z5305 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z5966,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2749 117),Z6889,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z732 79),Z4164,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1469,(R Z5487 u91 91),Z1469,Z1469⟩,⟨Z2245,Z6234,Z2245,Z2245⟩,⟨(R u121 Z2934 121),Z7097,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u128 Z3244 128),Z7318,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),Z4630,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1777,Z5717,Z1777,Z1777⟩,⟨(R u46 Z2456 46),Z6538,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u79 Z327 79),Z3545,Z7481,(R u79 Z327 79)⟩,⟨Z1128,Z5182,Z1128,Z1128⟩,⟨Z2002,Z5806,Z2002,Z2002⟩,⟨Z2671,Z6782,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z560 4),Z3786,Z7707,(R u4 Z560 4)⟩,⟨Z1317,(R (R (R Z5361 u62 62) u102 102) u126 126),Z1317,Z1317⟩,⟨(R u46 Z2149 46),Z6006,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u53 Z2808 53),Z6937,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z748 79),Z4252,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u14 Z1517 14),(R Z5525 u102 102),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2278,Z6284,Z2278,Z2278⟩,⟨(R u57 Z2954 57),Z7126,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3327,Z7399,(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),Z4672,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1816,Z5734,Z1816,Z1816⟩,⟨Z2498,Z6642,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z367 68),Z3589,Z7537,(R u68 Z367 68)⟩,⟨Z1174,(R Z5218 u91 91),Z1174,Z1174⟩,⟨Z2029,Z5831,Z2029,Z2029⟩,⟨Z2701,Z6809,Z2701,Z2701⟩⟩,⟨⟨Z599,Z3829,Z7782,Z599⟩,⟨Z1340,Z5399,Z1340,Z1340⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R u117 Z2847 117),Z6998,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z811,(R (R (R Z4364 u62 62) u91 91) u126 126),Z811,Z811⟩,⟨(R u96 Z1588 96),(R (R Z5570 u62 62) u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2342 u110 110),Z6328,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3012 57),Z7170,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3085 128),Z7224,(R u65 Z21 65)⟩,⟨Z899,(R Z4504 u102 102),Z899,Z899⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5667 u102 102),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2407,Z6422,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z212 65),Z3420,Z7435,(R u65 Z212 65)⟩,⟨Z1076,(R (R Z4732 u62 62) u126 126),Z1076,Z1076⟩,⟨(R u68 Z1862 68),Z5769,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2602,Z6734,Z2602,Z2602⟩⟩,⟨⟨Z440,Z3651,Z7640,Z440⟩,⟨(R u96 Z1219 96),(R (R Z5283 u62 62) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2076,(R (R Z5860 u62 62) u126 126),Z2076,Z2076⟩,⟨(R u53 Z2736 53),Z6846,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z3883,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R Z1419 u32 32),(R Z5456 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2230,Z6178,Z2230,Z2230⟩,⟨Z2908,Z7075,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 (R u53 Z3123 53) 57),Z7275,(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,(R (R Z4584 u62 62) u126 126),Z942,Z942⟩,⟨Z1736,(R Z5693 u102 102),Z1736,Z1736⟩,⟨Z2439,Z6486,Z2439,Z2439⟩⟩,⟨⟨Z291,Z3500,Z7458,Z291⟩,⟨Z1116,(R (R Z5146 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1937,Z5790,Z1937,Z1937⟩,⟨Z2649,Z6755,Z2649,Z2649⟩⟩,⟨⟨(R Z518 u15 15),Z3737,Z7676,(R Z518 u15 15)⟩,⟨(R Z1282 u91 91),(R (R Z5310 u62 62) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2117 121),Z5972,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2754 53),Z6899,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z736 79),Z4174,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1473,(R Z5494 u91 91),Z1473,Z1473⟩,⟨Z2264,Z6246,Z2264,Z2264⟩,⟨(R u121 Z2938 121),Z7108,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3263,Z7333,(R u4 Z145 4)⟩,⟨(R u4 Z984 4),(R (R Z4642 u62 62) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,Z5721,Z1789,Z1789⟩,⟨Z2463,Z6558,Z2463,Z2463⟩⟩,⟨⟨(R u4 Z339 4),Z3550,Z7503,(R u4 Z339 4)⟩,⟨Z1137,Z5189,Z1137,Z1137⟩,⟨Z2009,Z5815,Z2009,Z2009⟩,⟨Z2677,Z6786,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z566 4),Z3793,Z7733,(R u4 Z566 4)⟩,⟨Z1325,Z5367,Z1325,Z1325⟩,⟨Z2166,Z6030,Z2166,Z2166⟩,⟨(R u53 Z2818 53),Z6946,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4308 u62 62) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u96 Z1537 96),Z5534,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2284,Z6302,Z2284,Z2284⟩,⟨(R u121 Z2976 121),Z7135,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3351,Z7408,(R u68 Z166 68)⟩,⟨Z1023,(R (R Z4686 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z5740,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6666,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z3595,Z7575,(R u68 Z378 68)⟩,⟨Z1179,Z5224,Z1179,Z1179⟩,⟨Z2038,Z5836,Z2038,Z2038⟩,⟨Z2707,Z6819,Z2707,Z2707⟩⟩,⟨⟨Z619,Z3835,Z7789,Z619⟩,⟨Z1349,Z5407,Z1349,Z1349⟩,⟨Z2196,Z6106,Z2196,Z2196⟩,⟨(R Z2880 u64 64),Z7040,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4390,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u79 Z1599 79),Z5576,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2347,Z6338,Z2347,Z2347⟩,⟨(R u121 Z3026 121),Z7179,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3090 128),Z7238,(R u65 Z26 65)⟩,⟨Z908,(R (R (R Z4508 u62 62) u102 102) u126 126),Z908,Z908⟩,⟨(R u1 Z1663 1),(R Z5675 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,Z6442,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z219 65),Z3427,Z7441,(R u65 Z219 65)⟩,⟨Z1093,Z5072,Z1093,Z1093⟩,⟨(R u53 Z1874 53),Z5775,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2610,Z6738,Z2610,Z2610⟩⟩,⟨⟨Z464,Z3688,Z7645,Z464⟩,⟨(R u96 Z1228 96),Z5291,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2080 u102 102),Z5867,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u117 Z2740 117),Z6863,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z3915 u91 91),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u96 Z1433 96),(R Z5466 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2236,Z6194,Z2236,Z2236⟩,⟨(R u57 Z2921 57),Z7080,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3211,Z7295,(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,Z4604,Z956,Z956⟩,⟨Z1752,(R Z5698 u102 102),Z1752,Z1752⟩,⟨(R u79 Z2443 79),Z6502,(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R Z306 u15 15),Z3527,Z7466,(R Z306 u15 15)⟩,⟨Z1120,(R (R Z5163 u62 62) u126 126),Z1120,Z1120⟩,⟨Z1977,Z5795,Z1977,Z1977⟩,⟨Z2661,Z6764,Z2661,Z2661⟩⟩,⟨⟨(R u79 Z532 79),Z3750,Z7691,(R u79 Z532 79)⟩,⟨Z1301,(R Z5320 u91 91),Z1301,Z1301⟩,⟨(R u121 Z2125 121),Z5984,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2760 53),Z6919,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4183 u62 62) u126 126),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1496,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1496,Z1496⟩,⟨Z2269,Z6258,Z2269,Z2269⟩,⟨(R u121 Z2942 121),Z7115,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u128 (R u96 Z3299 96) 128),Z7351,(R u4 Z153 4)⟩,⟨(R u4 Z990 4),Z4656,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1799,Z5725,Z1799,Z1799⟩,⟨Z2472,Z6582,Z2472,Z2472⟩⟩,⟨⟨(R u4 Z346 4),Z3574,Z7516,(R u4 Z346 4)⟩,⟨Z1155,Z5194,Z1155,Z1155⟩,⟨Z2016,(R (R Z5821 u62 62) u126 126),Z2016,Z2016⟩,⟨Z2684,Z6791,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z581 68),Z3801,Z7738,(R u68 Z581 68)⟩,⟨Z1330,(R (R Z5380 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2178,Z6044,Z2178,Z2178⟩,⟨(R u53 Z2822 53),Z6964,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4338 u91 91),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1566,Z5541,Z1566,Z1566⟩,⟨Z2292,Z6312,Z2292,Z2292⟩,⟨(R Z2998 u126 126),Z7142,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3357,Z7417,(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),(R (R Z4704 u62 62) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1833 4),(R (R Z5748 u62 62) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6713,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3613,Z7586,(R u1 Z389 1)⟩,⟨Z1185,Z5234,Z1185,Z1185⟩,⟨Z2047,(R (R Z5841 u62 62) u126 126),Z2047,Z2047⟩,⟨Z2716,Z6829,Z2716,Z2716⟩⟩,⟨⟨(R u79 Z640 79),Z3854,Z7820,(R u79 Z640 79)⟩,⟨Z1365,(R (R Z5415 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2210,Z6122,Z2210,Z2210⟩,⟨(R u128 Z2893 128),Z7048,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z859,(R (R Z4413 u62 62) u126 126),Z859,Z859⟩,⟨(R u96 Z1637 96),(R (R Z5584 u62 62) u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u46 Z2353 46),Z6358,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 Z3037 121),Z7190,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3073 u64 64),Z7197,(R u1 Z10 1)⟩,⟨Z887,(R Z4480 u102 102),Z887,Z887⟩,⟨(R u96 Z1643 96),(R Z5657 u102 102),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6379,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3385,Z7425,(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),(R (R Z4716 u62 62) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),Z5754,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2581,Z6719,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z422 65),Z3637,Z7599,(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),Z5261,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2056,(R (R Z5848 u62 62) u126 126),Z2056,Z2056⟩,⟨(R u53 Z2725 53),Z6836,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u14 Z654 14),Z3862,Z7840,(R u14 Z654 14)⟩,⟨Z1398,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1398,Z1398⟩,⟨Z2220,Z6146,Z2220,Z2220⟩,⟨(R u128 Z2899 128),Z7059,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3095 128),Z7252,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4546 u62 62) u126 126),Z917,Z917⟩,⟨(R u65 Z1698 65),(R Z5683 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,Z6458,Z2429,Z2429⟩⟩,⟨⟨Z251,Z3471,Z7448,Z251⟩,⟨Z1103,(R Z5103 u102 102),Z1103,Z1103⟩,⟨(R u117 Z1913 117),(R (R Z5781 u62 62) u126 126),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2635,Z6745,Z2635,Z2635⟩⟩,⟨⟨(R Z491 u78 78),Z3719,Z7653,(R Z491 u78 78)⟩,⟨(R u57 Z1245 57),(R (R Z5301 u62 62) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),Z5954,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2745 117),Z6886,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4146,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R Z1444 u91 91),(R Z5481 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2241,Z6222,Z2241,Z2241⟩,⟨(R u121 Z2930 121),Z7089,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3237,Z7302,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4615 u62 62) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1764 u102 102),(R (R (R Z5707 u62 62) u102 102) u126 126),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2448,Z6526,Z2448,Z2448⟩⟩,⟨⟨(R u79 Z321 79),Z3539,Z7476,(R u79 Z321 79)⟩,⟨Z1125,(R (R Z5176 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1998,Z5801,Z1998,Z1998⟩,⟨Z2667,Z6774,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z554 4),Z3778,Z7700,(R u4 Z554 4)⟩,⟨Z1312,Z5339,Z1312,Z1312⟩,⟨Z2140,Z5994,Z2140,Z2140⟩,⟨(R (R Z2805 u102 102) u126 126),Z6934,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4246 u62 62) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1505,(R Z5507 u91 91),Z1505,Z1505⟩,⟨Z2274,Z6274,Z2274,Z2274⟩,⟨(R u57 Z2948 57),Z7122,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u128 (R Z3311 u126 126) 128),Z7367,(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R (R Z4666 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1813,Z5731,Z1813,Z1813⟩,⟨Z2489,Z6622,Z2489,Z2489⟩⟩,⟨⟨(R u68 Z361 68),Z3583,Z7533,(R u68 Z361 68)⟩,⟨Z1163,(R Z5214 u91 91),Z1163,Z1163⟩,⟨Z2026,Z5827,Z2026,Z2026⟩,⟨Z2695,Z6798,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z590 68),Z3826,Z7757,(R u68 Z590 68)⟩,⟨Z1337,Z5390,Z1337,Z1337⟩,⟨Z2186,Z6062,Z2186,Z2186⟩,⟨(R u117 Z2844 117),Z6992,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5564 u62 62) u126 126),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2321,Z6322,Z2321,Z2321⟩,⟨(R u57 Z3003 57),Z7160,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3078 u64 64),Z7217,(R u1 Z15 1)⟩,⟨Z892,(R Z4492 u102 102),Z892,Z892⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5661 u62 62) u102 102) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2403,Z6406,Z2403,Z2403⟩⟩,⟨⟨(R u65 Z206 65),Z3413,Z7431,(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),(R (R Z4723 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),(R (R Z5766 u62 62) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2599,Z6731,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z430 65),Z3644,Z7618,(R u65 Z430 65)⟩,⟨(R u96 Z1213 96),Z5267,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2065,Z5854,Z2065,Z2065⟩,⟨(R u53 Z2731 53),Z6842,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u14 Z658 14),Z3880,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1415 u32 32),(R (R Z5448 u91 91) u102 102),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2224,Z6162,Z2224,Z2224⟩,⟨(R u128 Z2903 128),Z7071,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3102,Z7263,(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,Z4572,Z938,Z938⟩,⟨Z1729,(R Z5688 u102 102),Z1729,Z1729⟩,⟨(R u79 Z2436 79),Z6471,(R u79 Z2436 79),(R u79 Z2436 79)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3491,Z7454,(R (R Z279 u78 78) u102 102)⟩,⟨Z1113,(R (R (R Z5136 u62 62) u102 102) u126 126),Z1113,Z1113⟩,⟨Z1925,(R (R Z5786 u62 62) u126 126),Z1925,Z1925⟩,⟨Z2646,Z6751,Z2646,Z2646⟩⟩,⟨⟨(R Z514 u15 15),Z3730,Z7665,(R Z514 u15 15)⟩,⟨(R u121 Z1271 121),Z5306,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),Z5968,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2750 117),Z6891,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z733 79),Z4166,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1470,(R Z5490 u91 91),Z1470,Z1470⟩,⟨Z2248,Z6236,Z2248,Z2248⟩,⟨(R u121 Z2935 121),Z7098,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u128 Z3245 128),Z7320,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),Z4635,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,Z5718,Z1782,Z1782⟩,⟨(R u46 Z2458 46),Z6542,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨Z330,Z3546,Z7486,Z330⟩,⟨Z1129,(R (R Z5185 u62 62) u126 126),Z1129,Z1129⟩,⟨Z2003,(R (R Z5809 u62 62) u126 126),Z2003,Z2003⟩,⟨Z2672,Z6783,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z561 4),Z3787,Z7720,(R u4 Z561 4)⟩,⟨Z1319,(R Z5362 u102 102),Z1319,Z1319⟩,⟨Z2151,Z6010,Z2151,Z2151⟩,⟨(R u53 Z2809 53),Z6939,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z749 79),Z4282,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u96 Z1527 96),(R Z5528 u102 102),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2279,Z6286,Z2279,Z2279⟩,⟨(R u57 Z2955 57),Z7128,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3337,Z7400,(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),Z4674,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1817,(R (R Z5736 u62 62) u126 126),Z1817,Z1817⟩,⟨(R u128 Z2499 128),Z6646,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u68 Z371 68),Z3591,Z7540,(R u68 Z371 68)⟩,⟨Z1176,(R Z5219 u91 91),Z1176,Z1176⟩,⟨Z2030,(R (R Z5833 u62 62) u126 126),Z2030,Z2030⟩,⟨Z2703,Z6812,Z2703,Z2703⟩⟩,⟨⟨(R u14 Z605 14),Z3830,Z7784,(R u14 Z605 14)⟩,⟨Z1344,(R (R Z5401 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2191,Z6090,Z2191,Z2191⟩,⟨(R u117 Z2848 117),Z7006,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4368 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5571,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R Z2344 u110 110),Z6330,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3013 57),Z7173,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3087,Z7228,(R u65 Z22 65)⟩,⟨Z901,(R (R (R Z4505 u62 62) u102 102) u126 126),Z901,Z901⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5669 u102 102),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2409,Z6426,Z2409,Z2409⟩⟩,⟨⟨(R u65 Z213 65),Z3422,Z7437,(R u65 Z213 65)⟩,⟨Z1087,(R Z5058 u91 91),Z1087,Z1087⟩,⟨(R u68 Z1863 68),(R (R Z5772 u62 62) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2607,Z6735,Z2607,Z2607⟩⟩,⟨⟨(R u14 Z446 14),Z3675,Z7641,(R u14 Z446 14)⟩,⟨(R u96 Z1222 96),Z5285,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2077 u102 102),(R (R Z5862 u62 62) u126 126),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u117 Z2737 117),Z6849,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z3884,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R Z1420 u32 32),(R Z5457 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2232,Z6182,Z2232,Z2232⟩,⟨(R u57 Z2914 57),Z7076,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 (R u117 Z3142 117) 121),Z7280,(R u68 (R u65 Z62 65) 68)⟩,⟨Z944,Z4596,Z944,Z944⟩,⟨Z1738,(R Z5694 u102 102),Z1738,Z1738⟩,⟨(R u79 Z2440 79),Z6493,(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R Z302 u15 15),Z3501,Z7459,(R Z302 u15 15)⟩,⟨Z1117,(R (R Z5155 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u46 Z1939 46),Z5792,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2658,Z6758,Z2658,Z2658⟩⟩,⟨⟨(R Z519 u15 15),Z3738,Z7679,(R Z519 u15 15)⟩,⟨Z1288,Z5311,Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z5974,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2756 53),Z6902,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z737 79),Z4175,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1479,(R (R (R Z5497 u62 62) u91 91) u126 126),Z1479,Z1479⟩,⟨Z2266,Z6250,Z2266,Z2266⟩,⟨(R u121 Z2939 121),Z7109,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R u128 Z3296 128),Z7334,(R u4 Z146 4)⟩,⟨(R u4 Z986 4),(R (R Z4643 u62 62) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1790,Z5722,Z1790,Z1790⟩,⟨(R u46 Z2465 46),Z6562,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u4 Z340 4),Z3563,Z7509,(R u4 Z340 4)⟩,⟨Z1143,(R (R Z5190 u62 62) u126 126),Z1143,Z1143⟩,⟨Z2010,(R (R Z5816 u62 62) u126 126),Z2010,Z2010⟩,⟨Z2678,Z6787,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z574 68),Z3794,Z7734,(R u68 Z574 68)⟩,⟨Z1326,Z5370,Z1326,Z1326⟩,⟨Z2171,Z6034,Z2171,Z2171⟩,⟨(R u53 Z2819 53),Z6953,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z754 79),Z4309,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5535,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2289,Z6304,Z2289,Z2289⟩,⟨(R u121 Z2980 121),Z7138,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3352,Z7412,(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),(R (R Z4688 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),(R (R Z5741 u62 62) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6678,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z3596,Z7576,(R u68 Z379 68)⟩,⟨Z1180,Z5228,Z1180,Z1180⟩,⟨Z2040,(R (R Z5837 u62 62) u126 126),Z2040,Z2040⟩,⟨Z2713,Z6820,Z2713,Z2713⟩⟩,⟨⟨(R u79 Z637 79),Z3837,Z7794,(R u79 Z637 79)⟩,⟨Z1358,(R (R Z5410 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2198,Z6110,Z2198,Z2198⟩,⟨(R Z2881 u64 64),Z7042,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4392,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1634 96),(R (R Z5579 u62 62) u126 126),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u46 Z2349 46),Z6342,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z3027 121),Z7182,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3091 128),Z7242,(R u65 Z27 65)⟩,⟨Z911,Z4520,Z911,Z911⟩,⟨(R u1 Z1668 1),(R Z5676 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2418,Z6449,Z2418,Z2418⟩⟩,⟨⟨Z225,Z3428,Z7442,Z225⟩,⟨Z1098,(R (R Z5086 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u53 Z1879 53),Z5776,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2611,Z6739,Z2611,Z2611⟩⟩,⟨⟨Z476,Z3689,Z7646,Z476⟩,⟨Z1231,Z5294,Z1231,Z1231⟩,⟨Z2081,(R (R Z5868 u62 62) u126 126),Z2081,Z2081⟩,⟨(R u117 Z2741 117),Z6864,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u14 Z666 14),Z3931,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1435,(R (R (R Z5471 u62 62) u91 91) u126 126),Z1435,Z1435⟩,⟨Z2237,Z6198,Z2237,Z2237⟩,⟨(R u57 Z2922 57),Z7083,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨Z88,(R Z3232 u64 64),Z7296,Z88⟩,⟨(R Z964 u91 91),Z4607,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1760 u102 102),(R Z5699 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2444,Z6506,Z2444,Z2444⟩⟩,⟨⟨(R Z307 u15 15),Z3530,Z7468,(R Z307 u15 15)⟩,⟨Z1121,Z5164,Z1121,Z1121⟩,⟨Z1982,Z5796,Z1982,Z1982⟩,⟨Z2662,Z6767,Z2662,Z2662⟩⟩,⟨⟨(R Z543 u91 91),Z3754,Z7692,(R Z543 u91 91)⟩,⟨Z1302,(R (R (R Z5325 u62 62) u91 91) u126 126),Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z5985,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2763 53),Z6920,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4184 u62 62) u126 126),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1497,(R Z5502 u91 91),Z1497,Z1497⟩,⟨Z2270,Z6262,Z2270,Z2270⟩,⟨(R u121 Z2943 121),Z7118,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u128 (R u96 Z3300 96) 128),Z7353,(R u4 Z154 4)⟩,⟨(R u68 Z999 68),Z4657,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1802,Z5726,Z1802,Z1802⟩,⟨Z2485,Z6589,Z2485,Z2485⟩⟩,⟨⟨(R u4 Z347 4),Z3575,Z7520,(R u4 Z347 4)⟩,⟨Z1156,(R (R Z5206 u62 62) u126 126),Z1156,Z1156⟩,⟨Z2021,Z5822,Z2021,Z2021⟩,⟨Z2690,Z6794,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z583 68),Z3803,Z7739,(R u68 Z583 68)⟩,⟨Z1331,Z5382,Z1331,Z1331⟩,⟨Z2182,Z6046,Z2182,Z2182⟩,⟨(R u117 Z2833 117),Z6972,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z758,(R Z4340 u91 91),Z758,Z758⟩,⟨Z1568,Z5544,Z1568,Z1568⟩,⟨Z2293,Z6313,Z2293,Z2293⟩,⟨Z2999,Z7143,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3359,Z7418,(R u68 Z171 68)⟩,⟨(R u53 Z1043 53),Z4706,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1834 4),(R (R Z5750 u62 62) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6714,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3620,Z7588,(R u1 Z398 1)⟩,⟨Z1186,(R Z5247 u102 102),Z1186,Z1186⟩,⟨Z2050,Z5842,Z2050,Z2050⟩,⟨Z2717,Z6830,Z2717,Z2717⟩⟩,⟨⟨(R u79 Z641 79),Z3858,Z7821,(R u79 Z641 79)⟩,⟨Z1367,(R (R Z5417 u62 62) u126 126),Z1367,Z1367⟩,⟨Z2212,Z6130,Z2212,Z2212⟩,⟨(R u128 Z2894 128),Z7050,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z864,(R (R Z4414 u62 62) u126 126),Z864,Z864⟩,⟨(R u96 Z1638 96),Z5585,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z6362,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u121 Z3039 121),Z7191,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3074 u64 64),Z7199,(R u1 Z12 1)⟩,⟨Z888,(R Z4486 u102 102),Z888,Z888⟩,⟨(R u96 Z1644 96),(R Z5658 u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6390,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3386,Z7426,(R u1 Z180 1)⟩,⟨(R u117 Z1062 117),Z4719,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1851 68),Z5757,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2582,Z6720,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z424 65),Z3639,Z7600,(R u65 Z424 65)⟩,⟨(R Z1208 u32 32),Z5263,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2061,Z5849,Z2061,Z2061⟩,⟨(R u53 Z2726 53),Z6837,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u14 Z655 14),Z3866,Z7846,(R u14 Z655 14)⟩,⟨Z1403,(R Z5430 u91 91),Z1403,Z1403⟩,⟨Z2221,Z6150,Z2221,Z2221⟩,⟨(R u128 Z2900 128),Z7062,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3096 128),Z7254,(R u65 Z32 65)⟩,⟨Z922,(R (R Z4548 u62 62) u126 126),Z922,Z922⟩,⟨(R u65 Z1700 65),(R (R (R Z5685 u62 62) u102 102) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2431 79),Z6466,(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨Z257,Z3472,Z7450,Z257⟩,⟨Z1105,(R (R Z5113 u62 62) u126 126),Z1105,Z1105⟩,⟨(R u117 Z1914 117),Z5783,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2639,Z6746,Z2639,Z2639⟩⟩,⟨⟨(R Z492 u78 78),Z3725,Z7655,(R Z492 u78 78)⟩,⟨(R u57 Z1248 57),Z5302,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2747 117),Z6887,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4154,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1447,(R Z5484 u91 91),Z1447,Z1447⟩,⟨Z2242,Z6224,Z2242,Z2242⟩,⟨(R u121 Z2932 121),Z7092,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u128 Z3242 128),Z7304,(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,Z4622,Z970,Z970⟩,⟨Z1765,Z5709,Z1765,Z1765⟩,⟨Z2454,Z6534,Z2454,Z2454⟩⟩,⟨⟨(R u79 Z322 79),Z3540,Z7477,(R u79 Z322 79)⟩,⟨Z1126,Z5177,Z1126,Z1126⟩,⟨Z1999,Z5802,Z1999,Z1999⟩,⟨Z2668,Z6776,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z555 4),Z3780,Z7702,(R u4 Z555 4)⟩,⟨Z1313,(R Z5352 u102 102),Z1313,Z1313⟩,⟨Z2145,Z5998,Z2145,Z2145⟩,⟨Z2806,Z6935,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4248 u62 62) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u14 Z1506 14),(R (R (R Z5508 u62 62) u91 91) u126 126),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2275,Z6276,Z2275,Z2275⟩,⟨(R u57 Z2949 57),Z7123,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3317,Z7368,(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R (R Z4667 u62 62) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1814,Z5732,Z1814,Z1814⟩,⟨(R u128 Z2490 128),Z6630,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u68 Z365 68),Z3585,Z7534,(R u68 Z365 68)⟩,⟨Z1167,(R Z5215 u91 91),Z1167,Z1167⟩,⟨Z2027,Z5828,Z2027,Z2027⟩,⟨Z2698,Z6800,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z592 68),Z3827,Z7766,(R u68 Z592 68)⟩,⟨Z1338,(R (R Z5395 u62 62) u126 126),Z1338,Z1338⟩,⟨(R Z2187 u110 110),Z6074,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u117 Z2845 117),Z6995,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 Z1583 96),Z5565,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2334,Z6324,Z2334,Z2334⟩,⟨(R u57 Z3010 57),Z7161,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3083 128),Z7220,(R u1 Z18 1)⟩,⟨Z895,(R Z4496 u102 102),Z895,Z895⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5663 u102 102),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2404,Z6410,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z207 65),Z3417,Z7432,(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),(R (R Z4724 u62 62) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),Z5767,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2600,Z6732,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z431 65),Z3647,Z7633,(R u65 Z431 65)⟩,⟨(R u96 Z1216 96),(R (R Z5275 u62 62) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2066,(R (R Z5855 u62 62) u126 126),Z2066,Z2066⟩,⟨(R u53 Z2732 53),Z6843,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z3881,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R Z1417 u32 32),(R (R (R (R Z5452 u62 62) u91 91) u102 102) u126 126),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2225,Z6170,Z2225,Z2225⟩,⟨Z2904,Z7072,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 (R u53 Z3116 53) 57),Z7269,(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,Z4580,Z940,Z940⟩,⟨Z1734,(R (R (R Z5691 u62 62) u102 102) u126 126),Z1734,Z1734⟩,⟨(R u79 Z2437 79),Z6474,(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3493,Z7455,(R (R Z280 u78 78) u102 102)⟩,⟨Z1114,(R Z5137 u102 102),Z1114,Z1114⟩,⟨Z1931,(R (R Z5788 u62 62) u126 126),Z1931,Z1931⟩,⟨Z2647,Z6752,Z2647,Z2647⟩⟩,⟨⟨(R Z515 u15 15),Z3732,Z7673,(R Z515 u15 15)⟩,⟨(R u121 Z1279 121),(R (R Z5308 u62 62) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z5969,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2751 117),Z6892,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z734 79),Z4167,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1471,(R (R (R Z5492 u62 62) u91 91) u126 126),Z1471,Z1471⟩,⟨Z2252,Z6238,Z2252,Z2252⟩,⟨(R u121 Z2936 121),Z7101,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R u128 Z3246 128),Z7323,(R u4 Z143 4)⟩,⟨(R u4 Z980 4),Z4636,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,Z5719,Z1787,Z1787⟩,⟨Z2459,Z6546,Z2459,Z2459⟩⟩,⟨⟨Z334,Z3547,Z7501,Z334⟩,⟨Z1134,Z5186,Z1134,Z1134⟩,⟨Z2004,(R (R Z5812 u62 62) u126 126),Z2004,Z2004⟩,⟨Z2673,Z6784,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z563 4),Z3789,Z7721,(R u4 Z563 4)⟩,⟨Z1320,Z5365,Z1320,Z1320⟩,⟨(R u46 Z2154 46),Z6018,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u53 Z2810 53),Z6940,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z750 79),Z4299,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 Z1528 96),(R Z5529 u102 102),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2280,Z6294,Z2280,Z2280⟩,⟨(R u121 Z2974 121),Z7131,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3339,Z7402,(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),Z4676,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,Z5737,Z1818,Z1818⟩,⟨(R u128 Z2500 128),Z6654,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u68 Z372 68),Z3593,Z7567,(R u68 Z372 68)⟩,⟨Z1177,(R (R (R Z5220 u62 62) u91 91) u126 126),Z1177,Z1177⟩,⟨Z2032,Z5834,Z2032,Z2032⟩,⟨Z2704,Z6813,Z2704,Z2704⟩⟩,⟨⟨(R u14 Z609 14),Z3832,Z7785,(R u14 Z609 14)⟩,⟨Z1346,Z5402,Z1346,Z1346⟩,⟨Z2193,Z6094,Z2193,Z2193⟩,⟨Z2859,Z7022,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z840 65),Z4379,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u79 Z1593 79),Z5572,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2345 u110 110),Z6332,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3014 57),Z7175,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3088,Z7229,(R u65 Z24 65)⟩,⟨Z903,(R (R (R Z4506 u62 62) u102 102) u126 126),Z903,Z903⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5670 u62 62) u102 102) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2412,Z6430,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z214 65),Z3424,Z7438,(R u65 Z214 65)⟩,⟨Z1088,Z5059,Z1088,Z1088⟩,⟨(R u68 Z1864 68),Z5773,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2608,Z6736,Z2608,Z2608⟩⟩,⟨⟨(R u14 Z452 14),Z3683,Z7643,(R u14 Z452 14)⟩,⟨(R u96 Z1223 96),Z5288,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2078 u102 102),(R (R Z5864 u62 62) u126 126),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u117 Z2738 117),Z6851,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u14 Z663 14),Z3885,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1431 96),(R (R (R Z5462 u62 62) u91 91) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2233,Z6186,Z2233,Z2233⟩,⟨(R u57 Z2918 57),Z7077,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 (R u117 Z3148 117) 121),Z7281,(R u68 (R u65 Z63 65) 68)⟩,⟨Z947,Z4600,Z947,Z947⟩,⟨Z1740,(R Z5695 u102 102),Z1740,Z1740⟩,⟨Z2441,Z6494,Z2441,Z2441⟩⟩,⟨⟨(R Z303 u15 15),Z3503,Z7461,(R Z303 u15 15)⟩,⟨Z1118,Z5157,Z1118,Z1118⟩,⟨(R u46 Z1942 46),Z5793,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2659,Z6759,Z2659,Z2659⟩⟩,⟨⟨Z523,Z3739,Z7685,Z523⟩,⟨Z1299,(R (R Z5312 u62 62) u126 126),Z1299,Z1299⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2757 53),Z6904,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z738 79),Z4179,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1481,(R Z5498 u91 91),Z1481,Z1481⟩,⟨Z2267,Z6254,Z2267,Z2267⟩,⟨(R u121 Z2940 121),Z7111,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R u128 (R u96 Z3297 96) 128),Z7343,(R u4 Z147 4)⟩,⟨(R u4 Z987 4),(R (R Z4644 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1793,(R (R Z5723 u62 62) u126 126),Z1793,Z1793⟩,⟨(R u46 Z2467 46),Z6574,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u4 Z341 4),Z3564,Z7510,(R u4 Z341 4)⟩,⟨Z1146,Z5191,Z1146,Z1146⟩,⟨Z2012,Z5817,Z2012,Z2012⟩,⟨Z2680,Z6788,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z577 68),Z3795,Z7735,(R u68 Z577 68)⟩,⟨Z1328,(R (R Z5371 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2176,Z6038,Z2176,Z2176⟩,⟨(R u53 Z2820 53),Z6960,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z755 79),Z4310,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨Z2290,Z6306,Z2290,Z2290⟩,⟨(R u121 Z2981 121),Z7139,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3353,Z7413,(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),Z4695,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R (R Z5745 u62 62) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6682,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z384,Z3606,Z7578,Z384⟩,⟨Z1181,Z5232,Z1181,Z1181⟩,⟨Z2044,Z5838,Z2044,Z2044⟩,⟨Z2714,Z6823,Z2714,Z2714⟩⟩,⟨⟨(R u79 Z638 79),Z3839,Z7801,(R u79 Z638 79)⟩,⟨Z1363,Z5411,Z1363,Z1363⟩,⟨Z2200,Z6114,Z2200,Z2200⟩,⟨(R Z2883 u64 64),Z7043,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4396,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1635 96),(R (R Z5582 u62 62) u126 126),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u46 Z2350 46),Z6350,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z3028 121),Z7185,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3092,Z7245,(R u65 Z28 65)⟩,⟨Z913,Z4524,Z913,Z913⟩,⟨(R u65 Z1689 65),(R Z5677 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u15 15),Z6450,(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨Z228,Z3430,Z7444,Z228⟩,⟨Z1099,(R Z5088 u91 91),Z1099,Z1099⟩,⟨(R u53 Z1885 53),(R (R Z5777 u62 62) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2613,Z6740,Z2613,Z2613⟩⟩,⟨⟨Z482,Z3690,Z7647,Z482⟩,⟨Z1235,(R (R Z5296 u62 62) u126 126),Z1235,Z1235⟩,⟨(R Z2082 u102 102),(R (R Z5869 u62 62) u126 126),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 Z2742 117),Z6869,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z3959,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1436,(R Z5474 u91 91),Z1436,Z1436⟩,⟨Z2238,Z6206,Z2238,Z2238⟩,⟨(R u57 Z2927 57),Z7084,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3233 u64 64),Z7297,(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,Z4612,Z966,Z966⟩,⟨(R Z1761 u102 102),(R (R (R Z5700 u62 62) u102 102) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u79 Z2445 79),Z6510,(R u79 Z2445 79),(R u79 Z2445 79)⟩⟩,⟨⟨Z310,Z3531,Z7469,Z310⟩,⟨Z1122,Z5165,Z1122,Z1122⟩,⟨Z1984,Z5797,Z1984,Z1984⟩,⟨Z2663,Z6768,Z2663,Z2663⟩⟩,⟨⟨Z546,Z3756,Z7694,Z546⟩,⟨Z1305,(R Z5326 u91 91),Z1305,Z1305⟩,⟨(R u121 Z2128 121),Z5986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2780 117),Z6921,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z742 79),Z4187,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1498,(R (R (R Z5504 u62 62) u91 91) u126 126),Z1498,Z1498⟩,⟨Z2271,Z6266,Z2271,Z2271⟩,⟨(R u121 Z2944 121),Z7119,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u128 (R u96 Z3308 96) 128),Z7356,(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),Z4658,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1803,Z5728,Z1803,Z1803⟩,⟨(R u128 Z2486 128),Z6590,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u4 Z351 4),Z3577,Z7522,(R u4 Z351 4)⟩,⟨Z1158,Z5207,Z1158,Z1158⟩,⟨Z2022,Z5823,Z2022,Z2022⟩,⟨Z2691,Z6795,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z586 68),Z3806,Z7751,(R u68 Z586 68)⟩,⟨Z1334,Z5383,Z1334,Z1334⟩,⟨(R Z2183 u110 110),Z6050,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u117 Z2835 117),Z6976,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4344 u91 91),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1571,(R (R Z5549 u62 62) u126 126),Z1571,Z1571⟩,⟨Z2294,Z6314,Z2294,Z2294⟩,⟨(R u57 Z3000 57),Z7146,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3373,Z7421,(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),Z4708,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),Z5751,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6715,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3632,Z7591,(R u65 Z415 65)⟩,⟨Z1192,(R Z5251 u102 102),Z1192,Z1192⟩,⟨Z2052,Z5843,Z2052,Z2052⟩,⟨Z2718,Z6831,Z2718,Z2718⟩⟩,⟨⟨Z644,Z3859,Z7824,Z644⟩,⟨Z1394,(R Z5424 u91 91),Z1394,Z1394⟩,⟨Z2216,Z6134,Z2216,Z2216⟩,⟨(R u128 Z2896 128),Z7053,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z879,(R (R Z4415 u62 62) u126 126),Z879,Z879⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5586 u62 62) u126 126),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6366,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R Z3050 u91 91),Z7192,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33859 ok33859)
