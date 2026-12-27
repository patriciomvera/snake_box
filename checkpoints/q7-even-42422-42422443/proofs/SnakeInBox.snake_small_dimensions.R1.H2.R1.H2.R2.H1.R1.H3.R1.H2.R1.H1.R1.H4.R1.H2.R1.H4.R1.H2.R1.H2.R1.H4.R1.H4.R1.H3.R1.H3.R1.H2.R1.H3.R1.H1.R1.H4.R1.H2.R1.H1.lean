import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s38641 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293455) (lf 8117315066942334484492) (lf 90117)) (node (lf 88858040197222780681601030) (lf 1144014369836744758) (lf 8117423166527531106340) (lf 88858040197222780681601030)) (node (lf 69823216705583) (lf 918833286741590068) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241853473) (lf 1022435872064864268) (lf 6241853473) (lf 6241853473))) (node (node (lf 1384593) (lf 3309885) (lf 8191201123528620867598) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 16107217008) (lf 8117504242315940200504) (lf 90673421238059478307651596)) (node (lf 1035937878814244998) (lf 1080963973644058678) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909355) (lf 1022408385213284378) (lf 909355) (lf 909355))) (node (node (lf 5570256915) (lf 3457393) (lf 8191048005539336503318) (lf 5570256915)) (node (lf 11879702673) (lf 6715425585324827770924) (lf 11879702673) (lf 11879702673)) (node (lf 52232238784527) (lf 139651667968076) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057856721) (lf 1022421580158320678) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627467) (lf 1144008872278605868) (lf 1044926379994693664) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 819750796404375598) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 15436021862) (lf 8120901719) (lf 8120901719)) (node (lf 13872496543863466164312) (lf 1130522266477199422) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1204359) (lf 3277083) (lf 8191210129628363997196) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1135009369739460666) (lf 7674692302657953431590) (lf 8486322024707295297670)) (node (lf 140200551866551) (lf 139650057355316) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280612) (lf 1022425976594284558) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403045515) (lf 3342663) (lf 8191345238716696985614) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 117655797940229) (lf 8191291220809935880252) (lf 8707709976289488486564)) (node (lf 14027399367) (lf 12482887738) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 137999715434528) (lf 2056395) (lf 2056395))) (node (node (lf 810731505810817156) (lf 3375485) (lf 7969822184643240591382) (lf 810731505810817156)) (node (lf 12550856883) (lf 102266124582956) (lf 12550856883) (lf 12550856883)) (node (lf 7583965201) (lf 819278) (lf 7583965201) (lf 7583965201)) (node (lf 974899) (lf 936845487771353136) (lf 974899) (lf 974899))) (node (node (lf 120958896783500) (lf 95666437914670) (lf 855787287454646304) (lf 120958896783500)) (node (lf 12416622761) (lf 1035923578652573742) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961290) (lf 1135024762163855446) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020088513050675347516) (lf 1130525565549002822) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1351813) (lf 3440941) (lf 7674512145478718750734) (lf 1351813)) (node (lf 11879653541) (lf 1089614) (lf 6936804530807277813808) (lf 11879653541)) (node (lf 104466222612656) (lf 1144013269855305780) (lf 104466222612656) (lf 104466222612656)) (node (lf 9076843046387410583718) (lf 1022421578950361108) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 7674584206371291693076) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 131950455947364) (lf 8191345265104976052286) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 8043744288718243676218) (lf 13758980235) (lf 13758980235)) (node (lf 16175177933) (lf 114355853721632) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972893719) (lf 131950455947269) (lf 8560289131788860375062) (lf 5972893719)) (node (lf 101716973740181) (lf 117659287601196) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 126450683117646) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 1022435875017654328) (lf 2056371) (lf 2056371))) (node (node (lf 122058542629006) (lf 98964972617780) (lf 972886377069330464) (lf 122058542629006)) (node (lf 9224218816401005428890) (lf 9298140893534214635566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869901) (lf 1144040757645852772) (lf 6241869901) (lf 6241869901)) (node (lf 17114587327) (lf 1130525567025397852) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 204817) (lf 3522871) (lf 7674584203072756809742) (lf 204817)) (node (lf 11745452171) (lf 139646903238734) (lf 8191345257408394657840) (lf 11745452171)) (node (lf 112713432342723) (lf 1135007169977630774) (lf 112713432342723) (lf 112713432342723)) (node (lf 108807751488355205487591464) (lf 1022413882503069718) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5435957261) (lf 3408231) (lf 8117414150532183326740) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 1144046255204073479) (lf 8117540284307098763344) (lf 8781505959783715651726)) (node (lf 121509793849485) (lf 1144016568390189114) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 1022420480512458788) (lf 16175194343) (lf 16175194343))) (node (node (lf 50031738707979) (lf 11543814188) (lf 7969930273233320935450) (lf 50031738707979)) (node (lf 31339772796951) (lf 1035922480349102124) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653084887) (lf 131955757547606) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147495) (lf 972880880249536572) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528894341157) (lf 918834388467810358) (lf 6936768495413189017636) (lf 55528894341157)) (node (lf 12685107373) (lf 100067638165556) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938767) (lf 1022399588180606988) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178761) (lf 738667307118886924) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286727) (lf 3227925) (lf 7674638245168773726220) (lf 286727)) (node (lf 88859811120685952352403462) (lf 102259816349703) (lf 7969930278730879074340) (lf 88859811120685952352403462)) (node (lf 1432213954964668462) (lf 12080234548) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1585318752055656480) (lf 1044959917515800588) (lf 1585318752055656480) (lf 1585318752055656480))) (node (node (lf 1646761) (lf 3547567) (lf 7305793436785970806798) (lf 1646761)) (node (lf 97318390292621) (lf 1106040) (lf 8560262128882793775160) (lf 97318390292621)) (node (lf 1646665) (lf 9298194941127789690934) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 846761398985261082) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403111059) (lf 3391859) (lf 972859988789952534) (lf 10403111059)) (node (lf 16174686381) (lf 98967589650476) (lf 16174686381) (lf 16174686381)) (node (lf 100949364581849158054887438) (lf 1035940071327170636) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507057660081) (lf 1022431475763118118) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12684845205) (lf 819750798618968110) (lf 882802288551657504) (lf 12684845205)) (node (lf 9076653868811560468630) (lf 837765193437495342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900403601495359512) (lf 138554572243056) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1024123) (lf 1022431477776384068) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3277089) (lf 7674737324360576057356) (lf 1335435)) (node (lf 3825541159) (lf 13690830853) (lf 7305766428382346068006) (lf 3825541159)) (node (lf 140200551833775) (lf 9298140896832749518900) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214782563847118798918) (lf 1022435872199081998) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3408207) (lf 8191029990041315360788) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1080983764853276679) (lf 8560262131081817030716) (lf 8707709976289488437388)) (node (lf 14564270277) (lf 1080966172667134010) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 138000520839200) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 3473789) (lf 8191201127926667378710) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 9297996777246626889772) (lf 12550824083) (lf 12550824083)) (node (lf 131955422757064) (lf 16912449614) (lf 131955422757064) (lf 131955422757064)) (node (lf 111830139851395718072385586) (lf 1022438073504071728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819062935) (lf 95666438078510) (lf 990895278289027104) (lf 12819062935)) (node (lf 34638710399003) (lf 1144009971320078382) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 1135024762164019286) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549821) (lf 1022438075651555408) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 188423) (lf 3457327) (lf 693632410088325134) (lf 188423)) (node (lf 15637815465) (lf 119855827861582) (lf 7674692308155511570480) (lf 15637815465)) (node (lf 13624713411) (lf 102266795671606) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 1022431474555158548) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 7010510426915794632724) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 139647037456484) (lf 7969930296323065118788) (lf 97318524510351)) (node (lf 44535388921869) (lf 9371909862027747311674) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 138003205521440) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825475609) (lf 783720902088310828) (lf 999883785980084250) (lf 3825475609)) (node (lf 103916265447589) (lf 11543707692) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 139646433263694) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1022439173552586808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2617548835) (lf 98964972798004) (lf 990906273405468704) (lf 2617548835)) (node (lf 68723570860085) (lf 1135002771931299886) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766861) (lf 1144052852273938532) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072817) (lf 639588115048153100) (lf 2072817) (lf 2072817)))) (node (node (node (lf 598041) (lf 3277113) (lf 7674593210272011567118) (lf 598041)) (node (lf 1417261) (lf 14362402902) (lf 7674692312553558081592) (lf 1417261)) (node (lf 112163609419908) (lf 126456051843126) (lf 112163609419908) (lf 112163609419908)) (node (lf 131957033582760) (lf 1022424877619511318) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9731956877) (lf 3211625) (lf 7969849205141493235732) (lf 9731956877)) (node (lf 62125695688749) (lf 138547525812344) (lf 8560280156475442823248) (lf 62125695688749)) (node (lf 121510062301325) (lf 112156897558604) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 936838889090973732) (lf 16040911023) (lf 16040911023))) (node (node (lf 1270064576834265098) (lf 981879285692973100) (lf 792723697592205344) (lf 1270064576834265098)) (node (lf 34638307581975) (lf 1135001672419835948) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 14630551642) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 1022438074309378108) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517145063587) (lf 12214919222) (lf 8560081973902582349860) (lf 99517145063587)) (node (lf 1548469) (lf 9297978767246163886132) (lf 1548469) (lf 1548469)) (node (lf 140202699612375) (lf 1022407284762116108) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 855760899175350284) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 8560081960708442816524) (lf 548875)) (node (lf 100617059360931) (lf 963872580610506757) (lf 8191345250811324891172) (lf 100617059360931)) (node (lf 12819292335) (lf 1144013269854961716) (lf 12819292335) (lf 12819292335)) (node (lf 811075) (lf 1022407284896333838) (lf 811075) (lf 811075))) (node (node (lf 1812045835) (lf 3260741) (lf 8117459183229922230286) (lf 1812045835)) (node (lf 130304007577765) (lf 16912539772) (lf 8191210156016643063868) (lf 130304007577765)) (node (lf 7047028807) (lf 1144014369366933558) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 1022431474957811738) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 3252619) (lf 8191093041535610290198) (lf 1220629)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 8855473095452583051340) (lf 5436465229) (lf 5436465229)) (node (lf 16174948529) (lf 1044959919260631078) (lf 16174948529) (lf 16174948529))) (node (node (lf 14832607387) (lf 837765192095219719) (lf 999895880608120864) (lf 14832607387)) (node (lf 66524279136297) (lf 9297996778346138517550) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311374549144) (lf 139654889193596) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072827) (lf 1022439174357893188) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597603) (lf 3260709) (lf 8191291194421656813580) (lf 1597603)) (node (lf 7046766629) (lf 112156897542151) (lf 8191210143922015158310) (lf 7046766629)) (node (lf 1564861) (lf 98964100382772) (lf 1564861) (lf 1564861)) (node (lf 131407277777095) (lf 124804502126612) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 3539279) (lf 828743699054985236) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 119855828107354) (lf 8191246185913173721150) (lf 26941189349391)) (node (lf 15638143177) (lf 117660227125306) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 124807186710560) (lf 7584194605) (lf 7584194605))) (node (node (lf 12282159251) (lf 3383707) (lf 8191237156723686408214) (lf 12282159251)) (node (lf 33538930286613) (lf 918828888695078956) (lf 33538930286613) (lf 33538930286613)) (node (lf 131955422724240) (lf 1080981565829988430) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007251) (lf 846777891659677752) (lf 2007251) (lf 2007251))) (node (node (lf 14966841499) (lf 1135002772669693998) (lf 972881979022753824) (lf 14966841499)) (node (lf 94905178124558541550665754) (lf 126455514972206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 1144034160576069722) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902529118) (lf 1044959922079203408) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1237127) (lf 3244337) (lf 855761998686978062) (lf 1237127)) (node (lf 3959791659) (lf 131950321729614) (lf 7674701315354766327856) (lf 3959791659)) (node (lf 14161633475) (lf 9371783759039157452854) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 1022439171136667668) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 783705509597364358) (lf 3514795) (lf 8191147083631627206676) (lf 783705509597364358)) (node (lf 105015240155279) (lf 126452897874022) (lf 8560262135479863541828) (lf 105015240155279)) (node (lf 51132727140365) (lf 9371927876426256826426) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 124809468690464) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393367) (lf 810742494416699399) (lf 7969786158045244817434) (lf 12416393367)) (node (lf 134702322458773) (lf 9298122878036193493036) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641372183) (lf 1135039055815114830) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 1022421581634715708) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013838499) (lf 1035926879402246196) (lf 999917870841004064) (lf 12013838499)) (node (lf 1423205656064114732) (lf 9298194936729743179822) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 138553297944780) (lf 9372081023002843512934) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227907) (lf 666609712812425228) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253511) (lf 3391803) (lf 7969786151448175050766) (lf 1253511)) (node (lf 26941055082509) (lf 14630838362) (lf 7674701319752812838968) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 139650191573046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033337000) (lf 1022435872735952918) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 14026940557) (lf 3359083) (lf 8191237155624174780436) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 1144052852273938439) (lf 8560289170271767347292) (lf 11215841098488869093392)) (node (lf 8707854109071898132676) (lf 1144026463994495052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992464) (lf 1022438072698765348) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1794203) (lf 1080958476085460997) (lf 990882084149297184) (lf 1794203)) (node (lf 93696104730988573316399126) (lf 98967723868206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 138553095848026) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 1044938474623098940) (lf 17114783975) (lf 17114783975))) (node (node (lf 774711505958748292) (lf 1080963973643681799) (lf 8117396144929766834212) (lf 774711505958748292)) (node (lf 2072765) (lf 102266661453876) (lf 2072765) (lf 2072765)) (node (lf 139652943790294) (lf 846753702403866636) (lf 139652943790294) (lf 139652943790294)) (node (lf 3244301) (lf 999876089398689804) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 7969840193544191967244) (lf 1204357)) (node (lf 6715398561535624495238) (lf 1080966172666970119) (lf 7674674288259443916838) (lf 6715398561535624495238)) (node (lf 17114325167) (lf 126455917625396) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 846754801915494414) (lf 1859747) (lf 1859747))) (node (node (lf 9597722763) (lf 3211591) (lf 8191291195521168441358) (lf 9597722763)) (node (lf 103915460010125) (lf 17046757502) (lf 8191246184813662093372) (lf 103915460010125)) (node (lf 5973352521) (lf 918836585276473402) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 1022439171539320858) (lf 1958091) (lf 1958091))) (node (node (lf 1243022086067363844) (lf 3449251) (lf 7969786155846221561878) (lf 1243022086067363844)) (node (lf 12282405043) (lf 8043600165833586163756) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434513) (lf 9372026965513663807564) (lf 62127843434513) (lf 62127843434513)) (node (lf 958547) (lf 1022421580829409328) (lf 958547) (lf 958547))) (node (node (lf 14832607373) (lf 11678031918) (lf 936849882931986464) (lf 14832607373)) (node (lf 11511308765289616048152) (lf 11677581358) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133398278171) (lf 9298140915524447191126) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 1130517868967493702) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3227943) (lf 8560280119092047478796) (lf 303109)) (node (lf 11342766245) (lf 1135019264605519877) (lf 8117540261217354580006) (lf 11342766245)) (node (lf 12685090993) (lf 9371981916323250487348) (lf 12685090993) (lf 12685090993)) (node (lf 131407143297191) (lf 1022413882368851988) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835723) (lf 3490135) (lf 999880487445200916) (lf 112711552835723)) (node (lf 34637904994319) (lf 126450683117575) (lf 8560226103384309628990) (lf 34637904994319)) (node (lf 5167996939) (lf 131953878499386) (lf 5167996939) (lf 5167996939)) (node (lf 8389501005) (lf 124807723647008) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253401) (lf 3506559) (lf 8117540252421261557782) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 981879282807193644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586627) (lf 1080983764853276750) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 1022424879901212728) (lf 2023635) (lf 2023635))) (node (node (lf 14966841487) (lf 1144009971924451374) (lf 990899676335603744) (lf 14966841487)) (node (lf 105015911211163) (lf 139649654702126) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 1144034160576233562) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457101795695841518534718) (lf 1022439175700070488) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 139271) (lf 3424565) (lf 990869989521358862) (lf 139271)) (node (lf 12550774955) (lf 8053702663) (lf 8117504237917893689392) (lf 12550774955)) (node (lf 11953832472922519257092) (lf 12214452278) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642313) (lf 124804636344342) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288473615) (lf 3457381) (lf 8191183112428646236180) (lf 3288473615)) (node (lf 131403384938639) (lf 1144040758250029158) (lf 8560226107782356140102) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 1144016568390025274) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 1022408385884373028) (lf 7449927727) (lf 7449927727))) (node (node (lf 14564139161) (lf 918828890909671468) (lf 7674701303260138422298) (lf 14564139161)) (node (lf 9002839869819446395028) (lf 9371927868729675431980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 1144052852273938510) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549813) (lf 1022425979681292348) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 1144013269854748677) (lf 1044957166320730144) (lf 1351717)) (node (lf 1548475) (lf 1135002771931463726) (lf 1548475) (lf 1548475)) (node (lf 8523604059) (lf 138001326563388) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 7674512144379207122956) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253509) (lf 3522875) (lf 7674674275065304383502) (lf 1253509)) (node (lf 33538124849165) (lf 15435874309) (lf 7674728341350577111096) (lf 33538124849165)) (node (lf 127007083520195) (lf 981884781036519478) (lf 127007083520195) (lf 127007083520195)) (node (lf 892971) (lf 1044959918186889238) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 3285391) (lf 8560226080294565445652) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 95669054717996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8707854107422429315212) (lf 126457528238156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074417) (lf 1022418281623388198) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14698111115) (lf 94566053412871) (lf 855775192826560544) (lf 14698111115)) (node (lf 101717107859607) (lf 819750794927980590) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 983140) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 936853182742134846) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368103) (lf 1135007169977434117) (lf 7969840206738331500580) (lf 1368103)) (node (lf 16980091053) (lf 9297996781644673400884) (lf 16980091053) (lf 16980091053)) (node (lf 6376071249) (lf 1022424876948422668) (lf 6376071249) (lf 6376071249)) (node (lf 3162383) (lf 7969732107153134878732) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 8191102043237306908684) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1144014369366392839) (lf 8191210142822503530532) (lf 88859811084653856798556166)) (node (lf 69823216672815) (lf 8486421107193269551156) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241787937) (lf 1022438071088152588) (lf 6241787937) (lf 6241787937))) (node (node (lf 1646737) (lf 3162431) (lf 7674701296663068655630) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 16107233392) (lf 8191291218610912624696) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 1135007169977810998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 1130494776270176282) (lf 811083) (lf 811083))) (node (node (lf 10134659219) (lf 3482023) (lf 747680004065984534) (lf 10134659219)) (node (lf 16174686383) (lf 6862999537914772619308) (lf 16174686383) (lf 16174686383)) (node (lf 52232104501263) (lf 9298122895628379537484) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057856689) (lf 1022424878693253158) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14698111115) (lf 1144008871808172039) (lf 828759092217905184) (lf 14698111115)) (node (lf 9076653869361651925142) (lf 819750797746552878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401625) (lf 138553901154406) (lf 5973401625) (lf 5973401625)) (node (lf 13872496543863466164280) (lf 1022438074443595838) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335431) (lf 3178785) (lf 7674728317161321299980) (lf 1335431)) (node (lf 1384489) (lf 1144016568389681159) (lf 7969840207837843128358) (lf 1384489)) (node (lf 12819325103) (lf 8043744285419708792884) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 936826794463068174) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476787339) (lf 3457357) (lf 8560280120191559106574) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 117656804851798) (lf 8560226102284798001212) (lf 8707655931444491223180)) (node (lf 14564270279) (lf 963872580610670650) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 124805710135328) (lf 2056363) (lf 2056363))) (node (node (lf 1237015) (lf 3391869) (lf 8117396137233185439766) (lf 1237015)) (node (lf 12282388643) (lf 7896044227642150830124) (lf 12282388643) (lf 12282388643)) (node (lf 101553901283135817486237712) (lf 15435874382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 1130517867491098672) (lf 811091) (lf 811091))) (node (node (lf 990895282450497676) (lf 1035923580733145134) (lf 891816085010481184) (lf 990895282450497676)) (node (lf 12416622745) (lf 1080959575597367342) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961242) (lf 1144031961552814166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050675216444) (lf 1044959921408114758) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1613957) (lf 3457325) (lf 6124994650483552600078) (lf 1613957)) (node (lf 12416524453) (lf 1105998) (lf 7231952435987167510576) (lf 12416524453)) (node (lf 4765294659) (lf 9372080995515052818484) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1022424877485293588) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 3473755) (lf 8117306064141126238228) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 8926462052) (lf 8560289153779092930622) (lf 91277957880799342247591950)) (node (lf 14698504387) (lf 8855401027962940342330) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 124808529051680) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214797333) (lf 131950321729543) (lf 792718200034033690) (lf 2214797333)) (node (lf 103915996995749) (lf 119858310889516) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 131948912345166) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 1130522266074546232) (lf 1859795) (lf 1859795))) (node (node (lf 122058542596238) (lf 12080685108) (lf 999907975236206624) (lf 122058542596238)) (node (lf 9224227823600260169882) (lf 1035923578652753966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369947) (lf 1144046255204073572) (lf 8389369947) (lf 8389369947)) (node (lf 9408965512754617893054) (lf 1044959922884509788) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 335889) (lf 3178809) (lf 6936723447322287325198) (lf 335889)) (node (lf 12550758563) (lf 139647037456462) (lf 8560280138883256778800) (lf 12550758563)) (node (lf 918844288368394372) (lf 117659958689846) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205353373736) (lf 1022418280549646358) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3288604689) (lf 3424615) (lf 8191201126827155750932) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 1144046255808168048) (lf 8191327260602071187536) (lf 8781505959783715618958)) (node (lf 121510062301381) (lf 9372080998813587701818) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114734831) (lf 1022421580024102948) (lf 17114734831) (lf 17114734831))) (node (node (lf 1270046982567772170) (lf 11543085063) (lf 8560226083593100328986) (lf 1270046982567772170)) (node (lf 34638441930791) (lf 9371981911925203976236) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 14362280022) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 1022435875286089788) (lf 8121147479) (lf 8121147479))) (node (node (lf 88253503491431971867082756) (lf 100064484245558) (lf 7674638258362913259556) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 8043600170231632674868) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451415) (lf 1022401787203895308) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211529) (lf 792710503452639244) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 7969786150348663422988) (lf 548871)) (node (lf 100617059377319) (lf 102263641718842) (lf 8191291207615796346916) (lf 100617059377319)) (node (lf 12819325111) (lf 981883680853704756) (lf 12819325111) (lf 12819325111)) (node (lf 1585318752055590944) (lf 1022398488803180558) (lf 1585318752055590944) (lf 1585318752055590944))) (node (node (lf 7379454317793767374980) (lf 3178821) (lf 7674728318260832927758) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 16912449541) (lf 8191345261806441168952) (lf 95119232770189)) (node (lf 4899528773) (lf 9371981917422762115126) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 1022420479841370138) (lf 1958125) (lf 1958125))) (node (node (lf 12013723795) (lf 3424627) (lf 990874387567869974) (lf 12013723795)) (node (lf 16174686377) (lf 7896017206044386557996) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465358) (lf 1080976068271964236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145169) (lf 1022435873809694758) (lf 16175145169) (lf 16175145169))) (node (node (lf 14832328853) (lf 819750793317302279) (lf 936845484885409824) (lf 14832328853)) (node (lf 1515577) (lf 102266258800686) (lf 1515577) (lf 1515577)) (node (lf 14564376776) (lf 139654083887216) (lf 14564376776) (lf 14564376776)) (node (lf 1040507) (lf 1130517868833275972) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3178789) (lf 8117459182130410602508) (lf 1597579)) (node (lf 7046766631) (lf 13691297868) (lf 7674701309857208188966) (lf 7046766631)) (node (lf 17114325175) (lf 9371927873127721943092) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563847118798886) (lf 1130522263255973902) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217674763) (lf 3440975) (lf 8191048004439824875540) (lf 42334217674763)) (node (lf 1433647) (lf 1080983766396960858) (lf 8191345264005464424508) (lf 1433647)) (node (lf 15638012101) (lf 102262635085882) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 124806918242336) (lf 7584194661) (lf 7584194661))) (node (node (lf 10256777044238889312262) (lf 3506557) (lf 7674701301061115166742) (lf 10256777044238889312262)) (node (lf 6863008549520194945170) (lf 9371783753541599313964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912656949392) (lf 17046683726) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023669) (lf 1022439173015715888) (lf 2023669) (lf 2023669))) (node (node (lf 14966546583) (lf 95666572296238) (lf 999902477677985824) (lf 14966546583)) (node (lf 33539064422427) (lf 117659421818926) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610379350227) (lf 9372081014206750490710) (lf 122610379350227) (lf 122610379350227)) (node (lf 16980353213) (lf 1130524466708447312) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 319495) (lf 3522863) (lf 747675606019473422) (lf 319495)) (node (lf 15637881001) (lf 8926298190) (lf 7969840213335401267248) (lf 15637881001)) (node (lf 14161584323) (lf 8043618185729653817398) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 1130517865612050452) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9961593105863934074886) (lf 3375457) (lf 8191102047635353419796) (lf 9961593105863934074886)) (node (lf 105015240155303) (lf 1080990363332509798) (lf 8191291225207982391364) (lf 105015240155303)) (node (lf 42336231399437) (lf 981886980059775034) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 124809334456352) (lf 1957999) (lf 1957999))) (node (node (lf 5972959257) (lf 783720896249823239) (lf 8191093043734633545754) (lf 5972959257)) (node (lf 101716973625493) (lf 138550008840236) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 1080990361923141710) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007157) (lf 1130525564609478712) (lf 2007157) (lf 2007157))) (node (node (lf 2885984291) (lf 98962757812231) (lf 999913472794427424) (lf 2885984291)) (node (lf 68723570860077) (lf 1144009971320258606) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853197) (lf 9372026979807314968678) (lf 14832853197) (lf 14832853197)) (node (lf 17047716080) (lf 6493893502061884063756) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 598057) (lf 3309881) (lf 7969741115451901263886) (lf 598057)) (node (lf 26941055131685) (lf 14630469637) (lf 7969840217733447778360) (lf 26941055131685)) (node (lf 1630279) (lf 131953610063926) (lf 1630279) (lf 1630279)) (node (lf 1080992019110232232) (lf 1022425977131155478) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879456911) (lf 3228009) (lf 8117423157731438084116) (lf 11879456911)) (node (lf 62125695688745) (lf 139646903238776) (lf 8191345279398627213400) (lf 62125695688745)) (node (lf 130306155323533) (lf 1080976068271784012) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 1022431475628900388) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269907) (lf 94566926286892) (lf 828752495148040224) (lf 1269907)) (node (lf 93696104730989123407855654) (lf 1144008871808794668) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 126458467762266) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 999902478013808700) (lf 8523800631) (lf 8523800631))) (node (node (lf 99517413499043) (lf 981884783385329718) (lf 6936804524210208047140) (lf 99517413499043)) (node (lf 16980091061) (lf 9371765743541136310324) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 1022408384273760268) (lf 14967070935) (lf 14967070935)) (node (lf 3326217) (lf 936825693675978764) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 7231952416195958210572) (lf 286739)) (node (lf 127005338427555) (lf 981886982408585274) (lf 6789194543922755797030) (lf 127005338427555)) (node (lf 1564855) (lf 117659824472116) (lf 1564855) (lf 1564855)) (node (lf 811043) (lf 1022408384407977998) (lf 811043) (lf 811043))) (node (node (lf 2885787659) (lf 3293509) (lf 8560181040999756775438) (lf 2885787659)) (node (lf 103915728511117) (lf 17046683653) (lf 7674728343549600366652) (lf 103915728511117)) (node (lf 5436416069) (lf 9372080996614564446262) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 1130517866014703642) (lf 1941675) (lf 1941675))) (node (node (lf 10182836929063844724740) (lf 3375481) (lf 7674593214670058078230) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 9371756731943835041836) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 1035940072535146572) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 1022418282294476848) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684796045) (lf 95666437734446) (lf 1044931877552914464) (lf 12684796045)) (node (lf 66524279136281) (lf 9371783754641110941742) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311374549144) (lf 981902373222563926) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089211) (lf 1130525565414785092) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 8117540246923703418892) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 1035940073541779532) (lf 7969930279830390702118) (lf 3825606697)) (node (lf 12819308721) (lf 1144013269855141940) (lf 12819308721) (lf 12819308721)) (node (lf 131407277777063) (lf 137998641659924) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887797121270329483268) (lf 3244369) (lf 846758097832902676) (lf 9887797121270329483268)) (node (lf 34637904994343) (lf 1135026961925505114) (lf 7969930293024530235454) (lf 34637904994343)) (node (lf 1663051) (lf 119859250413626) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 138001326243872) (lf 8389501029) (lf 8389501029))) (node (node (lf 14429642899) (lf 3408255) (lf 8191246163922941165590) (lf 14429642899)) (node (lf 31339638464533) (lf 918828890037256236) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823225868432) (lf 117655797940302) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007219) (lf 1022420481854636088) (lf 2007219) (lf 2007219))) (node (node (lf 12819030159) (lf 1144009971319816197) (lf 990896377800671264) (lf 12819030159)) (node (lf 94905178124558541550600218) (lf 131953073193006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245001371) (lf 8855473103149164445786) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529086) (lf 1130531063778312272) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3260721) (lf 891790796242812942) (lf 1368199)) (node (lf 3959808043) (lf 131948912164871) (lf 8191210149419573297200) (lf 3959808043)) (node (lf 8338874188302428700867) (lf 918834384776822838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500754985) (lf 1130525562193559572) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 3375461) (lf 7674674278363839266836) (lf 1187857)) (node (lf 131403519221903) (lf 1135033558256893959) (lf 8191345268403510935620) (lf 131403519221903)) (node (lf 51132458639373) (lf 1080966172667314234) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 138003608223776) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877015) (lf 819749699107340332) (lf 8191147086930162090010) (lf 14563877015)) (node (lf 6936804533563976614036) (lf 9371909854331165917228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 1144046255204073550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566565) (lf 882808887701962812) (lf 8389566565) (lf 8389566565))) (node (node (lf 11476983971) (lf 1080962875541815348) (lf 1044953867785797664) (lf 11476983971)) (node (lf 1423205656064065580) (lf 9371981913024715604014) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1826911) (lf 9372081028500401651824) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 6051198665889813790732) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1384583) (lf 3440955) (lf 8117360104038119899150) (lf 1384583)) (node (lf 33538393350157) (lf 1089636) (lf 7969849224932702535736) (lf 33538393350157)) (node (lf 98531217785703672605851654) (lf 8486466144289054965814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 1022438071759241238) (lf 909421) (lf 909421))) (node (node (lf 14027202705) (lf 3391851) (lf 8191246162823429537812) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 1144052852877934716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8117504253868195217548) (lf 117661435084876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992432) (lf 1022439172210409508) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550627475) (lf 1080958477495304236) (lf 999889283538255904) (lf 12550627475)) (node (lf 101717107957927) (lf 7896017207143898185774) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 139652607492186) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 1044959920737026108) (lf 17114783959) (lf 17114783959))) (node (node (lf 810740302977712260) (lf 100064484589622) (lf 8560118002699601379364) (lf 810740302977712260)) (node (lf 12685058221) (lf 7896044232040197341236) (lf 12685058221) (lf 12685058221)) (node (lf 6376104025) (lf 1022420478901846028) (lf 6376104025) (lf 6376104025)) (node (lf 3260685) (lf 6493992581253686394892) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 8191201122429109239820) (lf 1335429)) (node (lf 8486285992611741450374) (lf 102263507845178) (lf 7969822193439333613606) (lf 8486285992611741450374)) (node (lf 2089151) (lf 131953475846196) (lf 2089151) (lf 2089151)) (node (lf 64328477483077) (lf 1022420479036063758) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 10403029131) (lf 3227975) (lf 8117540248023215046670) (lf 10403029131)) (node (lf 130303739076749) (lf 117656804687958) (lf 8560181066288524214332) (lf 130303739076749)) (node (lf 7047094345) (lf 8855355991966666555450) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1130525562596212762) (lf 1958059) (lf 1958059))) (node (node (lf 10268876947) (lf 3473785) (lf 8191147084731138834454) (lf 10268876947)) (node (lf 12550840499) (lf 9297978762848117375020) (lf 12550840499) (lf 12550840499)) (node (lf 5436448841) (lf 1135019264605880396) (lf 5436448841) (lf 5436448841)) (node (lf 958515) (lf 1022424879364341808) (lf 958515) (lf 958515))) (node (node (lf 103364428988556) (lf 963865986695086126) (lf 972878680487821344) (lf 103364428988556)) (node (lf 12416639157) (lf 963865983540903982) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 9371927891819419615318) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727329366109) (lf 1022435875957178438) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 565253) (lf 3260711) (lf 8560289126291302236172) (lf 565253)) (node (lf 11879653543) (lf 1135019265209892940) (lf 8191327237512327004198) (lf 11879653543)) (node (lf 1548473) (lf 1080962874669400116) (lf 1548473) (lf 1548473)) (node (lf 135805189808295) (lf 1022418280415428628) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11611021453) (lf 3277145) (lf 1044916484389994516) (lf 11611021453)) (node (lf 61027123601455) (lf 126452897726564) (lf 8117540274411494113342) (lf 61027123601455)) (node (lf 6107553867) (lf 12483231802) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 138001863180320) (lf 8389500973) (lf 8389500973))) (node (node (lf 1677910037) (lf 3539327) (lf 8191327228716233981974) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 94564711514156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586579) (lf 119854821228622) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 936849884207251512) (lf 2023603) (lf 2023603))) (node (node (lf 104463940632718) (lf 819754097153851444) (lf 999906875724562464) (lf 104463940632718)) (node (lf 9224227824150620029098) (lf 8043744282121173909550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 9372081016405773746266) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783983) (lf 1130525566756962392) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 204807) (lf 3473717) (lf 999877188910317582) (lf 204807)) (node (lf 11611234443) (lf 9060679758) (lf 8191291214212866113584) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 981884780365332534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 137998775877654) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957263) (lf 3506533) (lf 8560117993903508357140) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 1135039056419192944) (lf 8191327255104513048646) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 9298239979323086733370) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 1022413883442593828) (lf 8523735119) (lf 8523735119))) (node (node (lf 972878684850667668) (lf 918828887084204039) (lf 7969849208440028119066) (lf 972878684850667668)) (node (lf 9002857884217955877012) (lf 1080958476085919788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 119861129461846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16913440948) (lf 936852083230507068) (lf 16913440948) (lf 16913440948))) (node (node (lf 24741763391523) (lf 1144013270459334708) (lf 7674593222366639472676) (lf 24741763391523)) (node (lf 16980091067) (lf 1144009971320422446) (lf 16980091067) (lf 16980091067)) (node (lf 6376054863) (lf 124807724097604) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 8191020978444014092300) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 3178813) (lf 7969822180245194080270) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 15436128358) (lf 8117450199120411656248) (lf 90671650296583557193433100)) (node (lf 127008023060679) (lf 981884782378696758) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 124804904779802) (lf 909411) (lf 909411))) (node (node (lf 1812111379) (lf 3375473) (lf 8191327227616722354196) (lf 1812111379)) (node (lf 11879702701) (lf 783720901215895596) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898083468) (lf 131955086458956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194321) (lf 1130504672680280102) (lf 16175194321) (lf 16175194321))) (node (node (lf 14698373275) (lf 1135001672419213317) (lf 936839987327189024) (lf 14698373275)) (node (lf 100617327796375) (lf 100067235512366) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 16912449636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 1022431477373730878) (lf 16577650871) (lf 16577650871))) (node (node (lf 30239724216359) (lf 1135007170581987382) (lf 8117414159328276348964) (lf 30239724216359)) (node (lf 1564735) (lf 9371783757939645825076) (lf 1564735) (lf 1564735)) (node (lf 6376071201) (lf 1022425976460066828) (lf 6376071201) (lf 6376071201)) (node (lf 3211535) (lf 8191093036038052151308) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 6789194529629104635916) (lf 90119)) (node (lf 88859811120682653817520134) (lf 1144014369970962486) (lf 7674728330355460833316) (lf 88859811120682653817520134)) (node (lf 1432179320012849198) (lf 8855355988668131672116) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 5973352481) (lf 1022439170599796748) (lf 5973352481) (lf 5973352481))) (node (node (lf 1384601) (lf 3309887) (lf 7969849201842958352398) (lf 1384601)) (node (lf 90673421238059478307602444) (lf 983045) (lf 8117540271112959230008) (lf 90673421238059478307602444)) (node (lf 1035945575462789254) (lf 1144014369366769718) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811051) (lf 1022413882771505178) (lf 811051) (lf 811051))) (node (node (lf 10403094675) (lf 3539313) (lf 828744798566613014) (lf 10403094675)) (node (lf 11879686313) (lf 7527082324569524437036) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465414) (lf 981896877006602316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177937) (lf 1022425978204897318) (lf 16175177937) (lf 16175177937))) (node (node (lf 14698373275) (lf 1144008872412823596) (lf 846773490995822624) (lf 14698373275)) (node (lf 9076626847213796245654) (lf 9297978763947629002798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 139653412798566) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466033208) (lf 1044959920871243838) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597575) (lf 3211553) (lf 8191237151226128269324) (lf 1597575)) (node (lf 2751782949) (lf 1144016568994218042) (lf 8191201136722760400934) (lf 2751782949)) (node (lf 17114325179) (lf 9298122882434240004148) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 1022431474152505358) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3490125) (lf 675621310113693716) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1135024762768031830) (lf 8117540273311982485564) (lf 8707709976289488486540)) (node (lf 15638012103) (lf 981886979388588090) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 137999849668640) (lf 1663147) (lf 1663147))) (node (node (lf 10256632912558071889926) (lf 3416479) (lf 8191183113528157863958) (lf 10256632912558071889926)) (node (lf 12282388627) (lf 8043618180232095678508) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 16107044942) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 1022435874480783408) (lf 811059) (lf 811059))) (node (node (lf 120958896734348) (lf 1080959577006932014) (lf 936852081955274784) (lf 120958896734348)) (node (lf 833265998702641304) (lf 95665565319214) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825608357357895706) (lf 9298194958719975735382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050138345532) (lf 1022435876628267088) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1105927) (lf 3522861) (lf 7305586271203111387150) (lf 1105927)) (node (lf 15637749925) (lf 117656670355534) (lf 8191183127821809025072) (lf 15637749925)) (node (lf 5570601027) (lf 7527109351664846848054) (lf 5570601027) (lf 5570601027)) (node (lf 1908841) (lf 1022425976996937748) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 3490139) (lf 8191093040436098662420) (lf 9961448974183116652550)) (node (lf 91277957943849737030778894) (lf 8053882887) (lf 7674737355146901635140) (lf 91277957943849737030778894)) (node (lf 14698504331) (lf 963872582892437562) (lf 14698504331) (lf 14698504331)) (node (lf 16980484301) (lf 138002668584992) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410069) (lf 9060679685) (lf 855768595756744730) (lf 3825410069)) (node (lf 103915996995733) (lf 11543543852) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569875) (lf 8053882958) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1022438074040942648) (lf 1859763) (lf 1859763))) (node (node (lf 999903581216882830) (lf 12080021511) (lf 1044943972181000224) (lf 999903581216882830)) (node (lf 1548349) (lf 1080959575597547566) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 138546787582052) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089213) (lf 1044959923018727518) (lf 2089213) (lf 2089213)))) (node (node (node (lf 598033) (lf 3211577) (lf 7010510423617259749390) (lf 598033)) (node (lf 12550758539) (lf 14362001413) (lf 8560289146082511536176) (lf 12550758539)) (node (lf 109964384813188) (lf 119858981978166) (lf 109964384813188) (lf 109964384813188)) (node (lf 132506789404873) (lf 846759199962005526) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436088337) (lf 3457383) (lf 8560136008302017871892) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 138546787581957) (lf 8560262142076933308496) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 13690847308) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194287) (lf 1022424878559035428) (lf 16175194287) (lf 16175194287))) (node (node (lf 1270064574753816586) (lf 11543830572) (lf 8191327230915257237530) (lf 1270064574753816586)) (node (lf 34638441930775) (lf 9298239971626505338924) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 138552827412566) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 1130522266342981692) (lf 8121147447) (lf 8121147447))) (node (node (lf 88255274378863047984037892) (lf 100060793061383) (lf 7969786163542802956324) (lf 88255274378863047984037892)) (node (lf 16980091067) (lf 819754094939258932) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451407) (lf 124803965255692) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227913) (lf 828739301008474124) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 8117360102938608271372) (lf 155659)) (node (lf 127005338443943) (lf 12483338298) (lf 8117540260117842952228) (lf 127005338443943)) (node (lf 12819325103) (lf 1080962874132250676) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 1022399588314824718) (lf 827491) (lf 827491))) (node (node (lf 1138699) (lf 3195205) (lf 8191237152325639897102) (lf 1138699)) (node (lf 103915728511141) (lf 16912523388) (lf 8560280143281303289912) (lf 103915728511141)) (node (lf 5436416071) (lf 9298239977124063477814) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 1022421579353014298) (lf 1941731) (lf 1941731))) (node (node (lf 14161207443) (lf 3473779) (lf 999881586956828694) (lf 14161207443)) (node (lf 16174686353) (lf 8043591158634331406380) (lf 16174686353) (lf 16174686353)) (node (lf 100949364644899552838074382) (lf 112158239916108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175145137) (lf 1022438072832983078) (lf 16175145137) (lf 16175145137))) (node (node (lf 12684845197) (lf 819750798753185838) (lf 972874282441244704) (lf 12684845197)) (node (lf 31339772813337) (lf 837765194913890350) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311374549144) (lf 16912449656) (lf 119311374549144) (lf 119311374549144)) (node (lf 1007707) (lf 1022435875822960708) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335443) (lf 3195173) (lf 8191246158425383026700) (lf 1335443)) (node (lf 3288670245) (lf 13690830855) (lf 7969849215037097885734) (lf 3288670245)) (node (lf 17114325167) (lf 1035926877187637300) (lf 17114325167) (lf 17114325167)) (node (lf 108203214755541699262988326) (lf 1044959917650018318) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9887652990688889487364) (lf 3457359) (lf 738671705165398036) (lf 9887652990688889487364)) (node (lf 26941189349415) (lf 119854821228549) (lf 8560289152679581302844) (lf 26941189349415)) (node (lf 14564335817) (lf 1135009369000886330) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 138001057775648) (lf 8389533805) (lf 8389533805))) (node (node (lf 12282175639) (lf 3539325) (lf 8117423158830949711894) (lf 12282175639)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 1080978823225868432) (lf 981902372551442510) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056437) (lf 1130525564072607792) (lf 2056437) (lf 2056437))) (node (node (lf 12819062927) (lf 1135002772535476270) (lf 1044938474622779424) (lf 12819062927)) (node (lf 34638576115739) (lf 119858445107246) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610379350219) (lf 1035947767908565082) (lf 122610379350219) (lf 122610379350219)) (node (lf 9335178535360133824700) (lf 1022439175163199568) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 581639) (lf 3178801) (lf 792711602964267022) (lf 581639)) (node (lf 1400875) (lf 126450682937351) (lf 8191201142220318539824) (lf 1400875)) (node (lf 13624729795) (lf 837769594302578742) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 1022435872601735188) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745239183) (lf 3408225) (lf 6789194534027151147028) (lf 11745239183)) (node (lf 97318524477583) (lf 1080990361923141639) (lf 8560226106682844512324) (lf 97318524477583)) (node (lf 51132727140421) (lf 981886981401952314) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 138003473989664) (lf 7584211047) (lf 7584211047))) (node (node (lf 5973155865) (lf 783720902222528556) (lf 8191102050933888303130) (lf 5973155865)) (node (lf 134702591025301) (lf 139649520484396) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775720983) (lf 126451891093582) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389599349) (lf 1044959920468590648) (lf 8389599349) (lf 8389599349))) (node (node (lf 11208532131) (lf 98965107015732) (lf 1044949469739221024) (lf 11208532131)) (node (lf 68723570810925) (lf 8855473078959908634670) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353243) (lf 1135033558257041510) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 7674485122781442850828) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3326265) (lf 8117315068041846112270) (lf 79791760605869320014184452)) (node (lf 26941055131661) (lf 14630821978) (lf 8117414170323392626744) (lf 26941055131661)) (node (lf 47834058006599) (lf 12214796342) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541313192) (lf 1022431474689376278) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14026940559) (lf 3309929) (lf 8191210134026410508308) (lf 14026940559)) (node (lf 62125695688721) (lf 1144052852273938437) (lf 8560280160873489334360) (lf 62125695688721)) (node (lf 121509793800333) (lf 112158239735884) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 936838890701586468) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 94564711235591) (lf 846766893925957664) (lf 1269899)) (node (lf 93696104730989123407855638) (lf 9372080991117006307372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 131956025983066) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 1022439173821022268) (lf 7986798679) (lf 7986798679))) (node (node (lf 99517413531813) (lf 100064484425782) (lf 7231952429390097743908) (lf 99517413531813)) (node (lf 1548461) (lf 7527109350565335220276) (lf 1548461) (lf 1548461)) (node (lf 17114587355) (lf 1022413881831981068) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 972854491231813644) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227927) (lf 7674674273965792755724) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 102263507681338) (lf 8117360117232259432486) (lf 127005875298467)) (node (lf 17114325175) (lf 119858847760436) (lf 17114325175) (lf 17114325175)) (node (lf 1892579) (lf 1022413881966198798) (lf 1892579) (lf 1892579))) (node (node (lf 5033271307) (lf 3342661) (lf 7969930266636251168782) (lf 5033271307)) (node (lf 130304812916909) (lf 17046741118) (lf 8560172059089269456956) (lf 130304812916909)) (node (lf 5973286981) (lf 918836583800078394) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 1022435873004388378) (lf 1958115) (lf 1958115))) (node (node (lf 1243006692703223812) (lf 3408249) (lf 8117315072439892623382) (lf 1243006692703223812)) (node (lf 3959857203) (lf 6863008545114027376684) (lf 3959857203) (lf 3959857203)) (node (lf 5436465225) (lf 9298194953222417596492) (lf 5436465225) (lf 5436465225)) (node (lf 974965) (lf 846773493613166640) (lf 974965) (lf 974965))) (node (node (lf 14832279693) (lf 95662746484743) (lf 846777889042399264) (lf 14832279693)) (node (lf 11511025036863824265240) (lf 918829986730311726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564262040) (lf 8855419057754612645974) (lf 14564262040) (lf 14564262040)) (node (lf 2056411) (lf 1044959921273897028) (lf 2056411) (lf 2056411)))) (node (node (node (lf 106501) (lf 3162407) (lf 8191327223218675843084) (lf 106501)) (node (lf 7046832169) (lf 1080976068271767559) (lf 8117504232420335550502) (lf 7046832169)) (node (lf 1564857) (lf 8855473082258443518004) (lf 1564857) (lf 1564857)) (node (lf 135805324288167) (lf 1022407285298987028) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11610988683) (lf 3342673) (lf 936830091722489876) (lf 11610988683)) (node (lf 26941189316623) (lf 1144034161180262490) (lf 8117504245614475083838) (lf 26941189316623)) (node (lf 5302231115) (lf 12483067962) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 124807320944672) (lf 7315693645) (lf 7315693645))) (node (node (lf 14429905047) (lf 3441023) (lf 8117504223624242528278) (lf 14429905047)) (node (lf 33538661720085) (lf 9371864818334892130348) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 1135024762163740750) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 1130506872911527992) (lf 2056439) (lf 2056439))) (node (node (lf 14966513807) (lf 1144009971790233646) (lf 999903577189629984) (lf 14966513807)) (node (lf 94905178115550791936065562) (lf 11677925422) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675210) (lf 9371981937213971415130) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902398014) (lf 1022438076188426328) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1630343) (lf 3309873) (lf 936826793187606542) (lf 1630343)) (node (lf 11745468587) (lf 131950455947342) (lf 8191246178216592326704) (lf 11745468587)) (node (lf 1613893) (lf 112162400469046) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1044959918052671508) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140973581) (lf 3391845) (lf 7969822183543728963604) (lf 1140973581)) (node (lf 96218744414351) (lf 1135033558995271782) (lf 7969930297422576746566) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 102262635266106) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 127558583386144) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393365) (lf 837764097616855084) (lf 8191183115727181119514) (lf 12416393365)) (node (lf 9002857885867424759972) (lf 981879284820557868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 138546787582030) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 1022424880169648188) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013854883) (lf 1080962874132037639) (lf 999920069864292384) (lf 12013854883)) (node (lf 12685107381) (lf 9298239972726016966702) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 1144052852273938552) (lf 6376087639) (lf 6376087639)) (node (lf 3293443) (lf 6493920523659648335884) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646727) (lf 3473723) (lf 6936804512115580141582) (lf 1646727)) (node (lf 59927477755949) (lf 819207) (lf 8117423177522647384120) (lf 59927477755949)) (node (lf 98531217821732469624815622) (lf 9298122883533751631926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 1022439171270885398) (lf 893027) (lf 893027))) (node (node (lf 936845489248256140) (lf 3457387) (lf 7969930269934786052116) (lf 936845489248256140)) (node (lf 11216124826914795126800) (lf 6715398563727063498796) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707800064226900869260) (lf 119860458373196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 1044959919126413348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698111123) (lf 1080958476085460999) (lf 828753594659684384) (lf 14698111123)) (node (lf 105015777091751) (lf 810743597149618222) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 15435874404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 1022424880303865918) (lf 17114783927) (lf 17114783927))) (node (node (lf 810742502000967812) (lf 100063611633671) (lf 7231970443788607258660) (lf 810742502000967812)) (node (lf 139100905971885) (lf 8043618184630142189620) (lf 139100905971885) (lf 139100905971885)) (node (lf 6376104017) (lf 1130506869958737932) (lf 6376104017) (lf 6376104017)) (node (lf 3293453) (lf 6789140486433576091660) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 7674701295563557027852) (lf 1597573)) (node (lf 8486322021408760414342) (lf 102262634921991) (lf 8117396146029278461990) (lf 8486322021408760414342)) (node (lf 105015911309487) (lf 12080578612) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 1022421578547707918) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476770955) (lf 3260743) (lf 8191327224318187470862) (lf 11476770955)) (node (lf 130304812884109) (lf 1035945571099918422) (lf 7969930291925018607676) (lf 130304812884109)) (node (lf 7047159881) (lf 918836586618650682) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 1044959918455324698) (lf 1859787) (lf 1859787))) (node (node (lf 12147925139) (lf 3187075) (lf 6936804516513626652694) (lf 12147925139)) (node (lf 12148170915) (lf 9371765739143089799212) (lf 12148170915) (lf 12148170915)) (node (lf 7583965261) (lf 14362001486) (lf 7583965261) (lf 7583965261)) (node (lf 974947) (lf 936845486160740400) (lf 974947) (lf 974947))) (node (node (lf 120956615032972) (lf 963865983540641799) (lf 999900278654697504) (lf 120956615032972)) (node (lf 12416639145) (lf 981880382318821422) (lf 12416639145) (lf 12416639145)) (node (lf 52232909840411) (lf 1035945568885309526) (lf 52232909840411) (lf 52232909840411)) (node (lf 68726792364093) (lf 1022438074980466758) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1155205) (lf 3309863) (lf 6124985643284297842702) (lf 1155205)) (node (lf 12416524455) (lf 1144026464464650316) (lf 8560262118987189125158) (lf 12416524455)) (node (lf 1548465) (lf 9372026952319524274228) (lf 1548465) (lf 1548465)) (node (lf 9076870068535266394310) (lf 846758100450377748) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758505101) (lf 3359067) (lf 6936714443421567451156) (lf 13758505101)) (node (lf 34637770743823) (lf 131950321729636) (lf 8191327250706466537534) (lf 34637770743823)) (node (lf 13758980291) (lf 138550948364346) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 124807857881120) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 8926117895) (lf 8191345243114743496726) (lf 2214797335)) (node (lf 93091568025196665124454420) (lf 94566053691436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698602707) (lf 1135026961187029070) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 1022431476971077688) (lf 2056419) (lf 2056419))) (node (node (lf 122056126677134) (lf 819754097288069172) (lf 1044942872669356064) (lf 122056126677134)) (node (lf 9224227824150620029082) (lf 9298122879135705120814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 126451891093604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114718431) (lf 1044959922616074328) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 335879) (lf 3424567) (lf 6936714440123032567822) (lf 335879)) (node (lf 11745452195) (lf 138547391594574) (lf 8117540266714912718896) (lf 11745452195)) (node (lf 11953940559313576148996) (lf 1035927976699084854) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807456308923179341512744) (lf 1022407285433204758) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214731789) (lf 3539301) (lf 7674692292762348781588) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 1144046255204073477) (lf 8560262136579375169606) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 9372026955618059157562) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 1022418281489170468) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269787) (lf 94566926106668) (lf 8191210137324945391642) (lf 1269787)) (node (lf 9002857885867424645268) (lf 1144008871808630828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 14362116182) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 1022431477239513148) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 837769595174993974) (lf 8560036937906308562980) (lf 29140078370853)) (node (lf 12685107381) (lf 9372080992216517935150) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 1022395190134030348) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 8191029985643268849676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3244349) (lf 7674692289463813898254) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 15436144742) (lf 8191246182614638837816) (lf 90673421238059478307651620)) (node (lf 127008023044291) (lf 9298140897932261146678) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007727) (lf 137999044313114) (lf 1007727) (lf 1007727))) (node (node (lf 1812127763) (lf 3408241) (lf 8191345242015231868948) (lf 1812127763)) (node (lf 132503030849709) (lf 9297942734051098345516) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232238784583) (lf 13691191372) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194289) (lf 846767996055027750) (lf 16175194289) (lf 16175194289))) (node (node (lf 12550627475) (lf 1135001673023848492) (lf 972868784883023904) (lf 12550627475)) (node (lf 135801968320663) (lf 7896026214343152943150) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 17046683748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050110474928310) (lf 1130517868430622782) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 30239724199971) (lf 1135007169977434119) (lf 8191201135623248773156) (lf 30239724199971)) (node (lf 34638576148527) (lf 918833285265195060) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376005665) (lf 1022431474018287628) (lf 6376005665) (lf 6376005665)) (node (lf 3244303) (lf 7674593209172499939340) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 7231916387398939181068) (lf 155655)) (node (lf 88859811120685952419553286) (lf 918836587491065914) (lf 8191246171619522560036) (lf 88859811120685952419553286)) (node (lf 1432213954964701230) (lf 918833288083767348) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1585318752055656528) (lf 1130525561656688652) (lf 1585318752055656528) (lf 1585318752055656528))) (node (node (lf 1646745) (lf 3350935) (lf 8117423154432903200782) (lf 1646745)) (node (lf 97318390292645) (lf 1089656) (lf 8191327247407931654200) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 1035927977907241014) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 614443) (lf 1022418280818081818) (lf 614443) (lf 614443))) (node (node (lf 14161191059) (lf 3359091) (lf 855766396733489174) (lf 14161191059)) (node (lf 11879686289) (lf 810742496161595436) (lf 11879686289) (lf 11879686289)) (node (lf 100948774286038799349235726) (lf 9371927886321861476428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177905) (lf 936839988602601510) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403094669) (lf 810743599364210734) (lf 855780690384781344) (lf 10403094669)) (node (lf 9076653869361651826838) (lf 9371765740242601426990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 16107110512) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543862660726840) (lf 1022425980218163268) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1204363) (lf 3244321) (lf 8560172032700990390284) (lf 1204363)) (node (lf 3288670247) (lf 112159112151116) (lf 8560136018197622521894) (lf 3288670247)) (node (lf 12819292335) (lf 9371909858729212428340) (lf 12819292335) (lf 12819292335)) (node (lf 57731273252903) (lf 1130517865209397262) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 7969669061156398088212) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 1035947770123173978) (lf 8191327249606954909756) (lf 8707709974640019669132)) (node (lf 14027399365) (lf 102261292908602) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 124806381305888) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256777027746147745798) (lf 3441021) (lf 7969840199041750106134) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 837764096744439852) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579089) (lf 983118) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 1130522265537675312) (lf 679987) (lf 679987))) (node (node (lf 10403111055) (lf 1080959575597105159) (lf 972880879511109664) (lf 10403111055)) (node (lf 1531963) (lf 1135002771931119662) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 9372026971011221946454) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 114852565098911132447113276) (lf 1130522267685158992) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 122887) (lf 3408175) (lf 8191029986742780477454) (lf 122887)) (node (lf 12416589993) (lf 117656804573262) (lf 8560118009296671146032) (lf 12416589993)) (node (lf 13356277955) (lf 837769591484006454) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 936830092997951508) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9961593089371192508422) (lf 3539291) (lf 8560027921910960783380) (lf 9961593089371192508422)) (node (lf 97318524510375) (lf 139646903238756) (lf 8191246189211708604484) (lf 97318524510375)) (node (lf 1679437) (lf 9298122885732774887482) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 124809065988128) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972893717) (lf 139646903238663) (lf 972862187813208090) (lf 5972893717)) (node (lf 99517816152213) (lf 131952938975276) (lf 99517816152213) (lf 99517816152213)) (node (lf 981902380672499858) (lf 138546787418190) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1728691) (lf 999900278990553144) (lf 1728691) (lf 1728691))) (node (node (lf 158331889188880) (lf 981883683739484212) (lf 972891874627551264) (lf 158331889188880)) (node (lf 33539064504365) (lf 95665565499438) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389369933) (lf 139646433427556) (lf 8389369933) (lf 8389369933)) (node (lf 2089201) (lf 1130531064717836382) (lf 2089201) (lf 2089201)))) (node (node (node (lf 335897) (lf 3227961) (lf 7305658328797149446158) (lf 335897)) (node (lf 6862972516324592599178) (lf 14362386518) (lf 7305757431078695960632) (lf 6862972516324592599178)) (node (lf 112163408068740) (lf 12214632502) (lf 112163408068740) (lf 112163408068740)) (node (lf 131957033582792) (lf 1022420479572934678) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5436219409) (lf 3539303) (lf 7674701299961603538964) (lf 5436219409)) (node (lf 1450033) (lf 138547391594616) (lf 8191345275000580702288) (lf 1450033)) (node (lf 114912724033677) (lf 981896874993238092) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 1022425978070679588) (lf 17114718439) (lf 17114718439))) (node (node (lf 1270064576834265106) (lf 963864887183458348) (lf 8560289133987883630618) (lf 1270064576834265106)) (node (lf 31339772698647) (lf 9372026947921477763116) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 139652339056726) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 990895278759051324) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274414891845003001860) (lf 12214902838) (lf 8191147092427720228900) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 8486322028001467220020) (lf 12685058221) (lf 12685058221)) (node (lf 69825364418639) (lf 137998104789004) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260681) (lf 846753699786391564) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286731) (lf 3326229) (lf 8191147079233580695564) (lf 286731)) (node (lf 127005875314855) (lf 12483354682) (lf 8191327236412815376420) (lf 127005875314855)) (node (lf 1564859) (lf 1135006070466002996) (lf 1564859) (lf 1564859)) (node (lf 843875) (lf 124804099473422) (lf 843875) (lf 843875))) (node (node (lf 1006739467) (lf 3227973) (lf 7969885230639977381902) (lf 1006739467)) (node (lf 97318390243469) (lf 16912449543) (lf 7674701321951836094524) (lf 97318390243469)) (node (lf 5973286983) (lf 1135007169977974838) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 1022424877887946778) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 3506547) (lf 6936714444521079078934) (lf 7748434236364146507923)) (node (lf 8855234388183685070992) (lf 810742498980167724) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1712209) (lf 1135019264605716556) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 1022439172344627238) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832328845) (lf 837765197128482862) (lf 990888681219162144) (lf 14832328845)) (node (lf 66524279136309) (lf 837765196256067630) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564376728) (lf 17046683768) (lf 14564376728) (lf 14564376728)) (node (lf 1007675) (lf 1022438074846249028) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3227941) (lf 7969930265536739541004) (lf 1597587)) (node (lf 3825541157) (lf 13691314252) (lf 8117423167627042734118) (lf 3825541157)) (node (lf 12819341489) (lf 1080962874132430900) (lf 12819341489) (lf 12819341489)) (node (lf 108203214782563297027211302) (lf 1022399588717477908) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797105876965343236) (lf 3490127) (lf 792714901499150356) (lf 9887797105876965343236)) (node (lf 34637904994347) (lf 119854821228551) (lf 8191237178713918963774) (lf 34637904994347)) (node (lf 15638077641) (lf 1144016568389845050) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 103360737280032) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429659287) (lf 3359103) (lf 8191210135125922136086) (lf 14429659287)) (node (lf 33538930286629) (lf 8043699245025388494892) (lf 33538930286629) (lf 33538930286629)) (node (lf 131955422757008) (lf 117654455763022) (lf 131955422757008) (lf 131955422757008)) (node (lf 2007267) (lf 1044959919931719728) (lf 2007267) (lf 2007267))) (node (node (lf 14966546575) (lf 1135002771930857479) (lf 936853181466918944) (lf 14966546575)) (node (lf 94905178124558541550665770) (lf 11677761582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350171) (lf 119854821310554) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089087) (lf 1130525566220091472) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3211569) (lf 846754799298019342) (lf 1171591)) (node (lf 3154485291) (lf 126452897726542) (lf 8560136023695180660784) (lf 3154485291)) (node (lf 14161600707) (lf 9297996782744185028662) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 1022438071625023508) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745222795) (lf 3490145) (lf 7674638249566820237332) (lf 11745222795)) (node (lf 131403519221927) (lf 1080990363466727526) (lf 8191327254005001420868) (lf 131403519221927)) (node (lf 44535388872717) (lf 9298140900131284402234) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 122052435230752) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268893333) (lf 810742499852582956) (lf 7674638252865355120666) (lf 10268893333)) (node (lf 103915996881045) (lf 8043744281021662281772) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 1135033558256894030) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 855787289937690684) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476967587) (lf 1035926877187244039) (lf 990910671452045344) (lf 11476967587)) (node (lf 1423171021246464044) (lf 1035923579860729902) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 16980353229) (lf 1144040757646000230) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 7969633027961332547596) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187975) (lf 3359035) (lf 7674638246268285353998) (lf 1187975)) (node (lf 33538393350181) (lf 14630469639) (lf 8191201146618365050936) (lf 33538393350181)) (node (lf 56630687948871) (lf 138550679928886) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110232232) (lf 1130517865746268182) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879456909) (lf 3342697) (lf 7674728321559367811092) (lf 11879456909)) (node (lf 62125695672337) (lf 1144052852743716988) (lf 8560289168072744091736) (lf 62125695672337)) (node (lf 130306960629901) (lf 1135019264605536332) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454063665) (lf 1022435873675477028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1532059) (lf 1035922479140667399) (lf 936838887815544864) (lf 1532059)) (node (lf 93696104703966975552176150) (lf 6862999539014284247086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068439) (lf 14630715482) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 1130525564877914172) (lf 7986798647) (lf 7986798647))) (node (node (lf 6641602578041397330052) (lf 1080963975053443126) (lf 7674674287159932289060) (lf 6641602578041397330052)) (node (lf 16980091053) (lf 837768491972378676) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 1022418279878557708) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 990868890009731084) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 8191183108030599725068) (lf 1138821)) (node (lf 127005875364007) (lf 1080966174076698682) (lf 8560081975002093977638) (lf 127005875364007)) (node (lf 1564847) (lf 12080414772) (lf 1564847) (lf 1564847)) (node (lf 1859779) (lf 1022418280012775438) (lf 1859779) (lf 1859779))) (node (node (lf 1812062219) (lf 3162439) (lf 8117504219226196017166) (lf 1812062219)) (node (lf 130304007577741) (lf 17046683655) (lf 7674737350748855124028) (lf 130304007577741)) (node (lf 7047028805) (lf 112162668904506) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 1130522264061280282) (lf 2056431) (lf 2056431))) (node (node (lf 10182836929063844724740) (lf 3424633) (lf 8191102048734865047574) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 100067101294636) (lf 3959873587) (lf 3959873587)) (node (lf 7583965263) (lf 9298239989218691383372) (lf 7583965263) (lf 7583965263)) (node (lf 958563) (lf 1022420481317765168) (lf 958563) (lf 958563))) (node (node (lf 14832607381) (lf 95666571952174) (lf 855785088431357984) (lf 14832607381)) (node (lf 11511308765289750265880) (lf 112161863598126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 981902374564741206) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 1022431477910601798) (lf 2056379) (lf 2056379)))) (node (node (node (lf 172037) (lf 3211559) (lf 8191345237617185357836) (lf 172037)) (node (lf 7046897705) (lf 112159112495180) (lf 8191291208715307974694) (lf 7046897705)) (node (lf 1564849) (lf 1035926878395613236) (lf 1564849) (lf 1564849)) (node (lf 128108608413863) (lf 1022408384810631188) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758472331) (lf 3424599) (lf 972858889278324756) (lf 13758472331)) (node (lf 61026184060967) (lf 126452763508836) (lf 8191291221909447508030) (lf 61026184060967)) (node (lf 6107537483) (lf 126456320278586) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 138001460477984) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026202252887867526) (lf 3473791) (lf 8191291199919214952470) (lf 7896026202252887867526)) (node (lf 64324987297813) (lf 11543363628) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107619411) (lf 1144031961552699470) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1022421581366280248) (lf 2023651) (lf 2023651))) (node (node (lf 14966841495) (lf 1144009971319816199) (lf 891820483057057824) (lf 14966841495)) (node (lf 94905178124557991190806554) (lf 138550143057966) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675162) (lf 9372026973210245202010) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544365527102) (lf 1130524467245318232) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 57349) (lf 3326257) (lf 972855590743441422) (lf 57349)) (node (lf 11611234467) (lf 8926462030) (lf 7969930285327948841008) (lf 11611234467)) (node (lf 55530505183301) (lf 918834387595395126) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738601) (lf 1022401787874983958) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731791) (lf 3424613) (lf 8117396136133673811988) (lf 2214731791)) (node (lf 105015105872015) (lf 1144040758115811430) (lf 8117504250012521594950) (lf 105015105872015)) (node (lf 100344237589254090412032012) (lf 1135009369001066554) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927759) (lf 138004279394336) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877013) (lf 837764092583575559) (lf 7969840201240773361690) (lf 14563877013)) (node (lf 9002857885867424759956) (lf 9298140892434703007788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 139646433427534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 891816086956720188) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013887651) (lf 1135006070465789959) (lf 1044956066809085984) (lf 12013887651)) (node (lf 12685107373) (lf 9372026949020989390894) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 124805710831654) (lf 6376087631) (lf 6376087631)) (node (lf 3326211) (lf 6936642381429482881036) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1187973) (lf 3506491) (lf 7305739393590442262542) (lf 1187973)) (node (lf 59926672416781) (lf 1106020) (lf 8191210153817619808312) (lf 59926672416781)) (node (lf 118210990497987) (lf 9371909859828724056118) (lf 118210990497987) (lf 118210990497987)) (node (lf 893003) (lf 1130525562327777302) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 3506539) (lf 8191291198819703324692) (lf 1204243)) (node (lf 11216124826914795094032) (lf 6862972516317008347180) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8707854109071898132620) (lf 13691027532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312604388730732592) (lf 1022413883576811558) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627467) (lf 94566926450732) (lf 846767993437601824) (lf 12550627467)) (node (lf 105015777091735) (lf 9371756733043346669614) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 16107044964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 1022425979815510078) (lf 16577781975) (lf 16577781975))) (node (node (lf 810742502202318980) (lf 100064618807350) (lf 7674692301558441803812) (lf 810742502202318980)) (node (lf 16980091061) (lf 837768493448773684) (lf 16980091061) (lf 16980091061)) (node (lf 6376103969) (lf 1022421578413490188) (lf 6376103969) (lf 6376103969)) (node (lf 3326221) (lf 7674584201973245181964) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3195163) (lf 7969849200743446724620) (lf 1138823)) (node (lf 8486322024707362447494) (lf 1135009369000722439) (lf 8560118003799113007142) (lf 8486322024707362447494)) (node (lf 12819325111) (lf 138550545711156) (lf 12819325111) (lf 12819325111)) (node (lf 107598678076773038304280644) (lf 1022424877082640398) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624254603) (lf 3293511) (lf 8560262105793049591822) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1080981567373705302) (lf 8117504244514963456060) (lf 6936768500368374268044)) (node (lf 13490512069) (lf 9371864826031473524794) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 124805575901216) (lf 1859755) (lf 1859755))) (node (node (lf 12147957909) (lf 3219847) (lf 7674674279463350894614) (lf 12147957909)) (node (lf 12148170899) (lf 7527109346167288709164) (lf 12148170899) (lf 12148170899)) (node (lf 7583965257) (lf 14630469710) (lf 7583965257) (lf 7583965257)) (node (lf 974931) (lf 1022431476434206768) (lf 974931) (lf 974931))) (node (node (lf 120958896783508) (lf 981880385338818606) (lf 1044936275599491104) (lf 120958896783508)) (node (lf 12416639129) (lf 95664223141934) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 117655798054998) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675347548) (lf 1022439174492110918) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1220741) (lf 3326247) (lf 7010429358823966933006) (lf 1220741)) (node (lf 15637749927) (lf 638981) (lf 8560280133385698639910) (lf 15637749927)) (node (lf 1515697) (lf 1135006070466347060) (lf 1515697) (lf 1515697)) (node (lf 9076870068535266394278) (lf 1022420479438716948) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13758734477) (lf 3391835) (lf 7231862348601457147924) (lf 13758734477)) (node (lf 34637770711055) (lf 131948912345095) (lf 8560262132181328658494) (lf 34637770711055)) (node (lf 14698520779) (lf 139650460008506) (lf 14698520779) (lf 14698520779)) (node (lf 16980517101) (lf 138001997414432) (lf 16980517101) (lf 16980517101))) (node (node (lf 3825410071) (lf 126452897726469) (lf 8560280124589605617686) (lf 3825410071)) (node (lf 101716973740197) (lf 1144008871808450604) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 1144034160575987790) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 1130517868027969592) (lf 2056403) (lf 2056403))) (node (node (lf 122058542629014) (lf 837768495663366196) (lf 936857579513495584) (lf 122058542629014)) (node (lf 9224227824150619963546) (lf 9371909855430677545006) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 1135033558256894052) (lf 1810525) (lf 1810525)) (node (lf 17114718399) (lf 1022439175968505948) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 598023) (lf 3473719) (lf 7305649321597894688782) (lf 598023)) (node (lf 12550791339) (lf 138547525812302) (lf 8191327243009885143088) (lf 12550791339)) (node (lf 11953940561512800755716) (lf 100063611830326) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807751456828358694338600) (lf 1022408384944848918) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288473613) (lf 3359079) (lf 7969840197942238478356) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 1144046255673950320) (lf 8191345269503022563398) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 1135009369001230394) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 846766896543399972) (lf 7449731119) (lf 7449731119))) (node (node (lf 50031738707987) (lf 11543085061) (lf 8191246166121964421146) (lf 50031738707987)) (node (lf 1499191) (lf 8855473077860397006892) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 126458199326806) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523817079) (lf 1130517868296405052) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894308389) (lf 837769590141796359) (lf 6789194542823244169252) (lf 55528894308389)) (node (lf 139100906021045) (lf 6863008549512073887796) (lf 139100906021045) (lf 139100906021045)) (node (lf 8523604047) (lf 1022398488668962828) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 8191048000041778364428) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253521) (lf 3277117) (lf 7969840194643703595022) (lf 1253521)) (node (lf 90673421184014633310388236) (lf 16107044869) (lf 7969930289725995352120) (lf 90673421184014633310388236)) (node (lf 963880284776317062) (lf 1035927976699265078) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909387) (lf 1022407285701640218) (lf 909387) (lf 909387))) (node (node (lf 3422740499) (lf 3441009) (lf 8560289130689348747284) (lf 3422740499)) (node (lf 11879702697) (lf 9371729710346070769708) (lf 11879702697) (lf 11879702697)) (node (lf 44535523106831) (lf 138552156323916) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177961) (lf 1022420480646676518) (lf 16175177961) (lf 16175177961))) (node (node (lf 14698111123) (lf 1135001672419213319) (lf 999890383049900064) (lf 14698111123)) (node (lf 7010591510958326464662) (lf 8043600166933097791534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 131956831289446) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 1022435875420307518) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 56628540203047) (lf 1135007170716205110) (lf 7674701308757696561188) (lf 56628540203047)) (node (lf 69823216705591) (lf 112162266251316) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241853521) (lf 1130517865075179532) (lf 6241853521) (lf 6241853521)) (node (lf 3260687) (lf 7969741114352389636108) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p38641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e40934d3f8f2634fc69bc5d50bae176469b4d3f8f2a1e4c696cd2d1b36176c69f4d2d8bba177c69654479ae2170467f544585ee0e5ca21c86710a151060e39371a6e21fba5c8c403172150be627942f192550fe18a831717d1217648c885ca87b1d5ca1dc9191217242c39447f9923a1fe2a1cc911104d5086a108dbb1ab217846d5543791ca21d2a1ac3fd192550ce48f87eea84350cc2f19420a86736642f38d3ca8630ffca17c401170950b61e583c9129d364e2ec8d92a857170c6b44d2f8bc617946975429905a1f8a3f3c7e7022a23e440548b38fca24444595427809e0b92417c911105d2b265638ac901155096076808aa847056404554218bca34d2a0fc30d0616022aa0ec6e505c1506e29e844f08fd50363ca85b90b6e1a64a065419a80616ec35385450a86096c12b8032a65305bc99453a18f1e0ffc46748b7923222da478c6890de24e8447848f38da2144c34488f30a09505e36785e30ed24f2aa0ac0f30115504e4448878a8230bec16e48e5920623929c5c171037d24be3c783ff27151ece497886f0f161ecc39083aea81f4ccc490540d8e721f0aa05c5370baa1682a04c9251199501e1ec817b27d5229e4908931114d4e4e3079392a80b1d9c36a87b0a8071a743a185baa80311bc31453b3917e4eca9ffc4ab01154bee30a86e10d4d4be63cb92f907824bec1938329277d207648e881ca7fb20a49bad37500d94be63cb86a504c6099497c53fb904e219e4888866a7f30f649f453f787b24fd60b793ea91e723cc49288a890d7232443553f38a6e155a9f8c6cf0f6123d647a8688a7df1b9416e53bd8f2e1d1c1938329277a16f23ecc7d912454fb628986f48fbf1f7c49087a0a7d71e5c12f840d077d4fa60b793cea7ab4f5445b53e58d924f929f3c25907c24f9605f82a4a7c724c445e53b38f1a16942d1867f27651ede3c587b6a7c3233430553df8db61eda98fc797263d233e3b587b4917f1e2449789330fbe1f6449088bf27bd1f6e3ed88cea6ef01b49bb8398a7bf16942d186770e321e7a9eec6cf0ed61ec29e7c7970642107c1de458f8d764f3c3d8458b8b16021c2c753db8f2e10943e153d98f2e06149d7457b8ef604d41c445758af61ce42ba53d78dba1e2c3b584030f654f5648c8934a7a71e2c3cf884b27a31e2c3b386d50f6518be307862ea79f212c3d253cd8c2a186410d53cba6061ec29e4c7df11e21a229e3c689124224c447848c58fb623129e2c5e50f164f0c3cf89210fbe22f44979316a787179425d86db0f161c5438c87b10a5e16829e0c925117d4efe26293bd898600ca9ddc4c1097a00ca297c52f117d4ee628b86f487c70f8c36382a0a76f145c37853b5a72e24d29d9c71f0f614ec630b861900654ebe29e85eb0b794eb63b485e70f614eae49488a39206228a9d4c9370f614e9e37993a59246249447e53a3a5fe23ea9d0c93111f54e7e3649356a73b1b3c9cdc78b0f654e663bd81350705212e9bf892e8fbb1f7442553979232238a9cac25305814c069808688a72711bc317537d8f724df4160539186120a829c7c3ed05414e3605f82a6a7170c5c1d753898cf21a1c37a82b10a154e1e1298317076d4e1629e877b0bd604d42be47b18f161ec29c1c4a90b294e0645e937f92622482424c90310914df64248903126d4dee0818120a6f30e5c036937790d24dd647c87e68c67111c24042cf80a618cc167821a86bb010411c81cd03e50d4e1a9873306b94dce4039371923e20920b4c53d0b6d059e0b4800d02cd4dbe06e81c6a6db00140038162a6d70c6c1dd536986320e0a97ac77925e94d9e250852ca6cb05240a69056a6c71cec3a38572a6c300fc0aa808aa6bf18dc252934aa6bb185431c86a6a6b707340f8535980aa4d621d8c3cb07614716029825504ae086a8dec23b04720a828dbd1b7238a122c8de51b78922125c8db5359889a11fa9abc79704b21a9a9a5c05326954d56029823d01154d4e1198394a6a3061c0c690b2a69f12fc353534d923e213a9a5c21d0062120a9a4c4a10a614d1e02a84a501154d16257870b0cdd20b648f882ca68708e402981cd04394d06165933f80a608ec10f4897923a225a99ec78910de21dc3ef87db124223142d185a50e3219dc3d3533b895e022a99cc185266f103c995418380fe16320bfc17f030600ca99ac53d0f2a16f42618480a66724c443753318f160c5c3b583b726261eca997d30f0c0d14be3ec89328a5314a4041852ea65b144425a84d8a5ef4bdc2de532b8f2e4ca612c83d7077d4c9e1f38440a64b1b1c1f782a4a61718343ab86b726154c8e18d835aa64306fc16881bca63f0ef41df87330d261eb298ec81512221ff298dc795097e16ea98cc135037d4c5e3c586db09761ec438f85a0a62b1e4436284bf0f5a1cc42dd530fa5fe232a438c7550d760f343d043b38f160eca1d8c78b261e1f7c49083b110e21f6449983b38f6a1edc38a86730f410ec61d8871b07654c4e4999311924a21c2987c78b10de24bc1d887210f694c3618a83aea617078431153098a22181a1d9c3b30cf21e82983c78b117a22fc3ef87d9124224cc3cf86730f614c161c78784a6071a244999301924a23ca97fc931125d4bf63ed8938a5f716ec3a383c0a5f316ec97bc5430a8a00ca97ac6150dd2085c32152f3889a121a334c7750f85199e33380890cd1) (ReplayFast.packedGroup 6 0x21543f154b384be0eeaa58c0e3295f1f8c42a82f6a95b1f3c3fd54ab825220443eb430186020bfc04554a98b8212dc47b545f8b82517aa53c5c728fb1ae43cf54618d721714a3093810f3d51d63ed8606a8c314dc2e2945f896e1682a2bc8ad291d515625d85a0a8330c1c182808aa82f1f8c42a82f8a8171ae42e393d2a80316043c0538d84a60eda9c4c2490cdd22ae4559387916e154a9bfc24f11e94df698088e0a66b19243c05331806a517a98bc78928a94c363ca9418a5fb1e2ca0b48f3896a23ca97bc6df2711366e3c5937c8b1f1e242c749318f2a4bda492c76d2801247e02a9334923b179498b491987fe4cc248bc60f25f924463cb9460921f1e3c986490d8092366a483c60f28ad240e361947c92031b0ca3a42cb80a60b2a47cc78b26fd23de3c6940a91d71b249c648df87fa4e1a467c78b119d18b6307862c8c3f183430f46298c1e18a20f2c03903c9079e01c81e683c700e40f1445b8076116a22cc03b08b1117601d845c816300d405840ad806a02b2057c035015d02ce01a80b28253012409441278092049a095c049025504960248124822f00dc08b40c5808e0312064c0470191031e02380c68197011c06542038096080a102c04b0409080602582008413012c1044119806e046222fc03b08bd081e0258206822b00dc08a4473809a11ca23ac04d08e911c602684708f6b1e2c3da462b8c1e18aa46ac92511a91fa649887e891a324c446f47d391f21f4a448c8f9112120ee47c883a906323e441847f391f21fca429c8f910a51ffe47c87fe913b23e444e47d192221f4244dc91111d5223e488888e9073244441c481592222052404c91110112226488889a90c3222443048459112211245cc8d11171229646888a491eb240c47a48ef9206240246bc919122d216648c8858912b246446b4887910e2252476c88711dd22d644388b49143221c45048c9919223b2442c8c911092206464888090ab232442a483d919220f2419c8c910651f3e48f87ce911b247c446481f923e207a3e6c91d0f99220e48e8882906b247441a4729921e1ca23f5c90d0e511fa648387288d1323dc344406d8fd601b23f1c7e900d91f863f1806c8faf1f8403640158fae00523e9c7d300291f563ea80148fa31f4400a47cf8f9e0052a4dc1d90c4521e643c888912761ee29efc78b27bd0ebe3c783ae876f1e3c1db43b58f1e0ed23cfc7890f3d1e9e3c487a68f4b1e243d247b98f161ee22d2c78d0b4916a63c685a88b431e342d045a38f1a168a2d3c78d0b4d188630686208c471834311548d80aa526aa2dc6172919506e30a945aa7cf1b249f353af80aa506a994c79726510b3e11d82cea6f700fc9bd463380aa18ca1f1c25907c54eb636d93aca6d71e549d741698f2a05a29afc79726d54d6e11c935aa68b08fc9af531584964d1210cc0530431086e029821a843b014c10e422180a60882241c0550905121e02a848689030154240447f80aa11fa242c05509094bce02a92f28f871e4c3e146698f2619a210fc053043d07c602081f08b731e542dc45b78f2a16da1e1c797078516f63ca85bc8b6b1e542da45bb8f2a16ea2e4c5c92629114e30b845281a3013c06846438c2a190a09bc051026d030601e80c0824300fc09046418c2a190231fc6150c7d18f630a863c83df01040f741f7808207da0f9c04103e507d602081f488c7010c23144678086119a232c04308c911a6021846887771e5c1dd43bd8f2e0ef21dfc797077d0f063cb83c090e31e2443847ad8f221eb2a4bc789292d36ee3c48dbaa9130104a44546d8d8651b2a01c79528054f3602993cc8f9b1f3400a54a5814a1a9a089c06d0226201c3f154a38906185c2278748a9431a7c13282630e92150629f85410065527e34f869d014e4ec2a4ec1a5033e026c06052fd8daa18aa457c78b0db6142c3dc92fd115d526e2268480a933013c02982dea92f1e343c78ccea92b1adc0f0827c9b771e343c58dbaa92701542ba54918c1a183c6df548f896a14442854da58ece1da46d251b98bbe177469a5171a37218748b84d3d8bbe176469e548d894612a4229548ba2e642e4199919ca91301cc01181f2a90f014402983888fbf1e243ef5485a5fe234aa41c95312920ff44aa547f8c1e1b643b7947ea9031d4ca3dc25328131004a3d4923a812248aa3fc1ff0c5551f618482a8a8f71b743d9c7890f6551e60a29378a8ef1d4c35987a18f121e82a3ac30904b20a8a421c90310851e8e3c487a2a61b094c986537f8a6e178c2d147b38f424dfc3d948ad920622b2437c5e30f611f7e3ef886ea8e70cac3a454718f1e094c1fe83aea8df00fc020831b07ba0d6a46cc33910b72364481885aa8db00f402082fd04aa0a8aa35c3e906a551a646b89191081519e42488749217246429a890aa8cb07847705463844a3c42a24d44900d9518616482d10785517e0369449016551762098380a8b71b8431f48bd917a24c4465860691c7238c48c88aaa8b3240c46c54578daa18a23f2c9110fca01b2459c8b300d950a6036942903c551563a986b30c1a0d641ab81d9078a18843d0945391ae2464493545182a2022a165c2cb0435513e2af85650385204648e8810921324944848728a873170c9e247e78fce01b29a6d4391029201e48f88068fdf1fbc9a682f8a89b2c4ca25c3c916555126a1987e29b37)) (q (ReplayFast.packedGroup 6 0x5a5e32a8780ad2b06141de569387b655aaab7c7972add5a46a09893b27355a36b31862085e702b4b4682f2ad1f037c17880ad2d1b50cc427568b8f02532c3145689a7361a041d756878f065a1646b88fead070c841dd47eb91ea1faa46dc8a511b55a0612281f6acff0c4c3f4567d88de4eb42f38937115a1412b3dc5c328aa231449587a4acf34e042d1567786321d22b3ac6cf0d5e1474378567384a20ebab38c2e70de559be0e68218ac9b1b3c3af86552c9a4e6ab36c45509f1531e49b893528b2235c310878303b2531ab35c73b06a9595eb2b8936acd3235447e55b9ab7224d2b33c6550c42598c3c156658caa187ab31c8d51229598637885ff0f01597e97f939aacbb2114482565b863e04741ab565985520a940f5825b0065595e47786f2acab4bfc3d856538eaa0f243d05651a7461ec2a4dc4552935593e29e94fcac9b4e8c378564ba8fe07fc473886106e159265a185c31695591e06b81c6ac8b04dc085c10d02161d22401c8a11005590e12e82132c831ba416e563fac621f5a27dc68b0d3213d2279c4fb0d2213ca277c4ef09c21a9ab1ec32704c60f02b1dc117072a58e6435880cac6f122c22181152c1e1162b1ac627040558ce0a8823d06f20e92b18c811024958be01a80e10fad58b627284628c6318c4240562b81ba00d402480f90fcd58a634986a509ed589e1a58120ac4b12c433656239142206a899c04d009244cab10c6e70f8526463f1885505e5262e4db899107fe262ab0fc0f30a6558762748532ac3703c42985619824a004c100561782e216dab0ac5cb2a11584e345869909ed58465a485811681555e3649556ac1f221c4074bbb977617542ed8b9c97772eec2eb8b9aab9303ecae4560d8112020429853a78d5a4e9ab05c4910fc958263bc86e9042e18fab03c6910d4a0a82b02c3a10881580e36396018eb21eb21c3c4df09d61a9a1bfc3870e760dfaaffc24b096219c2afec14701f2153c09455fb9482179453655f981d256f2afbc0f9022957d60e881f2abe70d2c220406980d2019403581e3106620343fa95f1822e003405655e780d2019400780132bcd57be2b294d6abdb15242c655eb905e57a63f880acabcf02b4abc8114abcb03ec08a55e38ada11faaf0c813100e0452aefc0f92bbb045440288111219576e0f395d9840a20d441555d790662032aeac36703920812ae5c08f2b95574ea1987faaba301fc2955583822e560c09355cf888e118aae6c70b0a61572e06387fb286602baae4c091015a059440e87ecab8f1d1439b8384ab8b4e6cae1d313075d570612081f2a74f4e9c3cf55bf848607c245fc5c30bb222fa9ffc04327fd56f604c80c0ab77170c6b555b991ae1e0aadbc5e329f156d63ab874f183956ce29b8d70ab631d8c2c085d50aa556be953929d0bfa469aad6c673273556ae3c6878b1b7156a639083aeab4f03f409255a581b2035c8c555a381ca036c82655a1806e00ec01c90be840f089c103559f89323ec2acec0d70fc62324331559b8a6e35caaccd18f24ba181492c5597a9861e8aacac7470aed564e46b8934ab2307240f1558f851e07c2ac6ce55066a3bd26c9cd931b45562e3a993d2ab13010c01e84f4ab0f1edc987860aab0b045cac1c8071025560617380a9054955fe36e87b89fcb0ccc7f2557d87b64f3aabdc74d0f4555e63f9880a8b134dd42c448bb8ebe1ed22c4c8bb0b1155de6b085811b0d55d610b8388aae71ae43d255718e3e19fc2d04c9b9952144464d556f86421d22ab6c75f2a9d366e36e8d9aaad70c8420583baaad307843ab8620aacf0f2448755658dba1edaab1c3d729fd55863b0943aaabf0c8c10d555d8cf20ed2a9dd53b0769556e12a82a4aab30954170555784aa1a9aaaac0dd0165303635986bb16b5301660285111819554e1ee953caaa314bc2d2554f8f3e212c3da554d8eee1d22aa5c6830b4154fe3aa86bb2a7d552604c8032aa8f1baca8755358d761e7a206c40d2a6955163aa9543a60e4ecaaa0d3b528fd54fe1e687a6aa7b0c6c1de48bf917e1ed2a9dc6870b494dfe36f937eaa7309941df55378c8a18faa9ac25f29dd54ce3aa87a2aa6302fc364952f84aa0bec152552d8cea1e7aa95c87d1012045aa94c7e91241549e2ab83610f09549607293fda7fa071aa91c089010a1652a90c74d294d547e25d84b719d5547635282a4aa3714dc6b05519847a087aa8bc67b0f6154569c085a4aa270c6c1ab54b7a96e1f0aa5dc3e12975544621b87c2aa1f10643e1550d900e1f82a85c07f0b29542625f94e8aa0f05eca7e550584a20c541da55038d8e0fe43d6550187e21eb2a7fc259077553f625f85cb0b7553ee24d8237116722cc29154f98ebe1d34a7354f792661f643cf54f58d661d4c3cf54f38b9e1eb2a78c1eb054153be1ea935ea9db112c23154eb881a52caa74c6c9017e13daa73d3070b4219dc33f879f10961ec2a72c8cd11961f6497f94e38f3e19cc3d854e1a5fe168433f87b0a9bf11ac31e54dd90961e82a6dc6e90c7953660e881eea5f305ec1ec92f8a9af111c23f54758b8e529c28894751255535611f8218a9a74f042d054d188b2533e443806ca99b1e04a65c8d1122553264848932a98f0e2c1aa54c5918a1ca2a61c7d9122953060ac8594a97f092c33554bd8e9e19243c154bb84b20f02a5cc3dd078152de34d83bea96b) (q (ReplayFast.packedGroup 6 0x3a1e7438be51bc93a1e3fa888101523a1ababc13b1d1b03e40924e878d8e1a7c1fc82a5054e5d741968be504d21e6461dc3d31d612f96363872f07f21eb42e7861708ce1a7cbb486150c3209a461d952b17ca0a9c120975d2eae062c1a5811d1d0e3dcc7458f551be63ccc01d849701ba5d840a482370fe21f9402580451dfe527c166821a9d0f1b1c1fc869f17ca0a9c61d975d0f321cbc3d682412eae0d2c0c5832d0c2a54ac30c82692ec60bec21b83d3043621f443f88670fe65dc4bb08e871d1a5dac74057719bde37dc6f5976b829208dcbb3c36307295d8ebb18e9caeaf1d14397843f06ad5d3e30a974f2e41344e3238d12ae9f1954720c6491afd2f9630a86c70e5e0fe461d952b0f5a173c30b84670e8a1e640c78195051e52ec7208be4986318546168c310c9a30ba720c72f0e8a0d6c30a861904d210fc17d8305086e086ca318e411e663d347438edd2dd63cdc19a83a917ed39060a197552eae3904770974f1cfd5d5e77f8e812e9f03ecbb34e41ab2220b4417886510fa0e541e983631ea12f96397874506b61854a95861708ce1cdc30c8e351caa390c30e843f05f60c1421b8e3b04360e0472097551c6e0d8c5f2574dae9a3e542498fb0a8c75d3ca318ef4ae870cd4ac8552b8e1a199a61dc6c70e5e0fe43d685cf0c2e119c34f97690c2a09a43cc82a50542063c05a81952eda30ec71cc7c90ccd38be0a581431c9930ee61d976b2e6a38bc71c8f4d1caa090ca954e2f8d2a04e40a5813d0286393471785950b165b4425685630e265caa71cd7432eae38ec7218e371c725b9c24b804b01c60cb43f2887d07a55d5eba1952b00e6090c9d88f131e723be407b9756aa5718640f9832d2ee254ac07d80f91cad5dc602893b101ee54aabb7c80d11020f4abb6c69f2ed21d0c3a286150c321cbc02991bd043a0d749d8835706f2043abb5d7430c2a18647b98f171e663a2c71f8f55046a038c12196e7028603ec24b832d022e202c9ba804b00923bfc733948986f2087261dd7430e8a1864397838b02920d5c0f9948906ba022404282232762165407b8c3b1ee63c5c71f8f551dfe5d5e071849700961f9a61dc14907165d0cbb5976d06625d4c61d8e390096127407194170dda5874bab576d87a621f443388090732045c3bf8e4caed70524ba18f2f1f2a39547888fbd01c60cc408b804b092a5432bb4c041007a0a9abb3c1432eaa54aea9583d2aeb31a7c3a286190e5e0a9415096e12eb15d969ba877f10d20e62bb1cf730e8a1864397832d06aa0f4cac7887f1c121fccbb0c0dd2ebf0244056575d8c325702badc1570b295d661ab81f2aeaf5d0c30a8667029a5d4c02597571c92395471c849b01ce1bbca0b57578c2a199c1988f730efe5c8261dcf411ec60cc47264c37987630dabaad7551c7e0cbc71a575586620ccc77057539dfe0cc471b57519eba18147b1574f846208ac76c574d8936125c7c45747ae8e1f82ba5c0dd01ca37f2ba4c7e50fc21fc4af8c8072be15d1e4038118ae8b13b4233570dae1a358aba1c0370076390ab95d72b1ca15d0601b8112ae7f0d2cb73573d9f6218147de573b8096011c709573981320342b9bd6850de55bee37796faae6b5cd479782271e215cd611a822b1ded5bf625196fcae675cc47638ed10bf23b0ab98d7311f4a17ec7d657318c0a17f47dc572f9c9a1814724572d82b2128c2ca572b8c2a39547248e391c6e1bbc72284fd0c4e352ab94c70f297d5c9eb7c8824ae4b23d443a83b4ae470ad4716564d8d565932b90c6151b0e5c7e6bc86471b015c7667e8cf90c9233da61dc647187530d63248c34ae371fe40625719ac62208ab73c6192dcd5c5e7a2877f1f695c5630e8eb8ae2704f409348919122205ab88c04d009239aab87c0e3282d5c3630a8d5f0c923572b85c7370e86185430b84810af15bceb848ecb2de63b1ab84d7090c0a180c7da57099f5218047d257078c325c1612281f2ae071754b80c5370b455bfe30b8464adfb185430b855f09055bee15a8990adf350cc05656f789c6129c23156f586ce3962b79c5ff1d855b8601f96e0ade31cdc3a286150c320e0c1c2842704355bbe77a8e5506663d32b76c4a701e2139c29956eb9dba187479c561d81e25872a5ad4b505e15266a4c93b0add303c429556e7848607cab72ceab1d3e0ccc7184f9f9f3e3ee42a78e74adc708ec10d56e1820a026c9d856df8c2a021c042866aaabb24a449088ef2666557437856dd895e1c3cb6dc0f30a615b66367875f27355b5e2ee8cc0adab054c2b28136ada70f549e756d182a615942518590958b1dfc30e8ac4ad9f111c23256cd847a08729bdc14f26f55b2e0e681eeab6314dcad856c9864e098c1dd54d58c86535431e56c78a3a145c5ca56c58d920a9ab32c74f2cc95b0e80d91fd04e24932b60c6c10a4a118427a56bf8e221102b5ec051009e0712b5dc185277a0614b5d83c2a77b1d1c9de56bb8d4a098c1328930ad731dac9cd5655acaa244ab5bc4bf0b695ad601681f2ad671acc32494c6ad631ffc41056af8ed214dcb5456ada9ba1ec2b55c5372d4d5aa62e194e6924b183c49256a78b864e063cf938128a95a963b185c30b025a8e3cf94c30f015a862f487c2ad3f2344490569d925223bc37853bd8b7a13149de569b8a7a15ca437c76910dd5a6625a8504a7b34f640c286a50785) (ReplayFast.packedGroup 6 0x1a34bb6567b8bae59eab1dc1452c7552863cb94a0a9470154a5148f38d5e23cab48c76b2d2160f60a6983cb05f1274c174891891e2242bfec75f2ff95b5e2ec96d6ac5704f4b1556478292591ab3ec6db2cf958961259624ac971dbcb2556b9862e5ae2c12c1453049602e1fc980aaf370514bcd57e981b65fa2bb3c0df2ecd5e9e06d97a6af5f036cbd755bd892e56f2bcec1412f3902c606d80b0ae870894ba1578981d65e22c2ec1430229572e06a95caac6b08acb1a54bd8ec252f2c25c771309561160a99844ac5b12bcb16535787ee4d5a275c0e909d50cfe121833eb0b712ac23157d7847e5f5aac8c2252b215b0625e96c0accb1aacb3257418d1a5d02b13c1552c4d18c62528630924b1b5c49255e38942578aac7c2412b1d569606d95a4ab47039cad14c0d8d5a3032a98c3ed2a61245e3b38916921b04ec48649078ece241a165c23b0595237e3c788deae37036417b971b109959be11c966e859303ac16456cf893e5b3ab9cc0e92e71616625496feac431dc4b10585789425232319c49f0c654d6e020935aad230ffcb48892ead7309441ff83aea607183c98193d0a9ef53dcb5c5817863e605ac2ad4dd2d71614ea09892d0f45614625f85cb0b71613e2d2852f0f71613633986792b89612e2f79620b09312c42ca5423848e508ac23c24103dd61162b38136b087126407387d6b08312b42c8583f89421212c1ec77f072d60ee0448083051e563c01480c0b07302240438219005a04dac1bc04902821f92c1ac1c903c9529607580d105925292064c011019160ce13082d9294960c62558468b05f08dc0a687e4b05b1b0c389582b8076223c3f2982980161162c13c00100060592af3d37126dd01a6af38068b04b0ccc08c5823a8665fc2c10c4e90a55607e345869b054160764298828b03703b406857f581e25fd299dc2492675606627397c8b02f0c740195815888e5bdac09c0ed0a55604635c84b70b8a13529abc5cf2c0105dea5d935702e705dc0b993b0b01f12d426a580da74a1bd2171c4a109010b6e171869b05b5602eab186c70e661eb2c04c93b0f6d601e190840b2ac5601649494590c4552ce19094b2b00714f42f485b4b0030e6c9b457ff8d5a594abfec74d2d595fee12989189d1b03e474657f9827657dabfbd4332f895fd627380c0afe71ff4bc257f1811e0354057428b85161a9aaf0c4fd2bc15fbe0e48200afdb008400c8157095a022abf5c4a301155fa604b97a6af7300d4072813d2f715f9e26397c4afcb228403657e3898e02babf0c6ed0a510aa601797e0853f0a7c34982a8afc3159423f57df82525f76b118474afb71de43364891888657f4448845cafb305641d257d78c6e0872beac6372fa7129424057d1894211fabe7c19505495f360ac84b10b215f2e252847eae335c640e357bfaf7e045abe4c447093e118abe3c4e70a555f1604880aeabc312342384e8d8276578474657c3811e035406353fb838e4fec1cb57c1822a5efe40397bd904a071ab05c04d2c150cae0e8832aaf77005c00f808aabe350ccaf85639ac720462bdcc04927f911262248462af6f12b42af847eaf6b013422194d0867f0cfc0f957b3849619b2bd8c12106820d343a4409f8286579204ec09d013e1a9abd7c501018d5eb62558464af570afc06256cb84725b2abd4c827038d5e9e27f80c68fcf00dc3f355bd8886189c23940b1811e133c05844eb89d656f2bd2c4ad0a655e8e245844308e211644468898af4310ac2168218af3f1d343d0560387ea580aa23d79f288e171c67a579f8b86511a202c3a908095e762a7812689bf03c426f809f01815e6e07d8333022d5d9e13880b0850b08a4bb3427b84f619e41425799894a18dca46579790d60e52bcac83d04095e4e018802d08ca021c0905791890a121c041978f805603420c1c08303055e3611281c903cd577e09d95deaf1714c429586c109f10b2605182c901a1535e24f94d6a67703cc99d5789859a086c01480d0af0f00ec24a9374af0b025c06257838a9e39e246ac62111aa2382bc0cdfd0c0a3802bbfcf7f0c0a3deabbecfbd0bf63f12bbdc0a127615de674a86051d215d0634f9740aeef014402995c6aeeb0144084977382da4ec2bb8c6051e815d56baa8edd1e660cd471d576b81ae3892ba7c4892c3a5d32ba0c2a72eba0a925f2c6ef1d8521f671881471d8d0f46363872f07f21eb434f861704d2173c2338be507a23ae443e8195054a379443f8ec32e431c44294487d97ca0fe475883d10d8e1cbc3d685cf1c625c8443e832d066a0cc474f96e71d555c8630b84671d721a7c30a8269031e0a946f2952b1daa21fc76187111d0f5d3cb908d77187719346ba487f899e0384059487d97ca38c4363872f07f21eb42e7861708ce3ae434f86151cf6066c07d80b510fa3b54333870b2a563b0c1508ea709265db412280e71d4619b4025822709623b1c0a3974090fb0fe40cd80b517ca38c473d80fb0d8e1cbc758874504d21e643e483d32e9e21f443f8c311012214c1ad8357022e0a3cbb6843500ce01847538ea31d6a0acc17843d197ca1b1c39783f90f5a1a7c13487990fea22041e88e87054e0a94bae832d18753a1e0c78e7a87a31fc44048be50d8e1cbc1fc87ad0f323a1c0ca8eb11c6203ec1e88eab2ec70cc40a2811687a33ac43fa888104d210d41e883a91d69)))) (q (q (ReplayFast.packedGroup 6 0x6142f593bd27b166ce2df8168ab5b1e24484943b1266249cad64577826a1dec39887330aed66c636d87b091f31d7c9f8452f91f214bc43759558d9e21baa4ac78d0f6224d4caa8932a8d351a4a4a59af85d23cbacd6c3150679216e0f0956910b60cf2ae2c4010dba094cae259ab85d21bca2bbc577273166a61749656b34f05740d059a588264e62cd1c1710b9158061fb9600b34350ec46085a0b33f4d6c1bf599da666234accdc31907360e02a06c5ed28196666b5086993005098613082e4b32f24cc9889672b32b1b7c25a93c8b1db1b943ca86c131d963fe25d98feb3270c0c16d534da69a04aa9c3d38712696646072998f846e4ff2cc6c69b05495ade2e596b6b3171d1c19284c30b7956b6ad6879eb3135ce40e0598782f213142de59858c92245a98cc5eb02e24c62cc1c6c30549637e30798de8c5f1b54317589d87b26272a04c3cb04a21aeca04549ba936240acc0c2fb088165fe3ec9652a79f1aecaa7417b82f60f649e745778aee5cb42be597d8b7e12fcc01597ba6f6066acbcc5cb3111614e1e49852b2ef0c54a949652b2eb095417d9640b2e71aac47a578984765e22cb8c23b061d3036606879eb2df1cbc9ad8354b2db1dec29e81350bd615da192c3230649659ecb396a082d305c40b4596782e2659acb5c6a509861314bb48032b2d31734b0159678d32657acb2c7730e9105a62f5816886870d0c3a459638b6a06442de59618ba6553acafc53d0bd216f2caec041007e0d6acadc6eb2d431dccb5059598daa4c0acabc1ff0c5d6556a1d93c12a950f961f293e8b2a71b749cd565facbe2482ca8c52f28a95a2643989352d11653e06182c4a9971924a5e94cb122d65360e181bf329702840685853b0a6243ab69c16f2da561de3729876b29315dc2ba853f0901651e30784bb31bd651625f85cb3005650e2f68668b16b17b4212818531694f6e3b985ef27b564f61f9993cb28317b4c9fc17130a163b625f85cb29fa500c2a1854531da1a9aac4c07d008600f403b978b2b1164f617e825527c919a62158668b277129c2345939885617bc33459378c06495ac9ac1bb0f8206f2ac2c0f902765612c99d8a929a964c6091855696b72d6c3248b5eb25f0f9420e592db19213e2c95c2e73253076414f567f8eca59fac93c6e70c79638ec718126aa1f1dcc375950eb24b174cb1059238bde1f0ac90c2e70ded543e2f7950eb23f1094c85591d8ee615cac8dc4252651646614f819506a5645e21581350bde070ac8ac77f2359644e25f84f6b2230554090425f82f6097ca5c590f91461352c86d5f9033555863079560b21705bcaa959098d3a1d229dfc31d277d641ec0b8748b20b187422d54b9863652e2c81c49b0fc9640625a88f4b1ff1b7c47a540d82e25032c7ec05300aa190ac7dc6a5054520ee100883b102d63e6044821ab1ef073410d58f58d9a19343b0862ab1e71dccb4d58f18cfe1362c77c03b006a1372ac2d58502495a0e07d811688431084b415473805e00c4a3958ed84c2097401958eb898a130cc0b803303d60d52c74c4272ae9639e05e80f4b1cb02fcb1493e4b1c71f4c40b58e18a7a1d22c6fc6d727910c961928032b1bb1b44c69566d896659b2c6dc46509e5636610b8380a6af1b149ab58d7810a19c2c6ac6ab0caa1bc2c69c5130de15cdeb329669acd21bc2a9bc6ab0caa5cdcc39487590ea212447782c10de607e4a9b58d183f20e2c1c047d590661f52c67c6e70ee218fac66c1050241632e2548462b1931a4435282a6b18f010401e829eb18b1bac2148668b187132437a58c1853e061c1a9534f8d824d3ac5fc777283562f607780c0b1771af447a58b983d60a9a9f6c6d127d962de32a8dccb16b0f0c34d86a50f861ce42de56678d56599ac59c6ab0caa5994c58d6690de562be345869909e162b636986f2a9670694077949c883b1074a5958ab82ae0482c54c05508fa00cac53c23d043562960448590b1471a642de58a18a1e13ca468c8d111f5590610b9640aaeb1de4aba589f8c9a37022a3c051009e070a228c4510a8d62760b783bcad075a0c34d8668b13713cc27b8043277562663af87691ac5625e12f84230785534e43785370bc6534c499485f84a60c5c0ff836b0582212442f566b8e5659aaa78c25729e16256a2c88ef0c4209bc3795893842e1de4b0483810c8a0e2c3c15891817e0682c47c681273562363af876b18d9622e35987530c414efe3a3831f277e16f2c44c4bf017e1b2427c539f897e4e7aa8ac4b70b8a5454a7a4a7d8c2a29f49d8588782de52ee18d94bab10b130c262817f006604740cf588386a6581c14f81870b75620632a987fab725b62c3ec74f0ea63632b92c78f2e4961ee1258670acaf1b3c35596d90caa595a35fc6bf0d8e2d1ac3cc64928fd61de12a86c30d4d61d697a97cb2c1161ce3ab865530bd570636496c52b820a92c38c6d30dba362ac37c6b50d5633ea2d3c3b70e4e169ab43d6870de561b60b885bcacc71adc3ab865530be598cab458638caa61aa46ac6ab0c8e2354c31586b8806617cac996d8b0d30f3412782e910e25254c33c84512595376a6e939ab0cb594ca079566b0c7191ca3f5673862a0f1cb39586185f60c245d94c3b8caa30eac2fc38f0eca1e0a981c78b260553de35694f6b0ab1ab4c2a57b589165ed2bd8c1552f615d663469758aedb) (q (ReplayFast.packedGroup 6 0x2e7e5cf84bf2a1262242538465089666d4126825330c24f925cfc6c9017e54c41ff86b3311e18345cf99cf126e5164ca884b309f2526c6b64b9fb11e2eb2439d54f0bbe339a354d64d0e9a2c441ff8765062e1aa435c85c7294e553c49389210bbe217497f99cf173e62546a146a98d5221cc67b85cb1ad121ce354876531011aa6605964d0e9a2c441ff8765062e22fc43985d92d5e623c0ae8cf72d5235dc53b8a731aba1aa405f85350612240c152819b03da07ac351869b0d3e096c08e811f068e0d4401987492d821ddc045866d0a4e60b2c4ac309082e687cc8c84409817685c1e4874d16220ffc3b298e30d66302c2df954f0bbe3022605c3ff311e0c5cc4a85c7294e56b4aa789210a6a174c2ef92ff26664e6c3408c0b341a0edac4ac3ff31de2ffc05f84bf2a12622425384650062112cc4a95c0b1df623c60a58e3b42e0f2460b5895849a66d2c47c5d90b86553ab26c74d07fe1d94a7b85bf0b86171cb269881b10233dc6b48253097e5424c4499b5094e150c232564dadb224d446b964d0bfe5a5a3eac0390faa5e321b8c04b00920dc2c40ccf72a622eba5ced39b339e1b6c5ce582b8d72640253ac60d0d6a6542535c3ff33de4e6a439c6b90b8a553ca3e95ad0b36248497f9333311d19066c19879176d16e61299951096666d21c9c3cb342d09fe13f85d907fe1904b6c8933262224d446b8b110eca0c5c43985b914d65934b4b851f0bfe613c3a783ff2c9a595c07396d9126e5164b3286ab0c1a24d43b283170f1e6204a1d8393072260ac428859f32a20bc2535ccf7168a173ca9880bf33d22eba2dcc3ff332e16e460b935719ed21ce2ec96d912721f6c49b88ef11461b3c357851d0b82593437886f531de181c3058a750cb6196407198948b731d3c1ff96d912664c4449b86cf0d6216e2320c27f16220ffc3b283170bb24e8449a885d11ae638c535874f0f9233ec36294f30b9e4d5c3958c1b071e21ccc2f836b297a2d1c32281f91afe02fc320863f2d9e1a6427c58e384fe17649d08933278224dc45184b70b82517c3918a6b0d6a638c3e48b4732a22eccc308255264a3494054932cb2a31e3c36e825311e9638e13f85c107fe1d94ca887c91a4929ae3e48d7690e71d3c18b838f03c259cc1e399e510e509fe13f98e307fe688c6b48a6b14de16dad11c51d2c9a35a2cd1c6db1a3d638e13f87c91ad962562c393fc86db1d44c2f41fd8eca0dac1b6878503fa0504c7153058e46167c35fc78f04a21ac447a45b787fe5b6449b9459126a1d9418b878f0c1a1d3cb2b98812c9a5994a1d80e707260e4428f844529a109fe58899a30f92173458883ff06be05c40b481a1033e02a42db96d9126e210c35f86910d521b1c2dd95f934461cc43a3854504a2665cd14811f026e06ec21a841706aa076413f82e9175e5b1cb2646bfadb224d446b87652c021eb4d14874b071e61cc3c285811ab916e6c4a96b88b6f173458887650b7258043d687310e9616dc2e993a1126a235c6b08c1b0b024c122dcc6910b72174c9d0893719f635dc692860d0db666dc35f56978e9e5a5ad14cbff3422305a674c5170a3a33a25fec51d17f9689e2ef93deb44b038c9fe5a23965a68445a25a098e9e6252ca8c6db34126544d118936b2a368242f29950b09f0edc3408687309d688e39199b6b4270c5c1db88df04a22bf2b48c74f0d6a1882b44c25505412c46b4883c507fe0c5c3b2968911ae217442c9a172b8a0fc4588838f0ea2617c19d833906da0dac1159a13101a5fe2d09c1c9342568862c08606ad230f14d0b83f12d212c461f483ed1621687e12a86e505fa0b72d0ec67f0b51686e20b82dcad230944b489a198db634a2d0bc7650e9a5372d0ac5d928bd684e41e8833040652f40f25a118a3a5932d07c6d51a4568360ae85b6a613177c9845a0badb24e6c36d8d50b4131b6c2f287b8b4071b6c2f387b8b3df1b74d01584d882e06faa6ec31707fe61343d099ef29b9681e3bb86e90c7d6816040807f07490a1e14382910d4d680e36d8ba6b11f623c1db5a01820a62aacffc12f023e0e8c0ad59fd8cca1ddc370847b0c7967a6cf481a0b3f706f40df84172e7164661c59918aff71b74bfd59f982d604cc0df59f7816e05b40d059f5816e130427b59cd80fe6732cf9c171033d67c60a78136b25324a49d3945905ce64a4c4554ddb09a5372cf7c9210d024ccc49759ed84a667aaaa6c6152a99676601099d8b3d70ebca0787a6acbf048404281f2ab5b56b433a867b2cbe1e7acf4c15d11bd64660fc836ab1076464c4157378caa5cdac4ac6553129679e12b9704b3cb216419c59e38d825622c48c5cb312167862e692f8a7b70efc34d93dab3bb1a2ccee59df8d5a1e7aceed61333b713e42538530b3b301c409054f38d8a53cacebc07f061d6756292846109e154a6306952929e9674e1b2928ab3a3014402781bab39f100cca95997b32e5b62aa6c53d2a9966d61ff83170b6a16ec2e9815d336a1ed2ce6c12f3299672e3268765272e235cc7a83630f0567260a99848b38f0fa41ab554b924e2484a1d93e32a9550de32688df286e51faa7bc6cf29ed671606c9416b387172c0b459c184a66652cdfd34305b966f6372934eb3771a64c3658f38bd263cacdcd3a1292a24d433d943ab36f1e3c12898bb896a62eacdad313076d4f660ff98f4a77b) (ReplayFast.packedGroup 6 0x1ed2430c861116167a636d94d2b3cb17743b493f0b3ab05c498d59cf846e05249fe59bd8a2e1ab430389230f3d66e6096839f070566d63af87b0b34f170ca7a59758e321e7acb7c23b03a60b1c10c5619902a20e4b0c5967811e0312cb0c4a90086013c07594228227051c07d8112a6fb4df4a3f54c58f1a52a429b94c4b28f679449358f1b1e21bc2c93c5370bc25152c8cd8a5124164163229901b116514ea2994f4b023125424c9810a8935124bb058ef896e23d2c71c4bd33a963563a2996eb14b1e34ca3589d892e6412c1ec23730795abe2ec96aeb12b1da4d01554d8f2a5532c44c41132e918be3b3862eb103103cc4e55698d6e55a2a5fc4b1297d0cfe0e8833eb0f3012cb1f56b38ea65acaa63c74f298d61860408532ad130becb44585f810219c2c27c4b70b82136246dc4d911b65a4246cc6b72ad2078446c580f82861f9ab54c6491b855a66ca680eb038559360a88137004e0342b0bc4ad0a5556b63b89926ab2f0834d0346859182231ca1d94130d0a0ed2ac1c15d0335542e0ac98a5074954261e38b6ca93717b42e84c2f8c9a192461754998e6251c60b894fc8d8b1b14b0053eda78223da9dbc04d009215629a7c41b32cd34d6041950a9a2f1444c074ceb91de2e7a5eac6ab17931954b4b9685173d2ef64668606973f1b449db4b9d8d9a1bc25b2c3fd16ed2ce6a7a969f30f12cc620d984a965f02fc14f4b11ab2e1e12535d531017e59bc4814a39862e51c24bdc1710379259607c958290bb094c1d746a98d5e4fb22dcc6d10a2e63522dbc5cd02d10f4e17e982c872716046ad427f85fa1c4a0fec5811ac9040613f8393020207f418b83ff12664c442db8251076e24d449b8101072609fc3b2878f0d5218343a786b7287635c42cf9a1911e90dc6287871282eb1c8ca2f4101872609fc3b2817514d61aa42db825107fe0e4c13f810102ea24cc9889a1302ba1e3c18b89350e9e1d94306943b0a6a53f42dc893686d7147435786f482eb04041c9827f16220ffc3b2817527364e849e886db0ba61774d0583030f2a05c420b81c108826144afc8d4f1a6a066c30a87770a7a67e4bd84179b3f262a20bac78f062e24d4354860d0eca1d3ca1d853507fe21741b889370f2a0dac372830307a6172c25f94fd336a678c0bc8175049a52649a743d382020e4c13f83d312c916e62dc8cfe92cb16dc1c9827f19fe1aa43c7860d126e0e4c13f85b9897234a22dbc101072609fc5a5436b8a6a04041c9827f0eca0dac26385cb097e66d4128897b0b6e2d921b5c101072609fc3c7836b16ca09442dc49638d9e1bc243dc0dd27f91aa61c9827f1af516e63918b651a2e354425cc6db31750f4e1288b4a86d70e4c13f83ff342228e42db415f8a2e345a080c39304fe258c0af879516221d9408085cb017e1b2425f98892a12129cb7f8465089666d412693e50d4e0c2418399dc82031d9413f839302be1aa45358937126a0c5c1b5859704d21e3c5db95c52ff60f4c43d8d7b0c1a50ec080881d19fe29d425c816486d71d9413f839314d624d446b885d07fe0c5c1c7985f06d61e1432281f90b0216e40ff8d831af63594c5f98731b1116e61c78bc9177a61cca5e85b88d530e4c13f83ff0eca1aa4d0c939a82bf0e4c13f815f12c71d3c6bd479d8a225a62354cb1104fe0ffc3d78317126a217435445b997aa62fc5e8415f8b72057c3ce839304fe35c23cec39304fe2c441ff87af0eca0c5c3c785d9274266e449b893512662174988984f0b3e33fc6bd8a75176e1aa63b298950f9516e60af827f288d07f669e93a082bf16e43b2827f072654c43548933262224d446b885d126e23946b883170eca0ffc1b886c9017e54c4263839304fe2c443c7835f0bb2613ccdc8a8b151a2edc6bd815d02c2057c29c85370c8216dc6b281fd1b12066c3bb838f06121b8460f93e529e2047412d99328b7354c405f85bf072609fc58885b9176d1aa69d099cf0bb22f022dcd9a72ff50e4e354839307fe1d942dc85bf173e172c4b1874d2a9e177c59b45b98b721aa41c989630f3a1d341ff8765062e2594ad6954f0a6a174cb0b496587261aa42dc85c716591e762dc86a907261d341ff87650f3a258cc47954f0bbe2ce24b1c6b90d662cc23cec5c30b8e2cba2dcc6a90e9a1d945cf84bf0b721e724afc7af0f951e761ff8317173916e63a68393098e685c1ff87650f3a258c5a2895f0c1a16dc5a385b927361b6c59b45b992c2259425f8795062e1e3c49b8935287614d4a7e99b50b7205e40ba824d15f24ec4cde4b9f8d520e4c5cf8c0b8d662d125cfc76507fe1d341c986a904fe623c5cf89330fb259243cf4b9f87fe4e6c36d8b38973b56b429a99b50b6a19e4cb04b9587922ffa485c0e305f221cec0e81c68d5359343a68b1107fe1d9418b86a90d6621cc2e394a72a9e249c49085df10ba4bfcce78d25312a2e62439c76507fe1d3435486b3311e5934588831710e616fca7a954f124e24842ef885d25fe673c4858b95312a33aa485c3ff0b9654c45ce48738d521acc306964d0e9a09fc58883ff0eca0c5c3c78b9f10e6350c9d08c0b126e24d448585b89a87177c6724c0b8eca0ffc13f86a916221d34b268b9f10e61e543598c0b274224dca2c986119f628ac5178b970d86095415081d903d618843248cf90c2a6214c3b48738e9a1accc47944710e5))) (q (ReplayFast.packedGroup 6 0x9ac0e58519285119063ac8d29297a35c454683710ebe10a4399872b29be686449b88e50b023594d148c6f020232f4207840d346653bc13282630c8205f4c4754df92be1b043ac8d29297a35c425d86db06e21d7c214874b0e661cacd0c8937126a22b445b88d70f0219143248d830dc2506c31e846b2b6214146b2850f34521c4c637843d086e65bc08083bb197952f61b8875f08521d643a587330e5668fc65e8101328631bc49a9a290826600445b88d71aca52f409185811b065a9c3c0855b1b121914a6f54e1995a04046304d5fa7c653824afc3710ebe10a43ac87331abe68a4c41895f288e53d449092ff0f621b6c36e8b99081a650ac41cc6f0202620465e4d5f86e210a430687590e661cac6af8cff0d6a620cd1f8cbd1a52650c08084b5126e31bcca888e50826666cc7a8bb6b1070dc43ac8d650b02162c3d785d1288e17c49754d5f86e21d7c21487590e96257ca2394f512424bfca0287b10db61b74c418d5f17561034c6c8cb118c704046315883ad5e347a4afc3710852257c3999a3f328624cc3ec947729ea16fca9083c50e6668fc3988c97079667cc596834d06a20c24c415985aa423392ca1c3710ebe50143d886db0dba32846918b990202636462c593d82023172a5ed405297a24d2c68c6db0dba2e22a5ec8d7272e0dc421487330e566614c6894bca9bf1b84a6f58f583f2085ccc28d82af7f1b3c36e8bb2ad4f1d7c47c95932d2d1cb636e87b086e31cb4bdf8429348a0dc4a3b892125fe1accb5398f50b864f142ec940527423534c6c8c5eb1eb1cb4bdf8429348a0dc4a3b892125fe1cccc7a8d3b0bbe4eb49ef99431b2d63d6bdf9a4508520dc4a3b993d0e5a5efc2149a4506e251dc49092ff0d661d2c69386db0bbe4eb4b568d6331ea6232c9ec92125fe17ac69393ad1ac55a9eb53872d86e21ccc396988119751cb6bdf8429348a1acc3a5947b176916d620b844086e368d41e297bf348a10a435985b50e5e1cb465d83cb16921b0c1849a4d12522484a2c88a325fe693c5da86e5327a61dc12a8cfd0966581c15285c703b202a4c45837109b1693e36e84010f6e177c6935a4d950e2a24bdf84290e96529ca7a8cfd0b864c9c6b75a4b90961edad22da451b1d69260c784f0a9bb0f2ca6e4b8f88021eda5c1cb8307fe2e3aad4c7b70f6a1a04ad443718c8a0dc2d23c25331fd69163e385b4b48706ac0cd5a41873610442205a2b906221a2cddc2fb053d66062e38cfc8b6b16d44afc75912bd650eca1840d1999650e1ff9a2918f563d62138576b11f1a6cc9957bf8eb23632b69c6cf0f6d5a9e2068cbaaa4f14dc9c0539587ce0a7a2dac7591b1a10a43a586b30b6a363c6b78d871a4e170c2eb94f5270224a429b88ef1ac62e7c5988c3a9a43175c9c0484781f61c960a197be8b6b363c398872b0836169e2f699bb0f8510a62148d78885b1daca6e4429885a319c39984291afa0404c408cb48853647cd1587c71aee1ab42148baf0e9632d4129841b0b4e211c6b445a7885a319c2148baf34561d2c398872b0bda1f0cb1086991aea16d40ff85bf2d3d10b621696d3196910b62168429175e68ac3a587310b4e05743928d7d0ebe1b74200939b12661f64c478d6929fa548467b472588522ebc129842d34561d2c3928d690856211e69085c30f3e24849f198a5324e35d4c258d5c8e4b169c0ae8731328617b4c5145a78b4e35a44238cf7345610a45d7842d0f121cc49ca87252a414e562008d7d328617b4cdd472592424ccc12983b70e4a665469045a7908e33dcd158429175e10b4129874b0b8a12dc3cf89212d4e4f8c99985a6908f68ac2148baf085a1d2ca4c8d692a4e0f141e58b452d4e0e6c2168429175e68ac3a587330e56104c1c0844103f20b9c1848d770da64e5442387d90b861e7ab53c39b085a68ac3a587330e560fec1c181351aba3484b30c5370bc25a9aa93c2530f121e84494892126660ed439298ff1a414c9e2e583e9017e5854cbc84a7034a0d4408f9419053d10b62148baf34561ab435c86bb1aee33dc5a287c7300e0f9c6be8cb50ebe100405f890306a2560c45f8d690b960692214c42d264e35f4214872b34561d2cc6c999b0f8e35d40fc8d770ec21b343568c3b2d3e63d49cb88e511fe246cb305327885a1cacd1598d9082260041cd8d752a4e1ab435d8d77168a0c0c99355278daa103465a839b082204d46ae95270bba5ff2a93c3c5079666045a2442d98ce10b46b495271afa040412f8cb4aa4f319c395842d1ad21ca62f69546885b1d94d1587890e961cacd208d7d0dd610b4a8787c31aba174c29b8d210b861604a2a93811182231433a88b711ae549c3945a418202103465a5a3f87aa5a52c6cc39b08226362d1ec4a5048a19c2c6cc7330e566362d1dd5752da24bd2d1cc7030d4d68de026804b0c5d5a562079694b46b1cccc405a3387aa0ef2d18c6e506061c4ad17c5630b1568b63b086ad0c9a5a8ab4fc6ad31ea5a7c3cf5a2b8eb235ead14c39b3349688e4348394b4331b6c2f287b0b3d312eccf455b98ebe56e447c571f8da21b4c5d44e419aee39046c34c3b98765c7ad0bcd891b1a19546bd5a138c9a191c6e25a1187e253cad06c4a30905656e20c995ab2571ab432a988b32561bdad05c3ed06124f92d03c3093305680ea578233046a1e0a458c8cd11964f0497f9a150e3e) (q (ReplayFast.packedGroup 6 0x10a432a86b32932131c5cc99850a3a1b4cb4e549999ca18a41b884290caa02ac3a584bf293223fc47e88d70fb24784a7a8d1d297b16fcc01549986e210a432a86290d662e6436986f30de20ba42879615166d514e31483710852195435986f701561d2ca298b9f1941514e32a88ff11fa235c3ec91e1294e53d4658997d192d4e5e3068a6b11f60d42314c7591a52514c3ac86f7197a02ac1b884290e56551c5db82530dbe106c3e396211b12685c6c186ab173e1d849cb88fb17aa249431498a50afe359423598f31ae1514e055837108521d643a587c70bde3624d0b8d291aca1aac5cf968523c14e5e9cb88ff173e34a2993c76308de1b5ca5e46f7b23e02aa0e5c0f1269102ae0e587591b221bdc680949907e602fc54c8a95015610a43a59531264e2ee46b994531b1661c42e1992929e9514e1f980bf12060764c4585c328a552660e58b4d039610a43ac8d9101560dc43a594991b16541c65f83cb28ee249c46b969117725454a6a8c70aa2b0fa41819514a9ab072c695969117721d646c89507197e0f2ca6a86f71a02620c6b985cb2d29620e21481cb0eb23644a3b89210d666294c6c8d84ad2b072c37b96951a015a4621481cb0eb236443599507197e0f2ca3b892929aa1bdc68087890c1a1cc469598ff28e235caa83c1cb0eb23644a6a86f71a0210a439895071ae61034b488929334d5a460e58bb90dee340439895071ae610a43ac8d910d661e2430698ff1a5552660e5949929ab09441278cbf081a2ee2a4cc74b0eb210a41b881cb01565a4437686f71a02364435987890c1a1cc4a6a83cb197e541c2068d73177261c4a4c88fd260212ec69554d58d6651dc49488ef29a95a466c882e705d22ee41f4840d197e0f2ca3b892711ae5454d208c70aa2b1d943c1838b0b69535637986d11a555266c3899aaa80332fc9cac3cb16991bde0e586f70a2234aa8f0c76328011bde214874b03961d646c894a71252228c2e386b30dee4cb469546f78852072c3ac8d9101561d2ca53892928b20dc4b4886f723c24e54a4c83e924921c2c9275499815207641e28279053e2d329cac7590dee072c6c880ab06e210a43a594a712525164b48843d0e1a1c4418492a304f22d328f0c0a906e202ac214874b03961d646c894a712525164b4881d905ce478237bc42903961d646c886b301560dc43a58d8b294e171c28e892928b2228c47796910dee63c40ec82e701524786138939516990d463688350a0bb1b84a6a4d178ec21b643144a6b8f1e670232bc1cf04cd097e278819909e902ae1b884290caa072c6c581cb08520dc4c4780ab14d6097cc4186571a2e175ca8a4d17815629ac68b80a90b2e1d640ae83e90ba2068268bc0ab14d610a41b881cb311e097cc4186b30b8a53d449488a3265a195e0e58d2a84bf19246c240ab88520dc432481cb1b0a1cac3228a6b3106506c214988f0d66072c1b88d730b8e548449488a31a56144468b932d0c3a02ac36187050e0e2d349ad91e304e60fa48fb40ab8852623c3598a6b3106072c2e383712a4224a4451872b0dc2191431e8d2b265a02a468b861d1242506c3c486570caa18341f480ab0612526415240ab87d2171c4518d2b265a12d43708789169a4d6c9bf80ab17720c0c12f8713197e128429583cb01da4174b8d91e0a933093412a9995177129ae21483710caa072c6c598932932072c6b9835f0852623c35983710c9219140e5860d0e563614370941b0c7a170c23594f51252249c49588b70fb656c46b3847b31822d341f38a6ab18334ac25d85d70b861b8454c8a950d821e249bf8bb906060834389850f0a4e181c045857f33fd624e21483710c92072c6c29499039635cc39586450dc218f42358429311e072c1b8873318e2170ca7a8927116e56c4d148d66b11f072c3ac8d90b107072c680952788521d643a598830d66106cb10984b0ba617b46798ce5288e549c67a58838eb233fabcbc6550da60ba49d345598ab2191423595acad1765b49c284a3123d58a62ef85dd1945316e62d81011949537e2139a3aa97b1924b4546418c820e52547c5df12bf176465248eba5fe4f5a0e5c1cb06e21ccc2ec85dd11d6356cd148c650202620465948eb8396177c39994df039617742ef8371020234743999a2918b10d4632a98d2869b1004b2b41cb86e2072c4af875f08521ccc3988a8f0db61ec449987d929ea0d34c4094bc869b0dc40e584290ebe2a3c36d87b112661f64a7a87590b7e1accbfe83c512be0f2cb4a96490d9202fc0d281a1069a0d44c6088eb3192240c18399db2c515a5639899d4a97b16fccea9428951f0dc43af81cb085252f4547874b0d66553c201810107f64c1c3999695194268cc206815d27662eb2b4ac73329bf68fc65054bd86e22a3c08094bd12424bfc9eb8b99081a3282a5ec371151e04040e584290e6651dc1e294bd310250a2a5ec7332d2a3282547c1cb12be10a43988a8f29ea16fc2e199d51a3d50a62e18cb2951f0dc43af874b0e66249c49088d725fe1ec43da94050dba0fec5cc8c593126348a545c28301be09f2320c657045e622a28cc5190c16038c06e82808a33039c070828084d75e5c40c41cb8f160dc4214860d0eb20cb43a58a8f151634a436d94bd1ae212ec3209a171b1223e435596a72b7224dc4999301029a516447796650c421bc43798495045e) (ReplayFast.packedGroup 6 0x4de608180329ba7185430b97d2987b185461e4dc782fe500a6e1c5d51b6130f661e86550c8e373a61ec615313e371a146c619051a2f9612081f096cf3b545f28ea695bb3bc430e8f8e86033ae46fc8e8f01ba050ca2442ff9b8618546e5835f0d3e1a3430c83012ad6337457182ff15ba0e741cd99db03e6675256ecdc315ba2b8430a8dcb16ce3ccc7588f171ee608dc0a480e30c92192c9bc4b67a8ca30f41e383c916ce0f446e954659b8618546e594650c92361ab71d65b016a4ec2a32c7450e5e0d5c196868d1daa3d3479781490466038c9a9886910a60be41e582731ba638240ca87ac85ff0bfc21b96e285ff1a7c180956b19ba370c30a8dcb0e8a186439782ff05f607c45b399db06aa30f41e39464adc71a7c180956b19ba370c30a8dcb0e6e1d1430c96f116ce676cb718380b3b70e2c1cd8d87187a1d3c32483c7062a2362b78cae30d3e0c04ab58cdd1b8618546e5873707a20c146e993cd333630f46c383c90c923dca571c6150ccd0c0630a86671b8618546e583010736361cb738c3d0c923bd40f083ed16cd0c06ced83010112128c2548dc315c62b7c30a8dcb0e6e1a5434f874508266694b7883811b4e04c49e693b1019e0b8417d8d5326b611bcd0ecee71f4618747c359db9b8618546e587451b0e19247de99a50b02369abbdc1092ef50c065718adf0e6e1a5434f874533b668749e684110706054c0458301019a0b82d0ec7370e8a685e2188380b3b7104c2bf8dc30c2a372c39b8745070207e41058bd70db2361ca66c7610e9e1924a66862ab3ab0a845b35723ae463c428fdc331066647eace0cd35337312b429859b598822dacab48dc6b35712bca8d598b988230cc3248c38b2fb362c6c786551af965e606e99738286071aca8c4ad0b2950962569424b28750149da862e883f00c410a8480864305bc20f8321026a625c03b801701a206eaadbc5372b6d64b635c874d0c9a5a74a3e592ba5ce428427f92deb253013c028897ab2331d34d16545f8bae14442e18bbd27821f64a2f87190b894cd63b09334b2131b6ccda590780e201d42ca58fd80e201d42c858f58dce1dc4c7e501584a21aecc8c95348553128c15496d49ffb3ff480e901506ea08f410c58f3863668fac78c5dd0bb23652c70c05100aa15f252aca5514a200caa56d4ad018d63660b8936ab16b17e48d74d17830a62d439d87471a2d634e1b38204afd70154bf555898d4a1a4cac458c1b40a1102c51c6c70f59624e2ed85110a524b8aa3cd95f0d325a82a22c233288924be4999311126a216449b884328b21adc1288315078e1d5c0f09569125e09f419c8a8b067a188c24b823528f1032603687e511421ff4064847285831b64160588f8796094420098838dba1eca981c6d504a21af49815871a7c61c8ca2a45c58b8a51f2c01c7390e8e104ccdc57a3ad1655349b584c53315245e9e893b5122d5a562508482ad230c543aa99eaad0b1c6c3d055c38eda4e4aac5c0ab0f2a1a742629906aa531e54c8485bcaa4f1834cb953c7816e13e23efc60d0d664f1ca3b44dd8fbe0ed226bc4dd0cee135aa8dc6150cd923ae47589208f671ecca8d871b2b85546e9cd87150f65545635687a0a8cf190c31f844d2f950b061fe8a3903fe519c160541184aa5042193c24503e1098e193826307851ee60f08ee28b4716942d1867f0e3e1ee2a83d2ff27c614dc2f19a1d10dd4e4e36b9392a9ab14dc2f1876929cd50463759410a653103c99454bd813600caa5cc6b32b1552663ca98e090f31c9c38f840110f24e32471c62f11c61432a14c0ab008200fc1ac4d2182de52e237bd35b0c8668f431f4629863268a22d3c5fd25651566a07885c86c31d8c3c2878106c21562214c8090fa2016c08b43718ec21d946444351845a0bc4428882f0fca00240f140aba8520d443a5842906e202ac31485a70dee32e4a4c8c6b0b861acc3999a291a4a546c69054998b8653d449486b30f1218343b283172a52546ca878bb3348e3492a14c7c701552cbe1f98b2e8b4f0d4405587310e561f1c20d85a71ad9345ec5187c297ab19248f043518c520dc421486550d662f542e194f5125223bc5cf874b2d4a02ac1a8950f1a392f561a880ab06e210a439587292a8e17bc68f83931ab61d8c5ea4759aa622d0a1a8c75908520dc437b862906a250a4650874b0eb210a41b886f70c520d44a1486550d6602aca4c944729ea24a4493945911ca23bc46b966523c252f4378851d172e549c67c97a31a2d5266a6a875908520dc437b862906a250a4a4c54d586a218a4214875929aa53d4a3b83cb2c9153563a5875908520dc437b862906a250a44948b9911de195435986d30de653541749648a9ab5e5c59b54bd8da62e62a4cc6550d920fcc05f949929ea24a4a2c88ef2cca622cc95845503b2143cc6484f4a933170c68f54298caa1acc5cf88ff11fa22543ec9665311653d4a3b845503b216fca2385c328520f141e58b4328a702fc5a0c6c932590d46314837108521954359945329320d445a08ceb99d624a25a0c4bf0c520dc421486b301561d2ca7a94770b7e0f2cc018655173e23fc44a88d72cca478422a997916810d4621483710c52514ca4c83510caa1acc3c480ab172e549c67c8b9f04a61d8447e88fb31be2f543ec84b30b0253d4a5e8cf286a31acc1a888fd0fb25482a4cc62906e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5c3238bca9b9f373c64881ff17b55aa6d2e8ebc987b30f430a8d872d52372aacfd59f093a126c7d2559fab3e3ef2b7bc6172ded697675186271da960163598753300a53d2d2dc497093a3e32d2ccee52f1a3c0ab66c6150c325b32d2bc6150c2e1202d2ada551b8e2b74d1f8aeeb4ab1744a238adcb4a309cc13c8edab48305ccc4b5a3d940a2b640ff89b8b47718747775a3395c63b52b8ac69f0e8a5c525b2cb6517f5324e6498beb07923142d16cd8503fe31c2b94c75334824e9a4edc615095e5ca230fc6150496191434f87450cce19b4cd589db00ea01f425887c9087610d41dd861f1b2269045a6939103b264046be461f881636441e58cbe85ff0bfc3e4861eb33b55a4cce9672b42f12c4a26c2492a352f9630c8be496db37e42688f888c5b3a9c1378eb08c3f187c5b6824b05fe1a7c30a839b0cda66acb7384b108764e44ab5862d2896102a316c61f0736310cb7382ff0d3e4e44ab5862c96db187cbac8b6d289a0e6c21d9a171ee5513630f97590d3e51341cd843b1ee655aca25544d8c3e0bfc34f868d07360c2421d96e705412db630f843b0c3e5d6417f869f0e8a3dccd1696e71dea2db40c383c12722512cced8c42a897512ca2653918d3e1a349c8544b879a0f2c5fd4b6daeb2187cb738ef51ee61a7c3468e09054e09e45b68b132ad6512ad16c39b0c3d685eb73958d1885276e30a824b342d05de34a869d0e8a1a345fd89db02ee2c4ad11cdf31eaa133c7ae5a17895619b2cdac9b5137205cabe9cde51d4e09c474f4985930a26040b9578783e20d241525723847e086a9bcce9f1d560cbc75851bd8962546a578c23b27992bb6346869f05424de4797462db466338a30fd7592fa6187c3168755065a09a43a288711252249ca2c88d72ad266d48f09a3c8c5b187c17f97230c5a5f4c13491bd2eb21cdc3a286151b922bb457899db2ad23bd476e8edb1d3e234c320814901c64ccc1ec8ce32ce60fec1c093fd047e1224336461fae46187cbc3462d8e6e1d14217862d0701187ebe997232eb2187a683c69d0d1a13e46838f291de209c470159c59e263b741388dee8c8308bc1198eda8c5b185430c99c48c3f1d1439b8413070207e41f48c330ea6185461c86bb078a0d7ca3b8c411252249c3b0945911ca235c3c087830c3e18b431591e10b0a053432084430dae218c44b8470afa75f4cb9159c586160c0c10d57d387da2d32b91c7450e6e0bfca2e830306164f3421b8380a8bb104c22053798e5e1d141aa8f4d1dea3dcc197826f162546f6bbb975905fe1bb41af87370e8a186430b8041237a5d740f981f506ba5c1c111826907020e147a68f2f08625d047b98ed534a605244288867072a0cc405a93791ca946f617f861934761d143979a1706ae0104bbb975905fe1bb434a869f0d1a68b47a687131e5e3dcc8de8233029e040c9d89a2328ba2bb45788dd52e4609a41529a5134aa02642448fbd1c5a161cce25723aeb21cdc3a2935b16da0e0413984111c122f7404c9722a8bb0104bbb87450e5e0d5c8de81032762076439b99012fa64d6ca2e57d380821a7c34682a501725f4ad11c69f2ad61a346e48cd90796688c5ae5a178e6e1d141f9935b342d695625687450e5e0d5c0ab9a50b4a708cc07182f8b4a3010434f868d054a07b4078808ab49f139c2315a4d8c2a185c2b28482b48b3b6430e8f02b4831a7434685bf09e2371ca235a3f8b8e3402ceacac733a968f6cd28da2aeb35d646be5a3b84820c240f857598c2a5d628ded5c7237a0d72d1ac8712ca62caabe9c5bf1b8e341abaccd850c92363ab8ac17307812bce39b87450c2a18641c182cb2b8d2b8eb8a8e9e88175d4475842ff85fe30f457986192eb20cb45718f4d08160f440fa8ef5065e0fc47b9440b95e62b8c7a69759065a5f4c39b874508160e041ae8ef533b60cbc1f68f7288175f4c2058ce308625f4c5778af315c63d34bac832d2eee1cdc3a286190c2e3dcc198832f078e395477a8b6d06ba5d041c280b526f168ceced8b6d078e3b82baccae32eb168b6bbb9a298e8a50a434f868d0c321cbc1f483552cb60c9c9d89a23816a0a92bacd75907e25d64be9978787d2310abaccaf32fa61cdc3a286150c321cbcbc38c4306ae0d54d1181ed2eb20bec10d945caeb35f4c34f956b19c62bbc7b98af32eee1cdc3a2868d0c2a186479782a52eb23a741d48f850822086c5ee83852e46040c04c93b0b4471cbc579874506aa5f4c17f87370c322db4c6a81f1070209042088f2f05d22f72bc3caf31e9a0d7c3a286190c2e1cbc1e88c2106ae0d54c6a81f11e220224111824100961194bad8f2f1daa3e547de80e302925e1cd114af3afa60bfc30a839b2dce199c61e8ef515e6310c1e88b1308763dcc137843f1e5d2bce21d86150cce0bfc61e839b2dce3bd4be9869f0d1a1cbcab58f732b1a2bccced87ad086a10fc0c58f851e5e3a7413783a91655676e6e481e116d92bce7b9869f0d1a0f4415082a715e6338c21996e11f0a0ea474e54498c2a5122ceac5bf0b86371c6d859c7866658eac4fc7450e5e671a683c5c30b8e341a9e3c69d0d1a4f1a6dac5c31b695f4e3cc87ca9b8f186430b8dc6ade30ccc77754658da61b345e954499866191c61c540387ce07c28dec39b0e6e1a7c3a2868d0c2a18641c195c7082210c4c6a91bd04350ce618a83c90671) (ReplayFast.packedGroup 6 0x3bfa5e9c17705be0fec3a2956311c230e430a861905fe0884576861f07fa26d44dc8bdd17a651fc61e82e7061209241838bd72dbe4ffca32933b2e5130f60bb864b05be238417f861f07fa2f4c30a8619044251fcb83869f0d1a4e3a5e9c8e10c2a2f4c0bb82df07f61d14ab19a5f187333641fe8bca91c305dc1fd864b05fe23825bbc64b05be05dc30f8615187230445bb8f4d1f460d942378e790266309a5bbc64b0c2a662a470c8e10d3e1a3417d938e95b327645bb49b38d2a1a7c027805305c9238634a869f0c2a4d0cbae82dc8c97185430c82ff187a088430f8aed05be05dc1fd869f29de5bd4ba9836506c6397c46a8ef7058a2f4c4d98bcb136e2f743258c3d0c2a186417f82210d3e05dc1fd94ef05be5d4c1b183651cbe5bd402888d5058a2b62325c2330e8a1cbc1a78e37262e3a8c0a2864b0c8e52c2162cef71bae2bb416f817707f6187c39b87430e8a1cbc1fe82af05760ae46718cd91c26069c0da8e812a523c3c2208cd1078a0b1246ac1d915da0b7c0bb861517ca0c2447083fd19c632dc66c8cdd0ea62352ba9d6f503b21a7c0bb83fb29de185430c82ff187a088430f82df1df25dd4ba988e117c95d4e61e86150d3e05dc1fd94ef05be186417f82210c3e3be4bba8bcb17a65d4cd2f947eaea7185417f8c3d0c32088430f8ef9347a68a2b7ac61f0e8a1cbcb7a4c3d82ee0fec30f82ff0d2a1a7c3a286150e5e30f416e93432deb0fa41aa4e1ba84e3a7470d8e08adc709c4b474c3d82ee0fec30f82fb087a30f2a84c6f3274a54522cecb2b19b2187c30c81f50b3a2fea61ec6950d3e1d1439798d506aa2f9416e4aed87a20b7c0bb861f0c2a2bb43e483eb0cce30f4c6a947f9e9a0d8c78854279dba3bd41b187b91db12bb630c83d103ea0b7c0bb861f05fe18543e48667187a3d341b18f111b9e0fc45764e67aefe3ad216fc2ff18e105de17f8c7105be10f40bb4dcf8c2a186411d821c8847373c0298422930b261475544238d2a1a7c21194271b9f1d14d20417782ee187c17f86150c32185c20b8dcf1e6e3c64733821d268619040448ee3090200e47bb8eb5009a12440a49a249ea300fc30c8617014204140194e678d2a1a7c16e87b91f09386e13880912d1d05de16f83ed1c3605dc16f83e916ee27642188ee29c370b7c30c8dcb87d207d2619c1b3021d27665e581e115fd1ee630a8619047e087216fc1770f720b7c7a8861f1e66372c3a2872f13b2399c619942906ae040c0d993b11d62386c04681492893035c9a0ce1d018930cea3f841716ed2766a3f861f1e660bfc3a286150c321cbc0248367027e3bfc10e822105ae4d049a18223047e386c78b83551ee603644ec8c332892192ca57547f85fe185430c947f1dfe105c110547f8c3e3ccc1c683671cce06a40d98e8b1d62386c06b97851c3b1fe441181c69b9701440298dca85bf0b7c0bb82ff0d3e1a3430a8e1d299a51fc17d82a12686373aa3fc69f0e8a2f745bb83c928fe2e4aa66c69f0e8a512ca75947fb36a0f02a25d44b19c654246214e1d8c3e185430c83d10f9207d43338c3d1f0a10dc57642df82ee187c3a2872f06aa0b7c56c4c859cbe39e43138e6a95b32b64397861f0e8a0d545f28c849b9f1a5434f9a1a990b16d45dc4ad98e5e187c3a2835503b21a7c34688e115b20a92589d9050e252b663a294290e5e5b8a470c3d10c2a0b9c17d830917962f745eb9a5d0d66519447042df85fe18549a186950d3e1864039804f137207c417d82de930b5bd475148e1b162622a3dcc6151b0916760f08edc858b16743ef4177858a185430c82ff0556088447087b90db207fc780843708623a8c0bb8cd919c6338459c8601299905de77f8ef70d3e1d141e0817715b237ac139898495b33bfc30f8ef90e8a18643978ad9030e0d5c0fa8b1304de3b620bbc7450d3e0f0430f8ef90d1a09a4bb482a515b21d1434f83c10c3e1cbc0bb81872a252b660c397528f730b1430a8ad915ae32dc64287b89b97399c1b38efe8f7318546e0869f0e8a1864a77956318722d8c0fa87b8990b10c4b8a48e18c2a186417f82ab04420f443e48c3d0cce3c447c281ff086e2d8ccd78dca858b187c3a286150e5e5d641628dcf07a21f245b18c851b96199c1f5835505d22f9479742c5aeb2094c18b86150c320bfc15582210c3e1b640ff964b28fe3c4477c8f0111c2239c21b93110fba3bdc75183b7058a038c07e9647012e208c3fc8811018e5c4c2378dd31e09373ebac86150c320bfc15582211b82374435998651872373c30a82ff3459373e30a8ad90c3e3c4478084373451321630a8dc116c6667461c461f85fe5b3421a8c851c3a187c1fe8dcf1e01187e30f8695087e1a7c17f96cd086a0b7430a8bd31796697e3248bda9c3b187c3a2843b0d3e10d41dd861519b232dc3248ce09b9f32143a2843b0d3e10d41dd8695087e0bfcb6682dd0c2a373cbba8f510c3e30f421a86150d2a10fc34f82ff2d9a0b743a2843b0776373c64297751e320ad470e81ff170e1a343e48dd107962d8cb9c82a4990b187c17f8615190a322c3248c90aeeb0ff45c34dcf8c3e1a5421f869f05fe5b3421a82dd0c2a2f4c5e586491b9d2e1e65b81ff1725187e3a2843b0d3e10d41dd8695087e0bfcb6682dd0c3e3c447b98f2f1f0a0acc5c98b87136a0ea41b48e9d2eea39e2d2ec61517a6)) (q (ReplayFast.packedGroup 6 0x3ae474783011bf22764a1981432ec2205c42a84231ea90c0674780fb15b20bd44ec88071d72050c08b832d2dce3b945eb8301045a08c478d89db1f292b660258ad92d9a3c0a40bc0fb13b2201c08b832d066a5b9c77243019d1e03ec4ec88071d72050c08b832d2dce3b9419a8f550602108e21c8f1a86033ae40a18e8f006e038c3f287fd0602387cbc282b505723c0c7ba83752d990c0675c803d05ea04443a187450c32185c02780990066043c0a881b51f2217ecca88f8c85eb044401b87430e8a186430b8f89102e0bd4781804b1a0e108c78d82271d72050c6eb8f7518720ad470f804f1c2a0c0401e8099186600ca180ce1505ea3c0c2118f1b044e012c40b80371bf221541804e1588463c6c17a8f03006e012c68382271d72050c7c488171bae3dd461c82b5035a387a61ccf891872205ca574dd7844e012c1598c39295d215630c826904e256fc77244239d72215470f8dd71bf2023c4ec82f51e06341c02588171f1250cc01b814308463b94bf882250fca1ff428880c69baf10e430c958f1dca0bd478189d9105a201c7aa83352e8609a470a809b1bad385634e868d317a13c40c78dd79d1e3ae42cec0fb0b3921564ec8d07100e013c59f8ee51d72050c42a803d01324ec407b8db51eaa374e19a81169b6b1a743468293033213c4afc485585ea3c0c4ec882d1a0e2cfc7728df910aa2f4e21c8f54970f2db45b1c1911f1d2cfe027824713b250cc30c80412dce07c4ac7832d04d237e4af8975f02763a3cbbd8e6890ab09e4ba142f5902e3e2411e93cd05ea039c06d8f1b059a387a40bc489170d0bd617a96cd06f239a409d8ad906be00dc9ba88172ead0bd611e93cd0556186459f8819102e21543ff82f51e360b3470f9967019637e427f958f1f0e3b946e982311f290bd611e93cd0556185430c822d046a3b947ca81f10cce09a437682f493b3204c4ec8b3f967e5b324ecc0371e06012c4ec8e6902762d8c5eb87e117a6341e66e8f8897a7276473480f91a0e2f4a6a4c0dd1d71341e40984ad09423e34bce8f8699bb039475c4bd39e062764734813b16c600dc025881317ae1f8439b87450e7a18543978cdd1f1a5c2ca518f8717a657f266ecf0313b239a409d8b63006e012c4098bd70fc20564af680f9027604a45e9c3691eea10cc5e98f1a97af185430b8489170e2f5c7ca8491187b12047c34bd7849666aa5c3c61517ad2dde06a996693b32e1c7ba89d908663c6a4eccbd31e06089c781804b006e18545bb87e109122764bd98f9497af5eccba64b879e062e1c781884f087e3c6c1138bd71f12039c17b8c398c2a1bb437786671f292f5e781843f1e36089c02580370c2a4c547ca89d916ee1f845e9c0e31d712e1e159843f1e352dde0a18eb896c7089c1158f1b0c963e525aec5490c2a185c2a685511f1a68347c34b3f86f20d7cbab8e6895db012c11587e095b3012c0248f0306f239a24ecc48934b61244470da4d1f0d23563a2872f051a0d5cbae464b8c2a54aa30fc489289a5d322cec143022d108e5f282690159080611483670401101e30a861905560afc1108f02871b038c17fc87305e10b7e06b80e31c290b1632486471b0d05de01b93fc82e7185430c82ff02ee0b7c32582c503ea05cc15588e1080e220c411861f13b2235410e8dcf00f6108c5fd8cd9165616741c681e11db63a7c56bc0e3038d27660b982ab058a192c57683c52999187e4708173058a192c16f817707f6187c34a869f0e8a07e41b4836305ca167473181a7078523860b982c50c962bb416f817707f6187c34a869f074e512c47081f906c60b7421e8f3291c30b143258aed074e512c0bb83fb02e626cc17f86950d3e185430c861711aa08743dc8dcf011201ec17080cf006612045bb864b15da0b141d3861f02ee0b7ca2582ff11aa373c34a81730d3e0fec17089d90c2a186410e80890c2e12044d9807b019e00cc11181f511c23b74a138edb1dce3a7c1b2838d009a12440718e5d27fa040c01b8e3493b30fec22048e1858a2bb4ced817707f605cc4d986170c32185417f864b074e512c46a821d00f61a5434f8dcf05c2033c01982ab03ea0b7c30f87370e861d14397816b11c2276408781b5026654a456b8db50ede6754a3b81e112522cfc5a988e527252b5e0bb83fb02e626cc30b86190c2a0bfc162864b15da0e9ca2588d5043a01ec34a869f1b9e0b84067803302d61d1439787370e86676c30f82df03ea0aac47089d9021e06d4a9481330eaa1e8c49488e515ae07845b18b3f16a61dbc9c94ad7858a18546e08b5d1a9240546d849d982e605dc1fd89b30c32185417f821d00f6373c044864b058a07d4576869d0d1a065c0c98dc72dfe13e46839a5516b9238630a8619043a088c6e787b92dde3cbc0c98e1a91ab05cc0bb83fb0d2a1a7c5eb82dc82e7186432582c503ea0b7c0bb82ff0c2a08840b98ed911aa0e9c1fe89d916c905ce30c864b058a07d416f81770c3e0d8c76e8ad90c2a0bfcd1e82df02ee0fec34f87452eea07fc1e18ad702e5235646a86150c320bfc110864b058a07d416f81771db20f645b28c3903c22caa46ac6150c320bfc11082c50c962bb416f817707f61a7c3a283bb28962e1c77f42c58c960b7c0bb83fb0c3e0bfc3a286150c32558c470822116ca2f4c5c98b871df20d9472f82c511aa3b641978bd7887a) (q (ReplayFast.packedGroup 6 0x339c28798591daa3b1c06d80470c2e119c26384ed1bca00d404780af0fe21fdcc1788b51d56148c21f8b6699cf185cbd64ad987961e9a15bc46b02520adc56c4b0797de303c1e58b0695b339ec56c85bf0a1e1a74346861709ee118c2548c338bfe3b1a56cc5bf00861a34397818d0f5a30cc52f8ad89867186430b8ce702fe170c6194ce78c2a01d40398053149e19b4b544c3394922b660b58c32856f16fc34e850f00861d0c34686190c2e057404b85bb15b2171c2e18ce7149267d401980f7056e5e9a56cc5ff0bea16fc34e850f0d1a352427b8d29012e1a3439787ad03263b1c7688e3109525e9c07d87fd10125fe408a8e5902722b626a4c61708cd341e263846699bb18543194c818c2e129cd274b87880205ca4c6cf9f131a152c2a68e6a931b3e6c2a88e70880f574c05642b7ad62059214cd823104904a60948e43007e0adc4c68407127e0a640818b87031606540da949e970f04a472182990206053c4c68407127e00fc7c78dc719b90a6673484071f1a0a647c786011d7124fe39b874300a201542bc4407931a152415b86152dfa158c7c397111cd22e1c02780531c3e3c0c75c813d01ae32047ca84910c4e08ac49f87d7080e204474780fd024d32065c38c3980e601d4a8d4b878252390c4c682b70ac639a414c8f8f170e055c34e868d1902263415b8563187239a266ec03f0d1a4ec409093c72c02511a640d44732a213c261cc299187130f6add8d8298731a343979500853304a4721818b05312e1e0948e43007e186430b8dc702fe0a6674782991d71263615b81291c8600fc34e87430d3e1a34397898d00a2040c0d581b52762029c05b819503263e3c2dd8c38931b39a42038b871d1d101e15b81291c8600fc39b8745020a13240b681b12762387c7ba8053290e26cc781840706d2263261cc7ad288d30d6027954897af04f407e9718970f3ae414c8f8f0252390c30186011f1227647c64299827a04a47218197032a3d546fc80dd05325104bb04b6d8e22587a5b1c2b92e3527660ab98409323040c9d848e1836a15e23dcc70b0ccd0ade15b81291c861ee442ac4ad2eb51ee67c88f8d0bf63ae2264c04f1ea10bd630a86172d290ade7c48f910bfa3ae214cc26904f209cc7728be51e3504a609482f51e720444119822f1e362354772412990aa0bd479c814511c239a407c82b71bf20a6408b8d0702510a6617a8f390c320cb419983311dca3d5414c81f4856f238473480f9009221547c482f51e72051408880371bb61a54346861901c204a408b832d06660cc477288d506ba5c1c0fa8f1b1e06571c7ca974d0e2609a41e883670dde4cc46408991191a132415b82ad0fbd04a607c80491f120bd479c8145006e185430b8805101620449ba84892e9a12347c384830a9204a41af83670f723c0a470c8551f120bd479c8145006e014447089d9101633745eb8e1f008e1f84a19882d170e3b94199979b022e3a3c07b801303c630cc6fc97f104f22db45b18f549867186430b803d29792e1e42a8f8919ba00dc47082f51e7205145eb8e1f008e1f84a1989d91016014408887450c32185c397804118660cb41ab811701ee03ec0198e8f013637e45c397f098670bd408888d51e36011c79c8145006e18641ae970703ea3c0c7ca82692df52f5e42a8f8919ba276440588e100a20bd479c8145006e18645eb8f1b18663b94020977b1d1e03ec08b832d06620d74b8381f51eaa3c0c7ca826905322bb46fc9433167d30ce4ec880b17ae3c6c42a8f8919ba238402882f51e72051401b83332f36045c747800700265dec3f0803d105a37e413881e297af0bd479c811111aa3b94bcd81a71d1d276642a8d0713b12f4e11d8ad7859a4f324ecc8551f12238417a8f39028a00dc34a868d26ea013402580471f0e3c0c70f89d90112128c25293cd1f1a3e54166877f1e361c4c3778d8693b300dc42a8f8911c20bd479c814526ea0134d2b8f8691c3122424c848d11c23e3242aceb910aa3a3c07d82f51e72276419681110e8a1cbc1ac8145022e201c41288d515ad2b662b1859293b3215474780fb05ea3ce40a289d9022e201c4128eb915b22b5e56b8f1a95b30bd408888d510aa3a3c07d8f39028a276408b880d10d6202c4188ad90c2a58ec1cc835f0c96373c7ca9a590e222d7632a8c34967f024406f80ac93b3215474782f51e722b640a28111006e185430c861706660cc47728f5511aa07ccb8381f505323c6c0448f9504d237e406f975f13b21fc242aceb905ea3ce40a2811110aa038c06e80d71e3637e470f88d5007a063402781af2ef65d547c88e6916ba259242ac2f51e72051442a81c695b31854111823704663e5478d870f095e19aa42ac2f51e72209c40b8ee515b20cb442a4ad985ea3ce408888d51e3608cc0a280370c2a186430b970703e63e5404489d9ac1630f242ac2f51e72209440381450231205e412880730490c0630c832707ce5c1a17ac61505ea0c0478d8eb902862b5c4138817262a3e5240bc3011e3608d475c80e302862b6401b8bd70fc9108e11a960a86030c044ec88070c32108c6fc803d0136563c0c68ee51eaa0cd475c8143022e03dc07c93b100a239a2211c9d9286635242118e1f011e02b41348be5102e3b92211cd490846276459f8ee51d72050caf8881784f22f4a211c32d2dce3b9419a8bd28603) (ReplayFast.packedGroup 6 0x20d4bf7843f28fd10e672a86192b1e3bd419a96ef08723dca387c0b3007618540e4861d0f9e05846d64459895e1c3a0b3c09901a6059c0684405888611c20b3c61905be563c04c804f007a4ec407b87430e8a048c0878195186e2f4c03182ab05a2101440c8167107a3a0473f88852fdd101607b82df17a6013c03080d32e2604942a482f5080a0da41b38f771e6e5e741238155284a3dfa202c0f71e023c141b2979d1df23c2c12397ec82cf0b7c16882ab0132064c027803d276203dc5e986192b1e019403180b31032204c41e881f111a10144428f011dfe0ea40b381630b82004422c48858c32563c01e806301a60da41b38ee31e6e072412389db02aa080c0458f850942189c7bb4405910a20f466e84051dc65fbc7804cdd9dfe5fbc7704c3785be2f4c030806301a63bc478681c901a20aac1688f8306d220ee41d812485bf038c07280d30e861d1416f8e431e3e013c04c803d276230dc0918cdd1e52063c0ca810e99bb038c72182df01ca3c7c0698c370246013c01e809927621a543a1869f0e8a17dc79581af03723a1408783c31e32034416e869f0d1a064c08e8f1706ba0ea476d82a117e232d40f08b20986f39840da8f2b0bf617dc7928f29095a6082231c223046a08dc11884631e251ee630a87b8916b037404f95792f891fb62469374825312449ba40b3825261640948ce7025222d430b97450165119e30c97352b1e518a059c0b31e0608c461b8223046a10fc231c69f0d1a186476d97872dcd0ade7de82311ddd02ce09496cf1dee118c70082b7025222d4b7b97311f4a0394acf8f9b1a0e131cb7f80b31d2a5ee4be28e710fda1fe4bf481b51c5102ce09488b52dee567c2318ef71c0230dc1c58e8f1e36341c26382b71f4a039430c8089031638bc3f09433016609a40f88eef04f20644ba84463986e04a445a96f7056e181423180e3087e3c7a231c2b7186e04a445a96f72b3e337478d8f030296185c70d80370fc250cc2338129116a5bdc15b86052e62052c26384ed1bfa118cbf881af1c49386e15b8605186e04a445a96f72b3e337478d814b0716185cba284671c363a3c6fe84c71e735fdc3f04e8f806e00e401a8e8f1bbd3c6e6a485232e213c0e15b8129116a5bdcb9e4ef7825222d430b97449cd303ec3f34c37825222d461b82b72dee185c23384ed2f01386e724818b1d2130de15b8c37025222d4b7b959f2e7a39a4b978e1b1e823bdcb678f9a9def08dc15b80dd006a04a4026960b0fe200d43f088070c32185cb7f84670112131c0579331001a09a408b81f12de1386e15b8129116a5bdcb9e8e692e5e5cc406e8035186e567c3028f3d046e118c66e8f97009a1f8440397f9035639b266eccdd0251118e15b8129116a5bdc06e86152ef2118c04880350c2e582c3f88e1a9cd30adc06e8035186e04a445a96f70c2e119cb6784c703165de404880af0fe239a4b058f9b0c0a3e5a734ce69046e5dc2772c235045a08cc77a973f1e993ae612593fe9d1f37a4b9f8dee9cd308dc1188f3d2e7e3baa4c8c051132138561128ef6916b04a445a8e149c87038c06e8dec9c3f052c09e8e709c2b5c2415b4d49809a012c7824d079a9204a261bc14b186705247a04c3184464f34a314b5d81ca5daa576cc81021d2b5e7de97831f4520be30a8c3116ba30da15bc2b70252185c70797ad116a3b5456b8e9f046200e402780430c2a1864761849b1a0e61647638e151d4e2bb40738c33105e60dc72c810327620264be98e1f047a522270fcea32b220cb49bd4c33899239ec3f88c330c2e5d142338de5098e0244bb34e159a0e61647638ec31daa013c02186150c32185c5e98ea31c2a03846f280990066040c72c843f1d562bcc3bf8367190e18ccb544e1595ae3a7c5e98ea31a0e616476384c91daa3b0c24d82310072013c02186190c2e38546f28099006603dc0818e59028261e41b483671d6a10d47554e159d46012c73d8ed51d86126c74f82310072185c0488e150fc250cc70dd7e308cd3856c2c8ec7029a10fc7554d079daa3b0c24d8e311c3637940708e151a0e05140a38eab32c23b1a683cad71d3e2f4c751804b1daa08c401c80430c2e1f84a198e1f1cf6341cbe24e1f97a63a8c02786190c2e0284bbd80331cb203dcc3c8369035a3ad270acec31c3637940708e311daa126c56b8e9f046200e402780430d2a1a7c3468b670e265f4c15189751c2a5dec72c813b0c2e341c9984e1592ea37947188e7b2ebe1fc43f281471c29386e30b84671d8613b4619d85918663b2a70ad8591d8d2bb67558ed50efe2bb256bced515ae3aac11b88b51d86126c30c861730b23b1c0a6877f15da563c5f28de504d2119cb6780e1098e3af4026933095db1a543468b670e26361a56bced5116a3b0c30c861704865b9cb9f81f1065a0d2471898591d8e051c70a9745006e09a424d869f0d1a379415280e12be22bb456b8ea29c2b1a74a748d48994f092c9b04c378c2a30dc61842b78252329c15b4df98d565cda6edc3ff02e5259609d89649baf1adc1e59480994f18543198ebd09fe22d476142b78252185415b86331d7932060b597729677351c59d83cb194d118e3198f96856f04a415b8462916b129cb7f4801907a2002387c6150e1d118e30b8ec3094e32042318de5098e572a387c70f2711148e1bc96cc856f04a424682b71d96)))) (q (q (ReplayFast.packedGroup 6 0x1eb475380d901ce383c76181e505c60474758869f0d1a059c1508e9f0c5a2c245a583c91641059e39b87450c2a5cfc1ae9707070a2614b548c6880c3018c01e801500c206340b38ea701b2383c0278c8082cf00547588e3100c602cc22a87450c321cbcac7828d1d3e0d6c1688e0e80c301840318015016611543a187450c32043c0f28e0f01b603647618ea7095a563c22c9a3301a6018c01e8293002a38c453b8e8d28462612030c28d002a01847638e311c1e03e406d81151d8620140b382f510225e7475e42d1866a036c60b8ec308b268ca146c063007a1d0c3a2804f15da079601e86190c2e30d2031c01503ca037c75382df05a2059c17a81e501aa005405984550c2a11641e1806306be373c72c8e0f1d8e3b5475196a91d7a0da42a78eb51b3a2b8c0d6828d2e7e066a031c1e501aa00540318bd31c1d018e16f845905a2059c17a801500c2019403180b308663b1c75196a91d7a110c2a784752fbe227c00997948867005472c43c385be1164168816705ea00545798dcf07863aac30a8ec71daa5aa43bf8c8687872bcc6e7898482cf1cdc3a181670af10b460f283c305a110be05984550c3a6914b7583671cb90f0e25681e501be00540698ea70e2214c216fc1e505a3038400a8ec283cb00546f2416789425c2a08dc811024d005603280b301ba035c16f811b2e96377422c8bd31c1237ac1718dfb0886189c00a8de105a2378c07e816703ca11d4b11971283cb0b8c6fd85490a9e276470041678236037400a8de100ca5d2c06b8ddd05be2f4c6f584591c120b8c6fd862702ce02cc221804f01a61d1430a872f1bbe07942a78e01095a508c46a8def06b22bcc6f4833306ce2f9a168c0b305c637ec22184c9035e377c702855103cb5f74486401581ba046c16f974b08b2382406b8ddd17a637ac1718dfb0c4e059c027977b0029059e05986150082059c55b40158236037416f80d71bba2f4c6f5974b08b238241718dfb0c4e1a7c3a286151bc600546f983c1196e0ea40d98df682cf18746f44015802a00fc4c8811b01ba0b7c06b8ddd17a637acba584591c120b8c6fd862701660a346f4861d085e1cdc34a869f0e8a18546fb83c3196e06d406787c3170e2f0a00ac0dd0236378c16f80d71bba2f4c6f5974b08b238241718dfb0c4e013c05987370d2a1a7c3a2861503360a346f4861d002a2adc0d993b11bee0f0c65b81b502621f0c6ed8c7e802b046c06e82df01ae37745e98deb1bd20724059974b08b238246ef80fb05c637ec313844300b2019401d808d002a1f4c4508821036a56f423a81650bc2381208dc2df01ca018406980b308aa185430c803d2b1e059c5ae8db51dd6013c04c8bd31eba4ec478480f703ca18747d8843308be046c4c881b305a239247bd880d066a21ac14281b51e7a5894b98445f8c32563c77580b308aa1a7434696e11c925d0c1349a490181046e072816705be02cc30c958f1dd6079430e8fb104922d74027803d01324ec406987430e8a043c08d8195011612c4b84443381ca059c059861905be563c7758b5d17a63c24027803d01324ec407b84551b6a0184415883110160b44736963108be0d9c7bd84331e790b467ae803d0a450796072861905be563c0b38eeb16ba2f4c784804f007a02649d880f7016611546da8f5d00c21a7c3a282d11ef60eec0f2882b1062202c22f8e6d0a4726446e98e4888bf01841b4963083cb072403180d30e5e5e340f28269079a0f1c06094f319ad0b4616f843302ce039416f8b5d17a63c2405984551b6a3d7430c958f1dd6018403187450c2a1cbc79e8355065e30b4bc6882d10ca0e5414281ff1ef60b445ba41678c320b7cac780d70166185422c81671c5a384430e82e31c42117c714881900a6373c165835f1066148c70b870f0efe351423781351b3d20ce7148e21016638344488e0b2dc206ea40cc0d702ce117c1718e2101660b7c22c8e2d0c32563c708861d1c26189c21f870f9c5238b430a8e170efe36f222fc0d702ce0b8c71080b305be116471686192b1e384430e803d01a61854256845f1c1a0a4c70986271576508c5798e1706ce31fa22fc4ad0166035c0b382e31c42110c16f84591c5a1864ac78e110c3a00f4069805102a6508c0458e170476384c31384391126627426396e8887307240328063107a20cc46482052f1a0e3c32f429380a6373ca118af282cf059c027803d013205ac9d84167809e00f404c93b105be2f4c22c86192b1e016406987450c2a059c06882ab05a2244421c82e308be0a4c76c8e7f1dce3b8c3138cb7075210f4770445f81ee02cc34e87430e8a185472b810f1cba397c7358c85032a07242219635196e16ec387883685c7185430b82e2852702cc21c861d0132034c06882df009e00f49d88bd30e6e1d0c3a286150e5e26440da81332a52551c17a81730526394471b845f1c890a4e04c873701a60344aa381730e8a1cbc3a1952901661874027803d276203dc5e9861510320cd41498f6d1dfe3d6422fcd2f0c4e36b2149c0b30c3a013c01e8099276203dc030806501a60a4c06084c708be221c407811488bf117c059481980c2018c08b880510162074418978d03ce3a04787800f1a5e059221cc2df0132034c06882d10556059c027803d276203dc5e984590c32563c03080631cf23c4477a8f851322395421c8117100a) (q (ReplayFast.packedGroup 6 0x1934b048a7a86df2e7c5204019941a2a341c2841913ce00641b783ed12c10dbe18b86ad0e9a09441d799cb2a1e29ec53396210ba617b452096ab14d900664f38317070a1d3403c801905ca258412883af2a1e04dc533858106de0d948934385807a01041e283cb337625820d1c6ad007e00f43d099df078a16fc0d1436f8eca235c3c285812a1e299a1a7c6b30d7625aa1a4c74d2d490bfe04780d5080e659a0bcc17901160d24afd817901160074213834f270a120417f98d8869f0d240bc808b1482179c533434982f2022c2e998c515290bfeb0486a52c820c0c33842f3aad20f1ca3442f18ef602ac18c949885cb0becc6342d786320e6ca1442d187ee0a7214ac3f905290a76055831932b90a5612a86c72ed1084e02980510e8e1ce41c441e380a6013c352869905c905e602780510ba6109c0e140578096011c8999117208e05e402b829d1fba0b4414a86c126b6084c888914105ae446c138897512da078c30e913709ca44c216bc0eb32e10a56899829505e244dc025911705a205e416b935b22220a747ee84cf12b628c4138861d22361c0c8a042f18096445c168817905ae4d6c888829d1fba44cc25087090e02573c88d9141226209c430e896c85af011c823913305ae44dc16fc0ed26cd0b5e168829d1fba012c88b913326b6084c888914103c62afc51a861d05ae573c89842d1853a3f740bc804b222e44cc36486c30426450416884a105ae44dc0f18a3485a305e436186c9008e411c89995cf22620b4489b80ed0a590b46899804b222e05e4361821322821b2414e8fdd03c6133c51a429d80ae011cb9c9046842708fc25286370cd5015e02b82d11fb9015e14e82690426015c1af8047208e012c88b82cd2236001c02e827122225b2c1968349069e4494b1d90a885a30a741348213008e411c16f8178853b084c0bc8047208e0bc47ee80e901320a7416880c085e3011c823804b222e0b3488d82ab000a0174b4742d78942127c89b84cf2261084e894821322190b46025911700ae085cc628179009a1b244c1994312dd084e0259117008e411c166911b0426012c88b826904de4d6c8884213808e411c0259117059a446c155805900b6017417f4057808e411c025911705ae44bc166911b0556015c003800500b2016c02f805d04264d0c88882d104d20bcc894829f05e20d444268335103a42a40c391010752058a179c3ed05a3012c88b8213268644440239047059a446c0bc82d104e209bc7ee912905bf13ac0cc9137227a180c88642d185a2084c02390470096445c16b81790d1644cc4b7897505be260c3e1877312f24d14326914085bf012c026994285a3012c88b8213268644440239047059a446c15581790d22001402c805d1cee39d437698770d8257e47ee827105e5084e0259117008e411c166911b02f21a448998e771cea18dc8a0821330ee1b049ad95f922223f74138896d0c3a0a56be49130842744cc02591170c6e4504023904705ae5884312912f059a446c15581790d261a2c002805d1cee39d410986ef226e03b4250852d070e1b247ee935b2dc64442109c2ab00b2017c02e8047008a012c02689f115c2250c1ff876b05ee2864428840d2d76226c52989d51552198436d831309760e3c286886106dd05e6023904702f20334023904702f203b489b80e91fba03ac88d80810096445c89982130432087cb3781d30c7218dc88882a322821c4c13881e312e9084e209912f008e411c0bc80ed226e03ac04080830096445c899841f043618e431b962122821c4c0f189a715c210049fc8a1882f3011c823804b222e44cc73b81790425002602b800b0012001c0028059066a10a4af441e383c61bbc88d421381a200ac01480a3014a4d74c7c848082f3011c823804b222e44cc73b8e7505aa0b3416b82d93066446c89786a709665e642269141052a0b44389850f0942615c23f82132c12588416f894702f10b7e89982df13ca24f41ff98a9070a282216fc047009a141c36d88ad126e1ec4c84876b13e90b46899844d096601144a18a5305a20b7c9799875042658844f8803315c20ffc50c838582fa0ca4c4b42df808e012c026847b2a1e2b3457086d711c50b464a1844d2f32523423f82132c125884c5489f115c20ffc0df817d14310a5689986ed0dde4d2489b41e38096445c02390471cea39dc89982cb0dda012c88b8047208e0b3411d80eb061e078c21f912483c70a5c7ee8047208e09a4002805900ba57ac0f1429181da1284bc7848083c7012c88b9133001239dc73a82cb04d20a54148912922220cbc0f142cb859a5e2431c94a48527575cbcd428d8c66565ca6b41c9866643920b3c167259613fc96341678a0614049624061802a018472c406382022fc2030c063002a02cc22a869d0d1a1864030819503263b2c0b3958f03923b0c27880db099a383c0f2811d17fe10fc9bc41c9802a018c030861902ce563c74f81871cf603f43a2869f03260f04758868d0e5e06543d680590166115430a845934660a34707809705c63af422182cb05263a8cb5481c9196e0f243ea42cb8c2a18646df81bb05965aa2149cdcf087e2bca146c6192b1e02cc22a845934661d140c3869f03260f04758868d0e5e06543d6861517a6079417196a9023a32dc61683c91b7d059e0318061030e00543a2869f03260f040ca868d0e5e) (ReplayFast.packedGroup 6 0x132c0bd83f503921b74174896b12a6183435586552d2655f4126815d064206144b389690a5e541c97e84b70b7e23ec1c2417b80f60fd403e81790ce21d7c14e81c9007e01041a6817b05ce0ba4265896b12aa253c3a7865508020f74c3f832f0662431a265c3ef318d0d361fa8a8082f705e414e834d07de29cc03d83f500fa19c43af81c90dba00fc3a786ab0caa595c3799687080223fc4df889502f618821a6c3f50392006403b807b061e132c4b5834d12a9132e03d83f500fa19c40e484cb142a272420099968997010432a965723d210040f089be853b05e41fa81c90dba00fc02083eb053a0b5c40c83530716132c3af870313de27b44a9874f0d56195417496868e070fd40e484030202285c4aa99a91429132e01f817907d6206416b829d03921b7401e897713e6286c127958312310fd63e4817982f22a321eec3152b890f5e3a780410e06477c30e8782853b00fc02083f5318e10fc1a941c9803226620bdc32f039105e600c8999106221840bc83dd053905e60bd87d302f6132c4308831106605e449987d933be54542df83c52b1255aa0bcc4cb10c20f5c0bc8861064220c2430c831106605ec356886111220b5c48088e312a924060bd84cb10661b3c1f686c90d5a00f40208043053e632417384f909ea16fc287980d33bd224600c883111220b5c4c348c9b1f613d2448c01902f6263cbff892911de132c43089490d921ab4367803d0082010c44282e70dea143c27a83ed319122161f698c690c300644428998906320cc0bd87df10c22244a0482e910622772448c8610fbe20cc00c898f07ee2622430c01913321f7c4f3883302f61b3c01e8041080620c4c2a82e7078a0a7c4aa810112ed20ce3a98a729063132c0bd86ad0d9e00f402193d7080624dca7b88ef0b7e628437a47df87b200fc01e816f03351f4e4e1986914e50f5e01e804104b20f5cb6245c588022182265c5c5099605ec3568019133228349eb840110c2279cc3283c5053a270a2e2c9330fb228ac14a8a72899705ec00c99e50996266c190898927ba177c4c944cba7ae4fe44f3417b950200644cc883311221f4c0bd896b099624cc3ec8294899705e49eb832112a505ee41988c910622244539824f0dba1f4c35c878b0c1a132c1e687df260223d4499892927ae17140bd47df896a2702265c24f0dba1f4c3c594770fbe24a425a94591202132c98589c0920351dc49092ff27ae24a442187d3049e1b743c587df096e1ae414181e102f7271c0bd89ba91c750b4a3d48c990662064448c01913322584442ca731bae2832426c75f0f0920ce01e804107da240a410c7690bba5ab23e9c8330fa62a0451589611042006401e8041133210044808a0c904320843598a729043270c01e80410eaa213441089330fb21e7c3d085bf078a6324cf1484d80321d9c4cc8a4114f66194a1c86150dc228349cf8a6c8fab0964bb447d39066213400c881905ae1f4c1e283e70faa0d3c4a4948310c3094cc4147d385ae00f402089030fa6254a426c83305ae1f4c4f74833909a20ca3d9c3cb0f65213600c899914e61d4c40c9409141920ce4198019138621c449092ff27ae2662419c8310032270c438892125fe26644f39409141a290419093ad14cd20c63aa89c29057281cc03895890430064ca9939b0db6264a40cc0ab28dd1f4e055803f007a01043e981010faa4c8c4aa8903142d1f561f383d512a91f4e01e80411b0e25dc1f389028f0f4fc442599de8e1f42e487b860521f51c2609a837e8e0324dc4778962883b15942c643f78ed653721c2c03d008625644b984f30a1e258a172c6cf0de50b461e28384852b1d4ca53417992ce4eb44ae401980320a54543874d05ca29cc0bc89e70202283420689c310e20f340f0838f0626651a0bcca73003201e403b807b00fa05e41fb89291242516497f940505a229ea1fbc29505ca1aec543874d0f420f1420e829d0e010b965438295003201e403b807b00fa2584a3682e507ee2a041e28a0d0d9e1ab408097fd02f2279a14ac29515191c0e01e8041008647b4809827124850a5614a8019150e279c0808a0d081a270c00c8101141a29cc1fb89612cc61f2454042d18822582410b877931121914ccd89612ad2270a14ac2d113860a544b0992f141a0f1c53981e100f601e403b807d02f20d7c01f803d00820fc48fe90bd1d1a690c887470190e21e841e589be8cd70fa4cae45e7809252aa2d9c4e5109654822a9d309261e6422291c71f27e1143628e969c89d7176447c44e58bbe6422264c5df0db65ab222fc64d156d10ce306943c885309cc8f3441f8b021d8c3c244078a6e59ea1fbc3d705c90f0e35687a4878345ac19a9194872345c48eb4385807e00f40d2436f8292435200cca9527ee00640ae8a87141a29041b798c513ce0c5c20c87c50f8e58845468a8114f61d341c286d10a2e1934aae951486df2904543807900ee00f4021807d06de17a42d785b30b2a299cbc5858109e628ac28892e1205e134c964436f8f82174c5208a8702ba01e401f803d003a01f4536950f09761644533847f0ec614dc2c085a9118222dc46b85570aa611b42378a7b25ea56b44f386450f0e0d941c890e9203e58ac8d84019a7ee00620d1c279129d006603c807d150e1f143e38595151a2a043a686ad034624a4493892111de4ccc00c836f0c8a))) (q (ReplayFast.packedGroup 6 0xfc338896080f71a2c34d82a680f301dc020803f002e0b5c021803d0ea61acc00c89a913e6094c1fe99eb079619c44bb40778b7e0b44020803d008651dc490933300ed006e020803d008651dc490933300f2249c46b803f071601ec00c801b002e0b5c10c875314721d941c2878280f3005c16b8019135228e44f94077802e0b5c00c89e714722662020c7df141900fe00b803f008251aa01ec7df141a005c0bc801900f201dc01f803d0036010403d807d0392059c56482d707ce221410c89ed06a6240c17383fd071661ec55e98cf0da60fbc55b416792c2059c02183cb0392005c16b89ed1472504c49687a10e9a2b0a0b3c34f00870d34546401d8eaa0f24cf6401782f62a040b3807700fa05ec298801713860d3400c803d0082010c368801d15ce26a451b87550d5a145c27985bf0f3e24a44778ac30dea61a4173852f12ed007622f82b1055a191403e817b003a068cad68b3108fd0ac61a686ad15190ab60b3801713860d341568a3b173e23fc47e88d70fb20db443897ff10562782156c9c30ea2059c03b807d02f6117c298834d007a010c27984fb055a2e7c47f88d723c20db4552993913f50ab62df8ceb0f3d059e03b807d02f6117c298801713860d3401e804314ba29445138a570eaa1ab427984fb0b7e1e7c49388d702ce47841b68a453272278a00bc9c302f60d3400c801714ba264c52887550d721b4c52b851d294e24a447786f102cf19545254017803205ec15689a50a261b441a689ad0d7212d403b807d098e14b422f89c30036010403d80170ba60cdc1588929115a23bc28286f108d619140b395ad0436268c31391da866f010c4e18041240a00fc877833324f20cd421d9292802f00640bd82ad134a144c03b807d098e14b422f89c3007e010402180172c420cdc90290ef066610d493c433788be005cb10801902f60ab44d285130da20d344d686b900ee01f4263852d1386006c03d82b1125223bc37886452f42633a158c6b90eaa1e843cf84d30a11059e00c861d1341005e00c817b055a269428986d1069a26b435c89c30eaa01dc03e84c70a5a005c068803f007a006c00e8041008601ec10d84811346059c19b82b10a0640c487b920b246e134c35442b1803205ec15689a50a261b441a689ad0d72270c3aa807700fa131c296801701a200fc020906120820ac483486a9866a1e9c313969c866f0d3400c89ad007a40a4269992d13510ab6156851100ee05ec00c807b0d520c3c03e84c70a5a005c06889c3007a0cdc17486f304e21c0c7e643378d7a093c03b817b003201ec354830f0dbe12d403e84c70a5a270c1a6803f00823c8486791e31e3a0cdc19a9301317623f449486f50f422b6a156c6a902f60d344b982ad12f91c0e00c803f007a006c0208fd91fee402419982b9056a3ff2354c51102f61aa44e1807700fa131c29680170032034401f86f30e06410419a833320fa10ec83c47038d521bcc0bd834d15b61ae44e187550f1201dc03e84c70a5a1c0c15c82bd0ede665449094a68edf270c01f8e471e3a0cd421e8f5a8e0705ec1a68adb0d72117c4e198653236285a379c17b069a2b6c35c89c30eaa1e2436f807700fa131c296845f002e0064068803d0082010c774920520c23fdc269947d12522484c158a6b057a285c21291fe8d5301dc03e817b098e14b422f80170032034402085130de63ba477690610d52106c8ff46a98d5e0ae415e86a9332a23ea379c01700ee006406889c3007e00f402086f320821c0c14f90dd087e0cbc8694703886210f487382b9219d1bce4e18335066619c41f692688ce300f402083ed087e0a7a156c5130d5e01dc03e817b098e14b44e1803f0082010c3c48755055a1e843cf850909a6481419a90ee8a1300fc01e80411fb20cd47fb42b1807a010c84584d31f990ab628986af0dbe12d403b807d02f6131c296845f002e006406889c3003601ec4948921115a23bc37a86f10c8a0ac42848e2308d66654ad682ad043641a2158c5130d5e006401f801b008201ec15c82b1056a66547838f791c8e3ba410c837506663cea22fc9c302f60d340bc807700fa2bbc56f8a610eaa1ab429885170ce228f4a53892911de2e7c22f8aea8ce30d340bc8aef0d5a00644da86d3007a010402184f30b7e677c49488ef0dea0b9c17489810a5f1b2446444cb8d4a13d222fc1790caa2b1a1fac73b31010fbe3b7885e87af0ccc8b4438582f200644da86450c92633c4d1417b8f8e05ea1a6c7c502f50c8635593968583094c16041a38346117a14ec6d310e9059e0b3908b211a13f484441a38caa1924565417b952a05e6543829d02f20fd40e4801900f201dc01e804100f605ec1af83a503460c3c38183db06422af44b589c905d20e3c92091df04f24012190c3f503921d3c190834d05d2618c4a7434d80f601e41af83a5007a01044e9897303c20e3c8f582731fe90c8603b83f5003201ec18781c927ae24d446b807906be0e94201875f2cae274c4b9838f07ad068e0bd81010392100c0bc86c707de631cbb482e704b20d34b2b8a1482f705e40bd83db03461b1c3ea41a3864205e40bd83db00f60fd403e86710ebe0a740e486dd003201dc187838503460f944f641a3807a01043a786ab0caa47a4b439011249e0cbc0d1438587ea0e12190c17b07ea0c841c2c9ef07ca05e2190c17905ce) (q (ReplayFast.packedGroup 6 0x1e6e33b87190f361682216c755079210b2545d73903752a1e200885e93c70c740f849238986278a1f1c60b12461e921dec9f107c61f14610417d865205f41de4a818db2655a44ac74f112a235c310878303b20e2c1aa4a7da4d24a3c1b1922094e70e3c3b2878492371b4c9e443e38f8a35f41f183e58f8a363a1f1c3e5300e1f143e48a7318e234046c586b50eca0e3c32a98731056147448d81d911de64841f14a738b9e4f9c21b980a87cb1f146be8a7d03c20f943e28d8f071e1d943e48a7287cb1f141f28c7094f7173c53d4a7d8f8a2d3253dc16f07b6103c98f4a739056362a536c6af0a3a2e7200ec3fd003929ae58683cb17e9299e1e58c9c94c304f40e34a5dab6a35e252bc2712ec1112e255844b08c9041e2dd8107024129465b283ff08062dba525c24704860a7a522c0fb338d290611d8379007a4cfc23d9838947b18dc11f80eb059a25f4096821e947720ec1aa831d043128de07c9762946b1abc47798c311e928ae3af85d90f61154e2ef855291e7183c23788f28f4f0f243d34a278b9a540a50dc0e50f0a1e0433594fa943319fc33d99a0942f176450387b50f6e2314ab8483b86320d52007c0370286038c3eb400d844e58643fe80c5001a003c41d454d81fa15340934a15880255fa506c24106a9281e2ec89390f6e176449c96d3140e1b6c6924a098942604a2afc55f0be1281e3e485d9127222ec50387b70db63552503c5d9127222ec49585c327be1ed43db87150ce61e7c6aa46e9847263da213c09d01810986213813525ea085c374957508fa0c940678260940318d49a1497185d262b2343c78d31dd136e05f98c929d1135e01a8039007600dc8618fd309da42fa141c035007200ec35c87a51252228c42184db0d0e0a0c26b897093e71d544f949fba0564004313903889af00d401d84d693eb12dca69427b84f624a2492c925276a4eb242bc8ed10ad25a6201896893e700e401b83c93359135e28e84d684f7210c13d49f186366202480c2b9120127be1b395849157087c1108089006212023b6c76d08de1b5c2f084bb0a6e22ac2824017802e32024c8c017132127b600b942493cf005cb8a49e5802e371a4f1c0172b15278600b97ea93bb005cbd149db802e64ca4ecc0172d75275600b99e0864b005c19249d3802e4ef24e4c01731d9271e00b98ea9387005cc5449c1802e52ca4dfc017277d26ee00b8a7c936b005cc4249ad802e605a4d4c0172845269e00b92f882ff005c0bf49a5802e4cea4d1c0172cb1150600b85409343005ca50499b802e52724ccc017293d264e00b9418931f005c9864989802e507a4c3c0172775261600b93b09263005c4984981802e4d524bec017268d00ce00b80328117005c045496983fe25a24bbc227046648624b9cb8308061004626496d86da20c6418891292d71e4ccb2442582de10949ed4969ab864ed4c4a46798cf21a04d25879e92cf0a3c1cd96ca92c3005c256941492bb04fc09244698112139c234495b898e624a4acc0eb3181255635b9a088fab01343ea42cb97a60b2a00ec3150039254e1e49690929f1d3c99348b18bb222c24a4c78d348d05ee2e0817a928f1aec56c49438d32519a43cc6dd10f124f62f5968a92331d34b4f491181f65d8a202c48b0809010e0558042801309e4004490181ae5e1247fc4251a2d23ae20c941091c71b3cb8f48dd8d82638a46cc0ab2a25234e055965a86ab02ac1aa435b81560d6a1abc0ab06ad1d6e055875a80af012402b48c981565c1244ec0ab2d65224605594c6910b1a64cee48758f1a552a430c75130d512e63c584b890bf1d54c29485b8d2265aa419c78d31fd20c63a8967e90571d3cb3348198ebe61fa3ffc75130c51fce01d97b48fdb18dca5147df81560d723eac0e50fd91f4e26782d08f4f1f6498883152ca619e41d7476f91d651f23abc2fb0b691c0e47c94852cc91bce53885c315211aa607c813b2c6d19c639587310af119ae0a581490f0914be2ff91ca86b302ac1ac40038292025c06b96470752208c9fe881d0006058a296c273167d144e25495ee8a1300d479c4471828a205c9b740118ffe2274063801108e1117e30e8c1687df0514199839487bf110c245845c870b090c1a596b52c4d0d3e01a80d50fad0d360ab9382867b1dec09a85788673020c040866e866f0dfcaaf8382863f1d346b742f38e9a1d5460e42d7895a2db2168c0dd2f890ac635587630b022f22156c2b9056a48ba0e4d07320da0acc84341a38d860a9414f869b03b22c4a0bdc51d295217549f188cb344105e6358824f05d209f20b3cd7d03c21d5c35b832d04d22a5c1d3831504a20f1c0b3956905e6216c46c88d311ba22540a282332666211449383b515160a0c07d95e50fce202c24487f32f8a131c22b846902f20fc4d1a8d9082f347d4b40929482cf059c6be86b704d236441d38a97346a0f1c128831503c21d5c35b8929124e2484a2c884310b24ccc985827d15160ce419e83b5092e08cc0a28e6882cf1f24cbe407d828204fc942407981560c7c1ad40778282049a021c3df26450106363803f853e0a940e781f2807b005c02894508037036c27f80ca80330d94bab4017802e02ac00c83110cd5006600b82d7008600f43a98179003201dc03c801b1402262401f89532f2e1f1c4f7403f8ce200fa00dc041008601f41e5801a80fb) (ReplayFast.packedGroup 6 0x64dc92e4dfb8c0a180492c4697894e1a5a6f3c0dd01ae3f2a6edc6ad0e9a542234bc0f10d2d04ee0a1813a87330514b1c83989a7f036482a466f8cde63d40454b9d89ce616a576c48d25b9127e02a849f01151676576859c96eb2dd49a1835a96770ea456c4aed900e2094071997295d7051c1e74adf95be180c30292ec95bf4ba430092e493df05444f7480580a620124f7c379026d2596023904490d309c456f481581b2037c7e44805935a00cc0e6835a8277051c09d9108818f387406346a1827a052c8534697af765fd2094c04d025116360848136840300ec1cc886510d22234c14937482ef1274bb2411ba8660014056411185660ae481e40138026080200cc7950f2205dc00c8111023617ec2fe86a11f4e392c0ca818b0946055c2e8858d1bfe3a4c26385490aca0b4473787f101fa2054b89411b822200640bb8faf1ca618147dd84a32eb5044600c81770222046c7d786052e5a3eea08dc5fb0bfa5cb47d34111803204447a585fd1e7d044600c811b0d2e17f4350811103320644402411182221e543c987411ebe0d5c198841c900b17f46ff80dd0f2a1a843c88e93100a381cbe248058286510234bc11b00323ebc302858b1f75046e00c81770a92046c7d786051f76159473b80f90286577208dc5490f2a1e442fd85fd0d423e9c2b28e6f173a2594409833128663d7c0cc81911bfe3a4c2e880dd2fcd00660bb87950f261d047628ed31bb617d4766811b003203840738de71d52063c0ca8199087e39f47198eb306ae3ab44888331100a204420e85490aca243472d441d95da2baa08dc4a30272046c20e8e5a823704ecbad8e3280333b4c00c8e5b0aca34fa00ccb3b09463b1400c811b0936612476b411b80921a5c7198195031616346f38e7d0a9258bc07e811a8d2f012401b87d7102216342a4890c80332cec0ac81571d5a38cc3c986970d1e1e443e580190e2637ec4b2958513de15241af93451d4937ee196833306623a8475983ed2d01006621b843d1d6e00647594b3b89461e4c3c8859502b23ab411982371d522cec76b473f82a6164a350c5fd0bee3eaa0bbcdfb0e6a1cfc3ca879302ee2afc2be81530d4216524afc95f195d381e26385d082ef1a846fd87930f223b4c7d78fa10c060394026848d1f8205dc21f8f4b02922cec7e3823727fa00dc01a8e53032a381a59dc70d0f9505de7d78f2d02ee53047a541779f42123402680e50f2a1e4411981490ba2131c0bb8e530316065474d85091c0d05de0a4823301ca05da350cdfb0d2e1e4c347879109621a8438987ca8d4337ec25884a9091202243c98791087e1f2c21e83090606383435085fd1c223cfa350c68f0f2a1d0435087970f223b1475f8ebb1dae3acc2fa84fd1d9a2cec2e8861d09ea3a840ca8e0a9c231e54350868f0f2217f42fb81491f323e2c7d98fab009a00ec11b85d127fa13d406b97391c4d38367698faf1f423e4c7e38f4b01ca013401d99ce9c170d5c0fb4dfb8e7e1cd42b98d3f1da63ebc3028fba9bef00eca684deb98b634ea00cc3310031378666885d7195d2dfe1ff840116fd3776346869d09e9376e76985f91d91375e07087d70fca1fe43f897c30a2202ba6e9c0ab068e1d226e3c04b008e412a6decdbd1b8e08d4113921e9b8f36f4909822b248d36f611482370466485a6dac22b046e45d26cfd1810452467a69bd60f07bd34be0a989e09a5b08dcc814b7390225e72440c2cd04760862406cbf3184e10045b943cfad060ea4406826b91020f3a00cc13b06ca09ac00c4d17aa7200ca683d0351fe218148184ceb9a46316469393d91731339e6c3851d0a2e33b266ec7770af106060c0803299371764aa88a2a92db183c326896c801b0ad4006491b8122023c82448bd8bae160445e99268e33094c48d46df8d76093c3c484bb0dbe326c47a88c31252515438c953499371c8c38b9380909713944259534914f145c36884bb0b86141445399de8a67129c2994c9581ae41f2640c66b27f912e62ef86db0d720f2c128858f0f4a1c7425c892898ff0f2c12886bb2d0a0eba634c0ab0c2a1de4b3b47b384a21eca1a1c0ab0685313635d988e986f55049eb41758f1a147425b86f511fa4f040ba930093db013c4f641cf839e07ba61ac147029605348584c2b806e5d225f5c0f1094e5f1a3fbc4af2b9911ce19f844b0e9102c6245844309fe02c423988a10fed2f9e16694a497930734167805309564d6c143898708912e7607c9712970f1e24cbb4b83810a675a5bdd20124ea0ccc8754a958b5e06ea546ca8d15292dd60ea821c96df41548bd82b523152db6905833325052d968aa90ab0666452a5aec315062e2faa5a7cb5d0bb217745a74b5d96b217545a94b3f8ed61d9c3b48c72952b2a545954b1d85d20b02589ccc90baa3342586c0eb01152bfe028805306fd2b2e2008aca95ef014c11f808a95eb04d419b4aef8da61b443668ba095db17642ee8c2295d730ac2ea8c2695cf5b0c214c42904de09e4807442988523fea570c27915bf18745a24adb810602241874ad999362b3628e851719292b2e1ff8b7a959309c480c4ac7a5320ea48af416798422d340b38cbe95870cd422f4a9595ee100c58a4a8d951a2a5255fcd371a592af60de984d01a12ade622831317d92aa65fa831318952a96628831317f52a5658e83fd15fd2a3620083ff15e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39861198e609c2f0f9c70b46a182861a82738c225306939ae2f688fe86c31c9c1b0435180720d42089c037022522763b0889c8a1303742844d938d9a64b24edc77713b5271e05589c68f7743141388fda8ac332dc3238cd6819310ec064419dae720caa064c3f101921bb40ce85611b261f2c3dd8e06833b0fc43768e6a819303241f8819d0dda10c47388e8187d24dea738c1bf1cd717bc3e54561819215826c9c7cb0ee617bc4b5c4310f851ea63b999228ac310c4195419d81920672195c1bb0ac60702064c0c9014206bc19587732a8e34d4068432b8dda3fd20eac3651cf903260c48171086203220e4ce6b1cdd0326064818d8ac2159c0e140c9a89e3fcc69f86ed01921ccc7e087a9273217bcaa396210f861a2c34c99cd0b2a6124044848909523ba410f84f1031a3b9ca238e711b263a02064d44f1fe61bb40b5818d02de0fa47fa87930bde551cc8b96210a8e070c3e18017025e1574747961312d61654c2498cb065607542448ee91ce203240e483f1288d03267738d3f0192364e6c993fc9feb0fc43e54ff38dda67027f5c82332e53f961b283632229396e24d865e9b8759a43104d09a3e249ec945928d0c3a34221c8d1d5072234226c9ce5b0c4d32464b98d9319c20ff46484d9392e62f6a686c39b18e534266c985dd1b8531e66848d0c89a7040463c42e5a73a4e8c17244d189a24094266903089a3134426992ca9fc31a2c34982dc87035b2ca6c83809fb347648c886ef23953f567ea80e501c6496a7ead19101ce472a7e9d24d255a1bbc9504fcd829204f48914e75902a42849309037251647540a48e749f9709bc1398fe08ab71da43d893d50ab53f26b378221063a0d52689c2411a253f1e87090d7065e430a7e0c7a90f953eceb2886f49f5f1aac3588b449a27278c0fb4d0d9a2634327cacf9525ad3e9e01784649f3f3f8c8b49189230a2b848c94f9989624e227cbc0e31e0d379e27181a4902b20546f34f958a06425a279c4ad09e537fe1f681a4902b038c40a4d3f9bfe34fa7c8c229244d3dde84b925901b23e425bdc23327f90ab6b9c819c83935b1c5fe82ad03923ddc5bd4f93865a5b2a7c8d135250248d484b8f8f827e00327c6c09b0181132e34984ca9f1716bc2e84f899ef606546ee4f878982029a7c1c10b2ade04da7bdc68d0d3a13c27bcc68d0d3a13e24f1c9e306ad3cee79d91ac9a2f5b240be8d1693c7278c1a94f77857e4852087c7450e86043a7bac9ad06ad31ce08199f0801b0d9c00645518c2a3b447558ebd1cb23a8cb54855106ce31ca4b2c04912c91efe37587bf329939c601d80351ce13d760a9858c9eb33f547f98333200939decdc84f49cdf39bc73b91df0462491a740ce81239139160598e451c7605243f94f5584922c32156c2ad03913d460a49376852f1a3434f82a685130a2414b86a69e97106c0df4f3d8d1a1a7c1524f3ba30a1bbc8d24f398d22547279bc68b3319342632a864d1a11128e25184849e43588437598c5337d02c605996a91c1e3b0c75e80b11bc93c7612897249bfb1aac3a7968d2d2d0a6e7d88eeb15c237f2145c29b05153a86c62842b1d4130b63768c2f0caa30b2593cb6907922c9a78cc3fd2c953c3e01b8f0b82864ff272ec49709224b1272dc1430292396a313c1430292434a064cee71cba47345b79199237e41547848d3f22f600dc0a284910c4e03220eac37b03aa08821e0c3c1215a42c419790b29e0f65cc9b9809e9ddb3c1c77690dd066647da747c1351d1d3c0678090b487af42bc1eb91829e13472c82a8503237d3c1e7768331065e4302782c5fd0c064aaa781da13316e36fa780d199066645ba734c1431cd13bfe3aa95149def05249fd4eeda3de434c19a92689dcf0134025804720cd3b261f684409cdb07ccafa8e6c86e70dcc3a4869f1d91384e7098ee692cb01344b24bfd8a2e2ff25b0c65516c13ba6111821f1b7939be73b8e6e9ce339c48034b678dda18543338b669c27038c7094ee79c26039c06f8fea9dc700dc01c80351fa53b5ed1997d3168937b6059829f1bda3c5c7978ae11db53b2617093cc9d8b3b14938912b06ce48aa762cec5223e0d8c8894ec586ca0da490c4ebf86ca0da490e4ebb86ca0da48ba4ead806e00ec8774ea18eea0cda74dc097018d043e08789849d1f185ca394e858eea381a721c18d030e390a740d18f0dde475a72bc0491cad37fe0718dfe992b039464a4e5d9cba42d273fc363220534fe69f8dfe9c870f047214e7d827a4d340e34d3f81ce34fa73bc235045a08cc73591f29ceb023c9b79341104a0ba4b7c4e71a04e1bbc8114e6f9cd63982736c6190e9139ae1ae8dbc9cc308bc11b91e89cbf00ec9fe4e5da15e1bbc85d4e5ba19a1bbc86d439984660cc41cc4e578096011c8214e4b905a079a724c0530476022a723cfe51fc10f061e08331066645b2721d35121620cbc8564aeba29e495c867924915d6494271bc54929ad38ce2fe860524bd38b601b97469c4708dc0bb436f986a0dba475c8eb2e7136d604797ae9b3f36d46cf4e1d89261172586c04f1619386ebdd80c09c2f07b41d083529c27384c06e80e52011384e7f180e12315379e6f3904d01aa3f8a708ce111c26038406d8fc89c273fac06a90549c23037407280d71f9938363138ba09c17013c074808a9c0f551cb9c4dffab4a568c8374dfb9bf6) (ReplayFast.packedGroup 6 0x6844da95f9171a14bc0cf85d321161f2469f85b508820fec20981b70cf22594572966f068e299c2d8868b0d221bfc2dd87390c7e2cfc14a87b48b6359bc0ec85d30f2a16c43708713013a19144a1875d0f6a24dca2c988b168a0f2c65a45b1acde02acafc85d30f2a1df43a485b1113a1b2c04e4a67a15e68fc9429239213644e492e807d001922763db89330fb2227483999811eee14445338b32913b548444e8b2c960b1aec6054ae586aa59ac3a389230b7525962e98d91117624d446b89650d221a6438986451b1a35946bd987d23c125963ca85bb0e8e1ce41aa81d92cde2b9437f941b12c92b960ec809d0dc225966c88bd51b1a538425a8cfe813b1a9c04e86568cf357e429785d321161e54a258b0f0d2212cc34c84270106020403f935902422594016821915ca33841798679160a2fb460c89430eba4f3c5a24ae58d221a643898645117624d446b8d0319be37145728d14961f16ec08385350e72150c043807f08fe0304014905d167e1ed449a89330fb22e4c1798b0f160a32da5c9cb3f0f1652446c68ab7a07a50eca1f8cbc936b05c40cf86c3061226d40aa8c071a36263a4dac17106121b0c5c6852f033e174c84587c90b6a11041fd8413036e26d455b8b932c0e59bc5ed90af347e324c942923906ce44e25edc699305a1914b0381d905e62f6c4a1875d0f6a24dc49994590fb2622ca538c0097b707641798c19180650125c9c2f30d86263c08386cb0dc2607c042821f03b2300c3db8c21347e2f6c1e48b92956f1f246c888bb156e24d24dac1a1016a53c446989b50066150c2dd4ab791ae0c243e48ab70d3260b43228d8d1a0740f48f08d64956f36443c586c30b76263c29a86e1303e07646818d831b1a40f4a709561096a50fc55b4da1993a4acc30191b09ab30c348434d47967e2e8268dd81f0696041a603c3852c0d2e360b881a10f2a1c140d096e9011242a436183090df6263cb038b8d136b53c44da4b8d833e5ad409049699aca31bc4b48d82913b0f2c64b429592661f6444e9521052a35e2582cb8d28164f4c58286bb163d227667b8cfd113a33e25eac94f180e61f45ea4d15987e24bc5b44ba18f62501436d86dd1741340e4a78d03180d343e1cf839d0115306665b83c91831300e49b893328b21f64a538c011806622a681d5b517a933865c68ce097db1e2c30694f50d6624a447a8bed0db641ca64ed2bb256a18148d94b0f87920f2c5829521161d2fb63a6956c91771ed445d87691b512e362e38b0517da0f3458f4b0587920f2c5824b8197962e045c68101178d32663af96550f05253e6ea8dab1b9237446ac8581129d300e60183c9196e192464e4bd59b4a67bc3d88937126a235c5ea4c079a8e343c2888c9897ab301c6638cb717aa337a64ccd471b4259f46df4c07980e340c68d8bd51a29301ea2c86b514ea18845ec864917a1300e60386491805300660083c91931412682594469ed33d8c7b486011d6114be2979048a11733848454c9f993e423285ed1b5257a180496050bb84e245b2858c083010e04844cd50af9ace16046c74fcda6221f6463f407d9f9a01f4885508da54a46a42fd92aaa1174a948d48605253d4126824908b0bf617f49705049a39e47542fc91c88a5f42342974c9fa092327a856c5270a4a022a854c0872ba11c1637d870499c3338430086032539429e12b8032a1174b9c30292ea8a5f422c29791d0a11b17cc2fb85f5238d422e300860325c53a6e06b8e9aa10f1c1c21347058e0a03c42135079940e23142d450498be617dc8d34ce1a34e17fc8d24c9fa35618049534c418df641225edcce11882375442f8bda9727327c5fd8b93195e314465b81ff0a220e3c90c5073967a2e946268caaa0df04046c54ce38bfa180c9604bdd97ba50d467140f58a4e03d2750c5ef327204d43738ea09b371d7c6cd506da1fa498494591d532e66074d294d538eee417268ccd190a22354a81fc235045a089c8ee41118222432415a903ea0cf0ccc1388b04a0c335bc2e08cfca09702cc22a80bf1ef1137e26f90498e0a1a9a439c87334a5411635d9044a08f12c42568712a08b094426e500da01a463c06f8feea01b038c06e900ca087071ccb9814921b14106256981289e712a42794fa38166125c2458fa2a07b1d4460f50398b9a2792817c1ed011540aebf284048f4b504cc0443e38d72171c28883e28f371e943cd87a2a04b170c81250298dca0334aac5027995a3184bfd8ba6a04b4f0c3d1892127c64bfc48e4d5f9abe232a5f1c317062a2f8a811d313142940562ec85c30c0d404e2e18d6c9cf302cc22a974d1daa3ec470497b91cf113de80984f6898313040684cf18a3a145c6785013897a636a808c50109fa414a064c43d01910f0e356980d078540261fe8cb6a00f097c2e85005a63a2dda800d36b098a03427fec3f10ba13fee44b84749feb4d6c1f9835c81933fcc7fa80c90dda1eac3e585d108620644a3c4ff581921bb43d587cb08621dcc7fa856302a61f0c34586992706097a7fac6ed01921eac3e585ef0dda03243d587cb0ee610c43e18d350f7d3f6e07e9712864b0c941c14fc993ca511a7e0c74d274d27762f589dc96bb54647e4436f82860dba552cb5d154915360a5854c92e31ac44b8475787da1d5a774c6ad173d0d3e023834e87df08bc1f74e8f844a575272ec49b1cb9)) (q (ReplayFast.packedGroup 6 0xe1424281a72c660ee416d82b90dfe1edc4fd4399993e11040d48398851f0a3c68946a982821aa239ac3931add1bdeb0180408d53053488245b5829204f48904099961e47e4564924a801b292c297800d086e10fc2da400d813200340cf8c730826110426fc39b26f501f603e909a85333b3414c8faa813300340d08a4b0a5e03c426f80991579137e0068a4b03790e0e0728bd6853318147db425d8e6a1d041c140bd8e225b6a03ed0970c0a4162006c0c1001a01f42638a4b193e14bc12e86a90dee4754975814b017a061c57281a726de0a6485040bd834a06a405e84de8def50845a7816f07961b86b6b8b128d5314bc354818715ca300c64f84c717aa09cc55f91d525d6052c4b446a98a5e069405e84e70d520e1455f87f721fa4b4c02b92eb227a12544a18e8d087e674a354c52f034a02f464f8435086e2afc3fb86f71205097612e8a4b0a5e327c00680c1157e2adcb248273180619e692f860123210ee682d860121390976525852f00fa02f41dc825d09bf1f2cb5f852502a2343c2c6425d949614bc03e80bd0fee030455f83b9001a061c370843f329a1f2c354852f09ce592464f86790df6137c12e81f50f6e180453347b7a4be09bc90746e18a5e16d6b5f87ca890b1edc53343b9949614bc03e84e7017a026c0c38c9f098e00340608435086e06a455f87f70732128423f84852c3600c437086a909be0ee42da82668d533eec3008ed287331edc35490b9233a46448ec877f07311ede2fb86010d5101f60b78a4b001a14bc3db8adb15ca327c060807d035a069c504838516b609ccb908bd5a4c249742fd918e96b72d3c8ea92eb227a4b7c06e854f16a62c8c1ff8e7c80fb292c006852f0f6e2b6c57281a5193e030403e81a918e62d6c1398bd518071c443e54bd5888249841cd85c896b72d3c8ea92eb214203740a5808f10e75c9c0e3407d95ca070c21a843700fa21cc1398abf24c12b9681b90330bf63fba439d00d169e475494592611cea21ca56dc0c1288d2ade7f886012069003600687ca92d3579caaa4943a4c2475497890fd227a038c11a80f9301d240e930928b073243f2006c0c1128600342938525017e682c0d2890304ae041456d400d861203040068a4b12d2511c5f58ab692d306940828968956f1c2c18486ed04d2061c55f92f124c2475497592d321fa08d40a580e3093a00ec17c941710a2001c4048114949703042f845c9a842172420e83c91625003606096bf0362511cc9d816b035a105c20981a9149601f438583090d86069448182a5201a59bc12b8e57001a597c1968abf25164bac969803b1175292e18486ed04d2061c55f926123aa038c83649b588024e324a1c5f10a5d1c0618486c312060a94525825703e51bde94592f10efe4baa2e4d6d728420f2420e45bba6de4dc4bb04385936a42f214acdfb2b32462c2ff918c820f1c04b6940c182e2067c0d08c030b92030421f843502aa041cafc81bb020631cc1cd8120820f0554b0183852c0e041a060c171180617240d0819f0182110414a95f9317a00a4ac78ae526f606ea14ac19f0f2a0becc5186c72c061cc49bd85bb03761a64a5240c182e2300c2e481a1033e0a5421b86f70cce250c55b80c10052009c1938ae5024242c4c6b4ab78106617a4a1d8a30e561cc42dd96070fbe250a37bcab7052a269c0b88c030826105c21b85c915be301c5ad85bb0e621eb434586f717aa390237bc5450e7218f437b93af15ca42c25adcadf0b92068484587950d221a6426196010f5a109c395808308fe18f45ea8b5a980f628c39587310b76581cb37894318763902601c2950f953006afc81ba97db33c468c4b5b9b0e35fc5ad82c5185e0f1c6694bdb8eaa30825eac66718762b7a5c9cda1193a17fc30091ae971b124496a4b3f815659da599d325053e580c12b965e95bf2b7c8e691d70bfe474a55bc295156e05c42e487ca961f2c3c805827923c92c3e139826f1ff11aa687d913b259e1aa496d4adbacbe047c8174ab7852a14a2063c0d7018d299e8b990b923b22b0c8dd49fba1f6497c8e8920f0286038c19a8350936b26d42fd85f3236526d695d85f7236125a60d29627053d259601a89fb14f1253ed1f8d909177053471147b781e23e323bec13f22111bfe5da85811755195e56d961e801b498c946923f2146003489f4295934e0a520ebc65704ce075c1aa4679ad7e0e8cb0290ac8c470f241ee44f1894e128422942958f920a5425f86c10cf2644c27896150a5e422c2e9877d02e2272498d819f0e8e1ce42a1973908aa1b04bd688bb18e606ec1fd8435086e0d5438981d90d961b8437f94010f6e24dca2c894f0d6661f4311494f97022d146268cb48dff1bfc4a748bb882622761cd883b26b6666a3bec679052a12fc36084f133ea05c498d819f0a8a150cbc980328dff34a44b48bb68cf30a540b889c931224c6cc28819f03425ce43a385450a86174c05b80330cf2047c85683a103d307a41aa46798a4a4c6c9d787390a6a12fc3e4937b020e06ecc0183fb0e161bec31e86790dfe351c0b346ff85e624d449988d726221f6437f887118fe2fc237fd611162e2d245398b088cf3364445d94911b4a1e2c49a867914ba337ca1f943a8cf3524455b45b187960f345f8429582e206840cf8795136a57e42d88295086a06ec686937a8b631bf46ac429582e2) (q (ReplayFast.packedGroup 6 0xa2c04e48b381b622ca793c58b00193c8e13883509d470e6c41d4e97811667f410e4e938d2a1a347e84e8f9d46396403080b300765c443f1883d2d523a3a731ce631d5604fc72c4e63827a05247314e2b8ef62cfc2b49368916713fc4594e279c4e38ac3028f3f04663c8a715cf2704663d0a713ce2b0c0a3c8c7be8e9313f6389a715cf271d2e3e044fd8e2a9a371d3468d4dc78096011c6e390690c0a41aa37cc6f934712de615f8b789fcf15bc6394fe5970632f27ebc23305ee510c1ca42c78d4608eccb782c703a631a410d4fd18ac6411c39f4fb7a32e0d9c8bc4fab89423e3a7cac08701120e927c8c4e90a513e3e27496e89eef1f042204aed891612547cd477d8936126457645b58d5216d43be919a819303242c54f69853e679c15241818302345a784d81d05ed322e3b28c8a864b1dec1924db98bbe176469d4b8995962e2a5b1cb631711316e2ef85d918b5355e6dc85d71aad3b3611b8f909d7f08dc11891ea9d5318dcb914e7f9d7e3f948914e478ebe1dac7234c8b8ec2322a73ec77b066d345624e849525293016ad78c051a291a8637691b7282e3aa47538c4082771a8409d4e75857252ba723c767190d238647085728a033e5427e85012121390e8088f089c4703b49a44adb8bf2463209dc13b15b605048524da19c86388c972849725912b1602680471b42423c82f9089158a424a721c4991c8530d68e3877f23990dbe1b78c351c8d13d631984c109ea020ca464e578442087c014808101a11aa60a586a89bf71dec6fd44c1898213d2723d19b028a052485b4e438926126c9684e41a4be08d49774e23892a12749664dfd806e00ec8784dfb826a56549cc4dd59baa42cc0a391a69bbb012c02390629bab052c0a190de9ba339fc8824dc9886a0caa6e1cfe7217646126dfc2e31591229e2eb88a69787193432a8bc29b57391c7e84da9a09e468415f91769b4b65340418d3532913686026804720ed30162fd85f923492ff65fe8c04807f1b2401f4d9398ae144462f42558dca095417e8c9e9ab309443c798de9a8f176c28b9a2094e716045394d1b8c9a677c9d28ee89a2b4a8430291aa869347841a489150cee4fb2689c64508d656b465b4d0d8c0e1e0428786453461342625d8c9a985f32dc61798d090bb030ca4747a588021e9442e4d0385d20f0a0afc51102bd2c7666f8b691b0e2f646478b1d1b9921d629b85d510e929b63268a6c99e31d445394ced8f161b7412793ca8f0f1d7c3a68786916712344594ce18c9232da0c2c40f0309334e3558dc2993f1b2427782a4993b183c36c8686890700c42414c938e9a677a63fc6bb26fd318e18398c098a735bc0808c64987f1ac4174824f050130beb048c46983333b40808c52981719546fe4c07a8622f722c6c1c30b1a0702601c6af0d0d2f8e3a6878097ab0544b224ba98e9a32ea269c4d31b5d2e1e5f48101187d2e0e6c6810118dd2dd6a708d5496e7040462c4b6397522e940808b7896b764f46a64b3398c6358a4ecc15d1369234646886f0920f364c65b46858d0a16a2262c6552ad1078e26284c303c600ca0c2c1852d7a2762342c78f0d09152e356874d0d9e5454b568929124e239446b864d120e152c3c04b138eaa2e1a587c5372cf1243e2009023121d26d650a93131369036606c8f8e8cf32bfc19245f397aa17cc33c4ae5847a2dd41d24adb8d4204ec85b4911806e54344884ac9816611546ee41fd83fa3632561c037006a3f5a55ecd270b0234722e4c5c919e50b4e04382d28a671c442994ab7997616046584aa9a0263622533cc970b8e32f2525cc130b023072296c0df046614b24bbc22d046625dcb6591ee82cb001400381649413129ca7649fb812e2d8a296c2730fde14b24b4c6910d321c4a33cc67924c1250e18c83569207493484082b524491ede159822729691d0624b848b25b913be274801909dd1b1679b982c8b93160467e44f1809a011c82942c98f2a16b416486a6851303bc144842685eb13c4b0e400d801a279c36280b308aa1cbc34687ad1ed2005c0cf81a105ea1edc9e38985023a17242f887408f6f57e42f884dc85eb412405a8ecb1f6a26144c880152e12052c0e380f71ce60bd44118b731f391d067df8ed10c023ee2362c9e5001913760e081bd082631ca242c9bf06ad0ee65f18aa887331d3c32a86cf11f256e449b838b11de59c422043918736667c41d4385970611020fbc707088103063aa831509b900360068a4b018206840cf852f0f9214a4362937b33f50306525800d018207dc2978c9f0f920694082838515ca0e645ea8b3304e62d3cb0892ea870b0694082852f193e1f241cc8b33070a0e421ccc10501e60e6409086c50a510e66043853087232adc64f87c9166619e41398b452c222d345a496a7168d0e162fb85f3169e3fb4139918c85b714a429742d380fe14c2147c32f161107de525852f001a1f24b768c9f0182061c0fb843f2dba0a3c1a982d3072234241c285fb083a0cbc90642d3887e10dc0c3852f2dda1e4416d839903865ce4164852905a60e1a1ccc52f2dba10fc0d3839885b717dc16d43998772299c30080d7250e43ec907881720850b6e721841c83ef061c525852f001a1f24b7680f1193e030455f85292c1a14c43fb84c70d8a02fc24484a103ee0b6c1c2d2d321fa4bc4561921085b7327c33c8399086a) (ReplayFast.packedGroup 6 0x30cc1b986ed0c5a07d40f8935b065a047404482231a9200cc4cc87e1011a604ca1984c7015e380470488bb1bdd18b634f868d054a02cc01d84551bda19044348f7d168a505c0269a1c89bf16fc0f2825f032a279c0c580a7079e3c4cb9f83011bda3b941718f1b15da062c0ca8e5f0282137c47043cf8166115434a868d1f121c4c1b9868d0d2a1c4c34f82a52e7e0c046f68b1f1dca3df43e587c10c5a0f3c0a58e951f4a2cec7bf462d8c2a012c4ba897f12de24644bc40a78c2a199c385869f0d1a06541528619064e18543338645031616fc3a280a718660d5432083cf009611043e383fb02e6245c4e58cb712de667455c40a78c2a1a3434f8195054a1864193818b0d3a5ecc2528f1b0c5a0f3c05381408c5b1864193862d1d4e08b474f462d9dd608b479286051e3d0f3e7178f13016600ec3f09433081638a4d28887e86031a7c34682a101661154316425f832e079612f87c903ca097c1809a2f07a21864a9181f11a6a162c2e797a51fa25bf430a86671f465c44030818f2bf237243208eef17f90c061f8825e85171d1430c8c8503e9097e0f283010d1a1a541458713208e097c7c78fd08603079412f83730602079412f837302b265441e787e79db2066a1e7c69f0d1a097c15081e50f961f04d17818f1f7e3002180ce591e7a02d40c79a2f021d097e30c825f07da372a12fc28b03ca10ec0cc96fd1f4602cc22a86950d3e1a3432082a31dae097c3898e9313ad097e21880b308aa1a7434687cb0602670412f43018d2a162cb508ffc8517079425895232a35079618080b30e8a185430c887d03ca0f441e7835703ea5d5432087c90cce0a2c41780151f7a395424a89c51c590f3e0f285cf079e117e3e48528879f0c040f283d103e6173c34a868d1c5e1c4c21a828b002e0d6672c86950d3e185430c819b2bf20b84c538c312e760d62145ce051da907ce30a8e3883cb005c346869503ca0c0414583730e260b8c57680b308aa1d141ab81c90c32066c27481f32bf207d45629755079e3b5422f8e9e879f005477741f386020a2c1b9819b0d1a1a540f287130e8a0d5c30c939103e602247c743739eee1f2a145c01703ca21f4180819b086a0a2c17184e915da3c6c29483731cb25b9c13480b5065a5db4b9a83591d6238c46f98e7a86e71bb434f868d054257e4a0e8c3106b23a9c73d8eb513f6383a1acc87d016600ec76e428b8602079434a869f0e8a1a3438987cb05160d6c72c93e529350a2e346869503ca1c4c3e58e1f1c5e0c040cd843510fa1a7ca4d8fbf016e58cc4c2973505ba03dcb9c973b0fce26f20f2c87d06021d143dc8e2f1c3e3b640f283572e0e5d543208359137a5de407d89c50fcd079618084350f7221f43a2861903ca0cb41ad832704d2102c4de83cf1ccd0796180819b0c2a199c21a97b3094a3c6c12586ed0f721a7c34697071f2a0a8414595f903ca04c47df428b9c3e38bc43e80b300761cdc34a87430e7a1cbc1b9828b1cce389473a93fd1d4d0f3e1e78ec31cf50c0605984550c320c040cc8f13180e0b8c1f683e9087607d476b81c91c2a5c440da8e209c2b2bb47774c078f561a5434687131d2228c62f687ca86031ee47178e910b2e16bc0cc83011c2610ec32083591c5226f47758c071d860cccce249bdae5e38c21bac29701661154d118375137a28c4745428b8516385476d43598e8a0d64b728e4c9c0b18547434df3879e3ad2642ce5906ad2c7e56480b308aa1854d1189bd1ee631e468549918d3a1a7c053c991036a029a4e8c9d11ed92b8626783a9163d28de3a283572e822b2405984551e2e38fc7708df33446419c79949d181663f147028ae11de502c67b180b0939b3e8c77c8e631d563a3c74f49bd81663b8430e8f72885f5ddc02a805300a21d1430a88d506b25d544de89cd13a210bc6428f4d1ee628dc72a4f11a7fa3be6788823704563be2788cf4d04523c42745c0b31ee637cc74584970a113f4600b819a9f7f02dc0c7810e93af3d8c1719710939f1cdc3a185d3083a638400b49cb8c2a275c4e594b9139d3d46059803b1d963d447a24eef816600ec7774f7d84de09cc6f44f63802a398c72f4ebd9c6258dc75e4f418e6e1d0c39e86190e5e500c7364eef9c764ff25fec74506b22ff271dc143029238ea72fce5f016521ce00a887297a738845e98d4890e75de4775809104f221ca761c0151d8539367638e311c9a39ea761d72f108e5de2726c9c5022511c62fd8e4d1e823bbc2388e0097fb3b0cb728bfc980f0054b9795c92ef118b674f9a330c5a2d12470c1030e6e1d0c0288c7313320b8c4704297852e301c0594eeb9dde18147754f439f8618047de4869816637cc77088691ee53a6603a806f0a5539467b185fb1ed922d67288e99116a3812789c0151d4e037c6f24edd802a4ff276ccf8b031e2b22748c0b308aa1a743468f1290ff02ccbaf887f1d2138a6bc08de49c4b383c71286051c51396630c95be9c3f005476180e71d4d2bb657680b286eb3ac40a58f6286e70dd41b946419cb219041168edc8283387c0a04c339db230cc7634e21809a011c7104e2f8166124c24a8fa490fb38bc43e4f3f9f7e3ea42fe8eca9e271eac8034c079d3e3ac46f28ae11da92e46a178c07172109fe34a868d04fd3b660a6814b1d5539663208f1282833b1c0a08e58851708b41138ed8813b)))) (q (q (ReplayFast.packedGroup 6 0x2cc01d84550d3a1a7c0cd84e927fa386c13486a08163002403981991e8210f40298c3928c601440a080551f46018402280b30076115434f868d05464ff476b4069801230e403980b308aa1a543468619022601a438980b1032a062c7c48309087e07c41ba40b18d1a1a540048c3900d21c4c08980510282029c02a8fa300c2014c02280b300763b640cd846726ea202c21f842e80d3044c00480a7187201547d1806f00a60114027805100e61a7c3a287cb00d21f044d983bb023610fc1878ef90fce09a40ca80b0823701440a08c3900aa3e8c0308053008a02cc01d973527fa2d9a089c009014e30e421e8c06814f30e402a805300a21cdc3a1861531c263f44c68aa315362a74324977d2d5101a649f8c3900aa014430a8a9f15822b3c1628ad680131d1430a80a7001201a40ca81970316044c1e885cf17ca54ac14b811b087e1c441aa865726f64c8208dc3d113a21f240598b1f0bfa0a6a089c0a70e6e01a434a8113001206540bb41138e22044a034c06907a20024053811b0b9e06540cb818b13ce05fc42a87c90c3205cc0f8808930c105fe30c84df0c5a07c4a91973282e702cc22a8ed71bda39441b9977c823707cc034c0690012029c059803b0e6e1d0c34f87450d1a186430b872f1e26065c0c582a52a5205dc42a817f02365cfc0f881f526b611046198223065a04742e880331332131c04682e31f4615cc6a487e1036605cca1995c7015e15442fd8e0082371a7c34682a5060237b44e888691efa046c5a2417f80d21ee40bbc7450e5e1d0c05387370012062ca948ac90ba105ce059803b1f8a3d240bb8fb8823702ccbbe85fb347501a60ca800980d23f4421e800880d300240538199031e01a438880090332029c0c780690f92029c0c787450e5e1d0c39b95290ba23efc05b9733130a04cc2c540698c32563c034874506b610fcbaa882f1daa395474e8015108d044ea8887ca80d3685c22c9732801302cc01d869f0d1a05cc089817f054a3c4c14583011bda21a47be8b450012125c231825f0c3a1bb46f48e3505f2050c427811b2e1d00267be8ef51caa3824ac6822d0012050c0348c2a82ff044c05387370e861a7c3a2872f02fe0a2c1e8818f27ca54a42e8417f82e61cbc0bf87450226029c39b86950e861a340c7952905c25d5434f868d05421d141ab80b308aa5d3c4178f2f1ee63bd422f826f12a105fe08980a70e6e1d0c34f87450e5e063ca94817f10e60a2a0bfc7450e5e1d0c0538737031e54a40b986950d1a05fc170c71309d21f242e8417f9f2205cc05984552e9e044c18080150d3e1a3415080a70e6e063c01d86950c2a186421a87c30f96173cafc835905c25cb4c538c311e363c2cb954113814e1eac0bf8113087619040cc8173064e02cc22a8ed703221a743a199630d1a1a543898ffd098e36fc7d189d70816054cca841138c320c9c0fa832d02e63fd4b9a8f410876066478981910d3a029c3a199630f561744a9184c7186636fc7d18d49085239ec71881131d8d10a67168e44881711c445a4327887606640c8869d014e1d0ccb1868d02e61eac39b869f0e7a1cbc13483f3054639b41ae81c91e261744a9184c7186636fc7d18d49266221fa0bfc7370d2a25ac3e54173814e16fc30a86190c2e199c3dc840b0c96066c0bf87c90e8a186434f868d054a0c9c1ad819b0c2a199c37680b30076187c51b97550c821f1c22089cf02e60fec7688f2b1f5a10a44e58e3b09265c3a439c3d127ca1742325c6150cce1f243dc87450e5e1d0c0538737031e54a42e88fbf33925cca30fc6152c4a5cca205c7b9014e1a743a199631d21029e053840b08b20b8c7d18bd3122e187c42a8195031630cc388864b17ca09a417d852915e226442638ef900c24cc472f8de48c97029c20589170c3e065422c8197052e00543a2835510aa30cc1718fa317a602cc01d937b15e621ca30fc917014e102c22c82e31f462f4cc4f88d5087a1c44baa882f1daa3d3477a8015045e3bba205c0a70e8a185447089e70c960f445f2952b122e0d543e4840b032a4dec5798dcf1df2381473c440b8e8a0d5405984550c3e5d54205882f052e2c7c7d88f4d1dea395470480151c7608bc267827900124cc2325c8e113ce029c0598455122e1f9c7c4864b17ca0c2451885d08c9702cc22a80a711c2279c48b87e71f12062c0ca864b0c3e00ec14b801506ea5bf42c58bd30ac62bcc73188739b9e3c421bac29710e63dcc75f837490e730cc4398e288fcf192c3f3840b91aa627cbaa84370166115430f818f08165bf45e9845f105e0c0c5788c31345e018477789cc88bf3dcc76a8f4d1dea395474e80151c7608bc488440b91aa5d54059845508be102c73383a91d8668cc5fb4917887e029a470c43d014d21fe6f28de31bbe0054734445faef239ea1e7c0f3095a26a20f2c15913d9029e0f280a7032a065c0c585cf079e117c4f383d10c32137c220862d03ea04740dc89988c5b1a3434a87130e8a37b458f83550c823df49bd825f1cf1137e34686950e2602ccb9f8ded163e3df421a825f1f0a3ec47048ae11d390f3e0f980a686e73df412fc615168a0b145b08b5e814f079405984550d2a1a74346818b014e21542c5975b1f12411c2e8995f0f95029e0f281951e26097c34f868d054a062c4f385bf016600ec30c8617014e0f3c1718aed09be) (q (ReplayFast.packedGroup 6 0x523c9ef87b105fe0af438e99948f5b1f7c18047ab8b8612ec47b93e31196230446b88b70bc214dc3a687630b0222f48f085570c121e140728515027a663a3d2cb0107962fa23a9c3170ed626d2291c5d9118624dc29185a08e93230c49b891c8ab315643d047458896109a39ac103026e611439a41159a6e04523a1c81f2f791d061a283008e7b0d9c39bc13d2b4d120e2528ea90c6e120a39ac55d06c112be2578af68e5f61142ae83008e0b092c4be46f9a50e0cc487d46d98c0a4a1a1f0c5fd0bf649fa12cc25907c205bcb1e425987c202fc12c95c08daf1b4c32688d127b10da607e836902491a9e047810f806a043a350c2b92891185e11d86168d3f19343238cd48d3b1a7453583cd07922c9234ecccf16ae0f1c61446958f1231fa13ec6bb0be6619c13e468d80a2524a344d6030d8e5f3a33ec6af31b9166636b860f09761e3c35d82511e3a35643f589210b32251a32bc0d701ca142a325c9dd32da24f439994de8c8314f4491936a8c5b186c30fc7c51a01186e679861b19fa16042ee96a719ed186e3e48cfa8c33170c9d9447388e62314a5443838c1a195447843658e46300a142c8c50fb622e4b8186090c0e0e0c9f9413f8d5a5982009c365027e0a1415f8863102220d4009895c8c2f59bc51d461590022dda2f9c6bb0f41179e3b4886f0bc614dc9c345b18da24f22162c5b1058a2f3432a8bce8b632f1c5e18bc48b5f096c853401181b613fc00845518e9a5a8a299c5b116420f2458444efb2f606fa26ec18b09b9137e3b78c4689a71b4c68144c398a632ca25cc6b50d7a2d12240c25f1b0d11ce30786d90d110286050981a88e3317c6a681ff1749119e3a98d7888c7134c665445f8c1e094c9be4009801238aa22cc0090df109560048254888700245ea442f8012327a144c009051110a600484ee8593002416444278012374a205c009188110160048b3e813b002404e43ef80121c121eac0091f050d0e004834287a700245f343d180122f221ddc00908e50e1e0048426850f002414342f180120bc21bac00930ed0dce00494a486c30024bd8410b8012042a1acc0092aad0c9e0048386864b0024353430180121d2217ec6bb0d722cd217cd3ab09b10b8e221847485c31d346c742b78dca0f4a151c02b0062130c498429bb4560fba14bc3d511b10606b6481808517002463082f1181d09fe3bf91d884bf31ac8378cb884630bcccef421d8736250a0f9caff064907c62e98e4281830f2406041998dba1e920bfc57f0be505de079853282eb0bf481441738ebe322a0a0c4950e81046e3a6903c821f011c6eb40bd853e3e7a059c71b06c102c63578174814f525433e8a1880d31ef43df40618b8e12e200bc6bb0f6500561178a448013002405984550c2a186400a807300a6015461c80171d965aa476a8abb15c607c41e88ad50b8e412c5194017802a029c00a8c3900e201d400485951e85005600480b308aa02c400a8f7b095a5d6c0048015016611549e380b11ef612b42ca8153002e043a00ac01500d2002430a814100c217040b989e502fd01a600a80b11a6a548c8de8ed50c06585c7d8401580123b2c00a80b1016611542c58d352a4615248de80bd011627842568f9d1f523cfc0268443345e39cc09e811b1ef601a208dc04d016600247e184970076185430c8511099e101470188970fae08dc11a823108ce3d147948ef112ce0872034c0b300123f0c24b8ecb002a1a54346861900d21c4c0bb81f13076046c134827f1c065cfc5788ef9266105de0598497001200ec22a8add1de2116c11894ce823700247a0983b034902f60598009237a3f0c24b803b0c2a186409c815702b2054c7278f451ce603e411b85e706be0d9c10e8f0c816305dc05984550012046c7bc84c70c2a02f4b7980b10d1a186430b872f1c0a1494240819907a21eb4b0093c7032607d44c2887d01ee07cc00a86011f360adc3f941f39d7a02ca0ccc1770c2a002405e819913ca30f4324942b1af506660048d8d0b8627946b741778012046c26380bd2de63b2c7da801502960b8c7ce8009016638143f98711046a3ca208dc615017a046c0a080610b8205cc0bb817f9ad219246b54177823640e40a04173a07241820a0c0091f91046e05e806102360f4405980092de63b2c7da82e31f3a110c026814b002a125c01d84550c3238143888f29046a01b4443845d15ba07d472c832d2e2e3d4208dc0b3001202f4b798ecb1f6a0b8c7ce8443009a052c00a8497007638143888f29046a01b4450888708ba046c2a485890c9211d208dc0bd01660024b798ecb1f6a17ec1718f9d0886125c0268015029600ec70287111e5208d4036888708ba186c0fe970d28c2279439a40bd816200247a18ed481631ee400496f2814f008400f89bb1512192453b40698c2a31e468582c51a21018630a971c8013002403880750b2a00240298c3900e6186403483d103e2518c02a8fa300a20184038806f008a01d4059803b02821eac2e78e1b023501a6004807100ea1654004807500d202f4058800900a2050461c80551f460184029804500e602cc01d869f0d1a1864b9a80a7032a0a940f8811ba7fa0a5a053c00900d2029c3e3811380de01d429840a781620024053806900a2050449f87cb022616bc2f841138012014c61c973500aa3e8c028806100e201bc022807300ea) (ReplayFast.packedGroup 6 0x224632a874f0d9e1d7c18c8ea31122076447c8c0b0bf2334a45fcbad2a1e22f23ffc8bf13e235a46b783bd182a0f649fb8bad118635b43ff93e918c9230e3e488bfa65235c49fb8bad168622fc6b689f1182a61a46b448bf9ae22d0c45f89f1182922fe9fb8bad10e2248497f93f918ca4f5c3e38d72917b1f1c6b68d5b1a3e0ac46b447b98bba4784ac9940484b309646b886ad063e1ee42df879f125223bc6b485b91a3d1ee612c8d712a622eb412986d30d5a1e2405f86c90f7222f212cc0bf0d924d5c2e782591ad232cc6b786ab0f1e54c45d687b90da6094c45c48b58b7e1ab43c48799288e1b2405f88b52a6232cc5d682530da61ee46b788bd9ad222e66fc966d07051ee628b8d1e8eb3191432696091ad50e4e6598393115e35ca1c9cd71182a1d641c98bad2ace504c49697ff0f8e35b21c9c7551ade1d941c787a7122a1e14a8783928eb330543aa83fd175a543c6b78d5b0726347c2ed94750f7233d435d8758916b621c12c48af874e22bc20984c2915f35c44578bad116a22e42e248b59ae222bc5d68c4d1686314c3d783c5079230541cd844106121f2a457cc531ae222bc1e583c9168630541cd8756915f314c6b888b9115e22d43b38d6a917335c43598d68916b35c418f99a310fe5ab2457d9a30ef2085c130999b1ab630543aa882090ff177c68f43d7821200ca06fc0df01ba038c7ac40df87ae037c6d5487d8c0a17e47ec48798932127496c487782a61c8243ac6dd171d0ebe1e3890e86b30c5c1d7421384260d621a4c5c30e9a0d223dfc58b0a5d007e00f87be84c3007c130464b803e192a320c01f0c8116be00f85ae8547007c1514181803e0602242c01f09090f3e00f83ce90e7007c7934869803e3a5a006c01f0019218e00f90ac90b7007c6874831803e626a3e0c01f1ee91eae00f8d168ea7007c75c4721803e2582379c01f194d1b8e00f89228db3007c4ee46a9803e2752346c01f10b519c600f89d28cdf007c4e44619803e271a2ffc01f137d16a600f89ac8b4f007c4d345a3803e26922bac01f1345150600f93fe8a63007c2a04429803e26821f0c01f13250ede00f898e8763007c4c44213803e261a0d8c01f126104a600f93608067007c019408b803e022a089c6010bfe415203ac429064e14ba039ce3324ad01c60388ebb1f6d01c66e8910680df38cc92d405587c21b64941405380a64af430292b680a717ec2d34051a56a338c8d9404fa3221f048c54045ad3a5e7a012c6e30649008e3678fb2804304a4414401f804201cc00f850f10c6008c02287690bba29c45448537004a1bcc3e48a832d4e29da022c02114d100966af8606804701cc3d785a910621a34544402180aa014401099070ae9008600f806f00ea14c43e48113004205742e980730f5e008c0b881b1008a01c40b78a49141600942e18212808b01cc36d802102261f24011815d0ba61ebc0d8887f02de011443484bb141e10042e18c9b1355011603993df12664f0498880250c32284a012c87f00e60ec401283b7271a0934d05894c804b014c18887210af622fc43e402382ba174c0398a5f02e206c40b78ab310fe288425d89b1004a21e483c4021809e01440dd85eb0b52105c209801f00de01d429887c90dda01540118d5307f6174c039850f00a601140288437086a1fdc0108dbd1c8e24dc499893911ca1f643ed85a30cde25145588a5b15a226ac4fb85c3334e405425d8c371502182c35488af09225672337c87300e5168e4ff8a2102022ba22a3d32f0f61084ea09893b10ee23142d1407395321f1c03941139d32007a039c113003d01c6531807110fe265a038c4010b52282a012c4010b522882010d40527be293a00fca890ce21e642a3807100de0114010801f00460094039807504261f2cc7a866f0bda17bc3a9894114aa2aac3d58a9e8ea701c403a85930ea616fc2e18adf0c9a2a9a3a9c74d33be24ac3ed8753153a346c52347538b02351cc8c8a4e842719c42a3887510fe1f1c2e9807100aa013c0288075037605740b8816f0be21d4c109859506791d4e3a680550046354c0b988b50ea6170c43e48b580aa014c0278a2513722814d1e8a6307fa419491484ff245521f650989eb2ff6267a3a9d3072a8621f4509875313d521fe029804f332521f64dc93b3133d21d6209840f0f8e1a32338ca890ce22a42418c171106119c63e4867090d32ad45098401133d19c63e286708d1b21cc54c46718ce2151c54185d314ee195454c88f9126e23bcb3a8a2e8ce3151c3e283f100e2015402880750b9e4d5ca79859533b219c4cf985f08bc30fb4c7245a9881e05bcce845478b52106c2a345a9809e0144521886909761a342f085a915311a36534807100ea165434645a9a75a14dc49993c10b5205740de4873941e04044f44869b25229c2431ca890b0229a21ccc6ab0731213e36d8d089063104cce8482f8da24ee240fc5d728a91406280992a90170684d0081a490030fa47514473896e11ca3f9d26f24d217f48ca47e78b02175429b8cf11e8e20c234fc69f196d05fe0bf925d24be17dc8c647ddace64d5c60e47c18bfa2b6a3dfc0ab135a0c023dec5c310e91ee6b2994c319e1071618b83fd04a61b4ca1b864d27b207fc0ae964b11ce048c3ee994f03891ece3238cd2857b1ae436d87890b8e177ca5389291242228c45692ff265a))) (q (ReplayFast.packedGroup 6 0xc8470b83210d8e58040f683f9032a0c1414f433da1f24734951916302865dbcb414321a652029a176cc2d1839029e05387c505da010437683f90d8e096465f8a270b9a1d2c6c78d7d0caa0c845dc95312d1207645f68d2b0da2334a190c78f0da6094c19e8017064234aa19ec6ab017e585428788b885db1f1405380410d8e1e346108cbf1b1e0cf400b85cf017e54c41768d7d177231c435586d304a654dc45c82e70a1e178219ecd8f00821b1c3c683f9096e14742e08d7d065f1abc32a833d17720becb44955b03b202a446d42ed8f8a0104376832e85d71b4c28e80b10c0e182c17682eb0b0e16149fe433d8da6094c1c142e58e3e1682152c8ef11461abc26c86f501520b9caad40a7867a32ec19e8c1d05ca010436783f90d8e0c5412c85d906ca12dc35785c10a3a148c45188ef09b20dac52e80a905ce0a9412686870e461c7405343658bb20c5402087af0dda0fe400b85cf017e54c41978bb5034262344ec433d867a0b963d782e4867b096419e874f0082195435586cf07f228ac2ec89370e06516447784550c4259d40ec80170b9e514a19ec25900821b3c3d786ed145624dc49a833d11de235cb3a8c1706da005c63385cf065d0cf612c8cb5020224dc3af80410d9e1ebc3768c171876319c3a88315311217645d78253065e16fc2e780a706ca005a0b5c53102d50c8e95b8ce32369086e37c92a680ab01548cd91990bf246720b5c77b080901063e487c50081030e28886db0a8d01061728041018663c46db85d51b4d030e1c485cf008255dc2c582e50b7e4ca424084131b0e0fe429482590be24a9c97192bd1a322b641d4840c80830b941c485bf2652120420985cf018605740b6816b031e01043ab8ec90646174c10d8258864704d4b4c40418c520e741fc843f0081086e99484810826361ccd287570e123b243a38323060a086c4e1833d2a3e15fc2d293e31196181c68c840d909e3492061c2e5071216fc9948481026a104c2e781bf0376174c06182591b16005c69286db28ae1d221c4c3f931461cccc408481065f0fe4363887331461ccc398872b2c0604d420999a507120e7421f835d0dee607c15080bb238a216c23d833d2bfe18f2172c3f90b9a05a44394017802e34041728cf3042a1f1467e8cff08362cc46728cf91a3616fcccc944685cb005c6808ce505ca33fc10a85490b161bb429485170bb633f42e4874d25c604fc2f6825885cb187c00bccfd002e2e5c172840d192e040462a8411065e666c3bc8cf90c5233cc1cd875f042a1d5c30d8b2d19fe0f2c2a5432f85ca33f400b8b97081a325c0808c550c5233cc10a821719f219344928ce485cb33f45ff87510ebe005c5cb82150d9e0b9412c832f0a3e33e4307864d27ee325c6729a190976179449b86bf19322cb41c58756865f08543678cf30c3665542f18cff12661ab43ec97fd2ffe0f149fa8c9685cb005c5cb8cfd042a501c0b88c970202339462a864b19e6186c9d68cff12661ab4cbf4017802e085467e865519ed005e10a86cf05ca0cbc64b8401082a0fac1f38cff002e2cb220ac2e5082a315418c832f192e100410a86ed19fa1d7cb6c893519ee61bc44a4415865e325c0808cfc865f27c4172c21517fe0b9462a886119f90b9667e821517fe10541728c970dda1d7cb6c875110320f7449b832f28b233dcc37862085cb0854c038b2d0d620ba4172875f19f910562018401082a315210accfb0f9233fc67e874d042a33e43b08cfb0f8e340436a842919e617242ee87b9280a19443298935126624e446b87d90fb611142df8873078a0fb42f98b2c888b1d345148a2d0a8e18240728c808853085467c86d519fe1d343b0842904b2511c2ec8a2b2a864c1c499815d0fb21e6ca9a8b2d266e325c2228b94885308542f58185192e040462a831b82e224f210accfb042a33f42618d010ebe10a45ff851f172e14849fc8d43192e243c1e4831a8a4333f428f8c550202325c0b7840f07b21eacb1e847d1aa5147e1308c5502024fdc64b44c3966210a62148cfd0c3633fc679876317fe1d442e496af04b2130c596851f18aa040499c8c968a3f601cc448c970c462e5a261c7510d760f344388821124e1b7446b8b9723c233c4322960918a9085667d821506371f2467f421599fa085418d84298f8e340218dc445192e1ddc055831b08523482222c1010c52315210accfd0f8e3404222879531e6325c0808c550ef231a420985450a86666c67b8217042a1acc5cb80330b8a31341e28b2d061216bc05a9982888b33cc67e874d04b233dc359966119c910569fc8c9687272c5c0808b48863f04d4c74425983be0fa412c87ff196622bc6b9839318ca1f1c6b68d6f03be032420a843b117a17bc6fd425987e2077e0ef8d71086635cc12c8c650f8e35b43ff8cb31ade0c7c2228b43079617cc49488ef1a3e1ab441787591dd111166b784331ae61f1c6b681df1ae222d445e8b311a3e346c6b54259886635cc0ef8d710f8e35bc18f8d6d117e1ab43ff8cb3062e0ff4369855907962d0c12c88b519ea677c28e892911de1bc432a8d688867077c3ff88af1965077e3e28d730f9235b46b78d690caa1aac3a787ff19661e3c53784c30ebe224460a831510fe24dc49a945911de235c21996650c4259d44b19697088a077c290851f0b0e37da43fc87f11f11d663ac82e91759) (q (ReplayFast.packedGroup 6 0xa1c14d837d06f63764398838307a20c8478a82871d5e038c167844b1ea50e0e1908f15050e0de479881391ec20d7c03386110c1e15242b58f57009a123c23a889f112e21ac9a9832d26f638f40078eae864304d414383791e620df41bd835f1bb2184c306832105370c0420287df26f63b7c71e83330536079a190c37d06f63764398810d07060c841e8cf57094a1fb21c1c3831eb60e260728eae8707034c09684ae864304e47b0848f009a0a1c1bc8f3100ce3764309860d059e3d4c1e8883b1dbe4dec01c8e3d0fc20ccc72542cf82723d84247804d00ce1844306803b00da221c22e428786f23cc46ec8321045e08cc0868edf1e2a0734167813526b60a1c346845086db168c1b2cf5b0c0a3aba1a3cf312f9a3dc219fc5651eae013403382a509225f9219ec0e501c63d6c78a823b0e410c866ec8229045e3bf476f837b06fa1eb217ac43f1e290a9eaf28e88854b184430785490aca3d5c2488474827304d42c540678c26183c0338eaf0286052409e8e3d1e62399409c835f06f24dec77e95d9054904e6757813d1cca050c71e81491e62052c7b081391bb21cd2152c6130c1a0cb41a581e71dbd0a862658f86852f05e4b2e8970843b177c2e385470e2a51d20c0cc692c124bd418f844f2f9505f60be818084331e3425d85b083d70464020816682d71b441c141138226425430190568047176428e8022823301041de811902d61aac30687ff0d9e1e2c53d80170b82147425b852311ea228c47784d906d659d41368655169105ae3ff8119008205ac53d801682d70ef436783db0b8212dc29188ef1af22d141b58c9b05d205749f58bae82330ef43ff804107b6046400b87c91b0e2d1c3af93f50d7a12dc2ec97bf17661ec467689330e464f04d0a4119877a1ffc2ec804107b668443e487331aee361c5a394eb0c1a1d7c35b97bf17661ec4127893710663492088c7510e9e305a03cc7c5197a1f1c08880792a1e330a03cc5c70a3a01e4cad81110e5233143b8890680f30444a878cc1198a328ca9093a500f1044665d87c70832131c56c87630d721604a9085c7017215444958ca90c9a1f6c65b99250c0d02e63a685810bb651d2058c5c30f3501e62e1874d114e346c6898ee8808702e42ba404186424d5c020807906320e6ccd2862c80830fe402083210d8e58043e28043031652ec2df996902320104367878b0d5e01e436383f906425804021819504ae16fccb4879104b212dc28e94d30a4623bc37a82e70d1202d4126952702d6357203cc6c707f20c84b008043032a54bc1909357002e0c8403c80410d9e010c08e83f90d8e58040ca80b10aea0b9c0c594bb0b7e65a4150836b08c623bc25b8522816302c403cc3210f8a4d5c68080410a3a0c8436396010086062ca5d87c50b7e65a41fc8079022102c6021832101620d1c36383f92c02062ca5d87c50b7e65a49ab80ab00821e440f5853f06021d743bb80170d5e0a8410c8b8108c60b9c25b86890a4635d41268c9c84331abc28e82a10046176423140b18d8e0fe419096010086065414f80b10e8e0a5a058c6c706425804021819526ae010437683f904ae1e4408f829f054a14a403d83731c221f1447182e7023a0a9c2d7824d31920d9410c818b297665a4196836107c210dca2d8dc7067a114c23b8479094a087455f861b05ea25cc1cc80b108c50cf636383212c02010c0ca83f9053e1e4403d8257023e0a941b9836504324d5c02086ed0a52632408e82a70b5e0f84a2d8dc7086e0c1c1b08e110f8a238c173818b297665a419684552f92150432182f5192205ccc598b8119d2044462d8023080610043578c4485eb1bb429482f517da339cb2b8ce885eb4ae48ff92b324e200e445d42a5887e59aa12bc25731710a5e21f8354843b005c65f86af0f1e0a5c10e8c70852f36c46d18dc108e62f2a10ec2590f1e1abc25b8d8517721b34323845e83d70c8436396010086062ca5d85bf32d24d5c02083f90c3607ac28e86cf04b212dca698523196229d41528baa83d7186c367825913ea3572021c32126ae005c19083f900860a5c10e81eb05ea0cbe6338cb5020235e217ac04103d60c841fc86c72c0216fccb482a18c1a1b3c357851d04b212dc29188a311de1a1cc27836b049a56020f5c04106420fe402182970d8e58043e285bf32d20466088851d00f3096465f8d8f0f1a12dc19740438642010c0ec81eb067e01e408c82a100820e2c3e286c7064202ac1fc8791022210fc05a853106021d744158d8e85431b1c19096010b7e65a4055804107f21e4421f80b50a620c043bb8259187612dcb3a88ef0a4502d60158027016a15d208cc32126ae005a088c7c51af901e6190858b0f8a65a49ab832d00821bb41fc82690f3214a455f85f100f243dc95092e3028e5dbc08c40798dda2fb428e861a80870c841fc835b063a0c643a3873b00f20d94363960126ae010437687992d1210fc1d18219303e0a7c15096070176063c2d782f5008618b408887530e0a114a088c51d065a09a431f8c3b0679010e19083f906b61d1c36380410dda58043e2843f2c0e01e415085af07460d9414f80bb0116516c24482f5031e02d4c0f8319063a5a2410c843500861cec9ab879913b611dc9b185790cce06d46e3811117da147428b8c191599044669f832d04d22bac81f833d058a04447878b6e86cb) (ReplayFast.packedGroup 6 0x6c70c80ed0fed006e0ab85a31e2a12c40008e6500361bcc57b8f3101b23bf200dc6130c1e03c46f8801b1dfa0ad430a8202803703c46f880011cca019c31b97d5094600c42a497d71d520d7c15590050255003e449888b111a20f43fc88251d5e003c244806b00ca1254249849709163d847ad8f711eae006c78a99731c7a01b407680f11c3237c45bb82ab056a3bf4bea80311d5101b60008e650c26183c0ab86f315ee3cc4c698efc8037003c24b8f7109265b747ad400f9d5e222c40880011cca003c7b0806d1c7a055c06280e301ca0cf400d8f151eb63bf474483cf0e7a3cc2062ceaf111a20940008a611cc901b6443880f0002399403395f6807b08cc11a8346801f3abc443880f000239940078e3d01f2617200dc0dd030e37c2007c03b1116221c757800f1d123abc0c586011ecd003e40880011cca012403386130c223f6c07e854d0a92153c09287cd1ed63d5c1af808d012e024470c8df101d203440dc8f4f06d23bf416693451e2a3dc4071823500d900060008f530076184c3088eaf003638f40078f6b036a06ac70c8e89008e035c04b80fb0f9a3faa007c00f1d5e17f42fd8f5b1ec212b439f400f803638f475780011ea604e4308860f0c1a1524099812f007a3dac2fe85fb1eb63d84b6a8f57009a122c1718899112e223422d84c705ae612478a8f71046a003a01ec01b1c7a00047a980670c1a06ac2b68e891eae03ec08a401b9d5e00047a981391bb2183c0818c730a92006c7b58563036a06dc0d58fe70ad215b47b08e191e9e3a247ab849501ae025c17188890ffa5e1448097ab05563c5477e937b06c2185a00dc13918e615240a781031d5e00047a9803b00ce376430785fd0bf617dc7ad8f611ece12b4b6a98450aba3d5c1b0937b30920654026848b05c63cc42138df1112e03cc73080dd0fad000600d8f6100020d9200dc0011eb604e4757801b1d12031471e8c730ac603ba00dc0011eb600f478a81390c2206ac08481a91eba069c7b596d51e9e152470c8f5705725784401801a818b00dc75784a902a600f478a80011eb6039c03380c5000a025c0488e191be2382c11193fd091a144c7ab40c59d5e00047ad80c51c3206d4077c5fd1ed503160008f5b007a3c5403385fd0d423dac0db8f4e800300047b081532705000625380ef000200dc01a8e3d1be2053c078808a800300047b8849d007a3c5411a8eaf040a0312000ceaf007a3c5409c8dd902ee000477e81d31eae079c1028233045a3cc476f81cd119228041dd41e79bb2183c01b803914f2079c71e8edf0c6a00c43a29704840b0134071813900ce184430793750fae20a444b84750a9231cccb98e3c83cf00d45ce8df083a7111c318962d03a50006113800082ef05dc75741d3afae18dc0e99857064903be01e8f151d5e0204042822301de3dc42578efd000205de24780c59eae111caf180c481df088c0718067093a000477e823d1e620b3c44d97a88003038c03380011c3206d4062c5fb1ed5000602586130c1e0ad4101883510721f5c3fe8001018900f675780ef007a3cc409c820518e638f40bb8f6110ee3d7411182411d12079c76f417782ee03ba102c0ef007a3cc425380f31ec205de3008f6709c605da079c0f302a621dc2d18e49044609047b88efd040a3b7a01ec247007903be7578f5b01de18147b04209a9ae3d5a077ceaf087e3cc47ad8153095208247b882491eaa150470c80ef1be2164430885490ac615947b58f571b6a200caf0420982a6039409c80670c26184411b849b04123b7c120808b161a03bc70c8df1008e00d4b17808f067e1f3407b8136841308dc09c8039067e3d746398e891c7a079e14981e6840b00e4307860d054a0cfc21c889e827304e47b082871dfa08a40a882050456089c7b8836d1e2908161128e3d006e08247a98229050e3bf402581391ec20d7c03386130c1e081441e824504860a6c78a803d1eb612641c487e2807b129c079803c853708a4122824306be184c30782871dfa081441a8823044a38f401b82091ea6012c09c8f6100ce610c7ad84a7007a3abc07899791be109161af86130c1e0a1c77e8205106e20b41048f530452054409c8f610c1a3b7c7388269048a126424e8f5b1ee2168c1258f150d2e09c46f8424586be184c30782871dfa081441b882d0c1a3b7c7388229044a20fc476883d1c7a00dc1048f5302a2012c03387e301a61d4c7b8865d05de0bd2112c229050e3bf41af86130c1e1834081937b2c4e0cb476f82252bb5082611482871dfa082471e8103072e0894b138ede841304e47b0849504520ddc7a782871dfa0d7c03386130c1e0a6c4498887107a203c10482bf1c32069c1534229850e3bf409c8f6106be184c3078f310452081441b888d048a0e0c7a942459e620a1c77e822906be184c3078205106e20b41228e3d03ce3b7c4a181391ec220fc47682cf1ee212acb82803108c9079e309860d0666079a122c1391ec23cc41af86130c1e0a1c77e8229040a20fc47682cf1ee237641cb8f5326f612ac41d8745048a5f6a1cbc35f0c26183c1438efd040a20dc44681391ec20e0e308860d0643125422e42cf8c1e18343bf8237093a197a143c3791e6204e47b0835f00ce183c30682871ee21dfc11b849d0cbe23b4436839685371844306845c850f0de4798837d06f60d7c6ec86130c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1043af811901de00043d78c1b168e35dc1ee84131766074c00b9a110b9e1ccc439857b334a0c7c0fc838b299635fa0e9c75f07ba2ecc35b8315096e53140838d610daa09846bf4119814e01042ec803b023213ac49b94590d9e03bc0e98faf0caa2554adc828f0c41024e049825881f700ec020875f27e224dca2c8cb5007613145904023844a03ec31493570082186c357822500760fac049839b0ebe104c22082e70046096207dc22501264d5c3e480410f22096400b85c1096e18a46b094d30daa5efc07d8d7e844b01dc01d80410f5e1f2412f822518ce040465a4225822a08265b98ca0840b20bc2118b9e83d72b2c5c48403189105ae0808c66820f094418a860d0ea21d7c3c58f1d0fd623d42cd93a880831f243e28d8b00821f1408383bd0076147465f8b4d1afa1e3c1288d2b0d5e12d40b540f991ae03e20e9cb45078e305a08cccb918360f1c5a3410781261f1430f935703d5024e3e28208807700ec2db803b0f8a081201dc2591a4e1f246c383f1012601041f286cf007604643e285171692005c65d85cf26ae0ffc2008c1d01de31b45da8d7903c2334c43982611875024e3e48d8707ca1b3c01d87c52b561abc28e84b70b82148c45188ef309e59d41b58235020e024c157826d2d1d041e2e084b70a461b3ca938d7880771f146c781190f92361c3e2803b020e08bc5578aad1a0a01049ab8b55183a36bc4978224820f01043e48d870bb25b4c5a48933262232ec3ee801680771f246c386cf0d5e147412185d9140e074c25b88b10b82041c46288a50076125ca69852309b21684303958711de02a439180dd02960dac34382e7046a09341368589264a25e2121c3f10865089611296d28483162c8579156845f046466641e9863a07a2116c1011631078e0f1936a845714c42b94229999e175c65642279896176462842259b72355a104c5b7040b17341f8887280c3018415e42038a1e1c3c2fe85f9216d07ee49b88ad0f39079e1d183a10115075e1238a0c83a712dc2e0851d321e148a0dbc927126a538a0c0c6ed05a505de30e866282a747ec8f8833524d9051e0b781a0827b062c0064117b22a469a062d29d0efe4a8a009c013031610dc195858a80271c1c3e386fd086e10fc21e87c902ae0ec4258830b0e420c344f083030612162ccfe832b02d205740c398cd02da05bc279832d0c52185c0eb944712ca004c00c850100a20c946958b631bd632442598c9b0806100406240139dce511c2bf85d3345e01c40098d93022e144400b41179a56409c08b8c5c82733f946c8405180a20c8c2fa85f7235d00963c9802482571b042604013a56a425c9409235002644d2038c0711d8a180c024405380a646c4c5a91b48227044c69c85d51a61044e2ed85d71b2901f6089807c812f025c0a59448824f249c46b892b0baa1d8c2c08cf10509045ea0289390fb6182430387670f0e1d3449a893311ae1f64a908a1a822b13949d185b882130e4c590410597222f7207ec78f0e31036614880d8818b1b6c06240fb8632060207cc74f266902d61f980b481e7051c08b40f1891e21e2077c11114b9036e02587b681b35ce427a40c58daa30ba001c0470005027e3cb83d481230dcc0dd406d81221e6403683cd07922c52048cb1b189e0f1c5f440778d520462036c7a517bd012673f804880d702fc14f84db1682129c1f04067b4621f2a032c2fb2be65a2200dc13d003501269178e7f225a0d9c93a4011891a004201ec0e316f5006e07e804901ca58fa007c1590b2500060008e6500ca38f407c800f1ec2006c03b8813000239940328e3d100e5fe2007c065012200f470c80c5001e3d4c6f39040807b184430980011cca019471e80f9013e01240628df1011e1f3c40987fb0f9a01ac7ab809100ce01b4486975716ee1524236835f05560d3c0fd8efd2cde3b7c01e822f1e2a0f3c798406d800239940328e3d01f2027c02480c51be2023c06a806c80d7003c7a9844701225edc7b5981500d63d9a062c00f1ea62fac048406b8bee3aba032c06502ae654404840658122003c7a980011cca3d8400d80c51ece60547ab848f00d62284757881b1fb6019206bc105034103163008eae813f003c7a98091006e38f401a8df1013e3d8407884e70c1e29e425380011cca60642348a0930623d5c0948cdd1ee2153c798877f1541027e07884a702ae11a404540919eb63abc0488037006a38f46f88195013d02467ad8eaf01de03140d78090818b02447ad80011cca386406b8e3d01f203140478df1031e3d9c75786031eb5035e7578f5b0316027e3018f6681233abc7448f5b01b202446f880d7100e180c7578f67032a027c71e40d98002399407e80490c2618443e780d7904a3abc0008e651eb6039453040c581b6003c7a980011cca012403386130c221f3c036881309fe049c71b8f5680db184c30894ac8037003c7a9800100363992035c6110c1e153c23a401b8a92153c104400f80363d843068611001e0c8200dc06b1eb612b400d94c11e61006e00d8e3d001e000473286110c1a11741ef8e8d2bbe125c7ab835f06ce15247b893451df901ae308860d001e387200dc00f0c2218340ab801b1ee2125c22d995100d501960c58e888037006c42a8f5a80371834308800f0036019422d406b9eb6019626784cd1be206547b3401b80d6124c2458f5b1eae) (q (ReplayFast.packedGroup 6 0x612405e408f9fc6205421a808e82ff06bc4f6817e84d7062c7f19185069645a413c9187228654f41d48b20811f461c826808f05fe02b41fe826b0fe9136e1e59044899b231c49680b089972a3c6f0449d895239da238c5c304b110962e193c10fb265d440f4407a6f6066c276819e8777066c274819e818f03940e388252866023c06385112fe10ece9ca8398875711a4080806c86d70254239435984f216ea161c5970baa257ca878ca282ef125c0bb42c1824e55ea021c6c929e2010c019429d8e2e54b210cd3e30976207c2eb85a50e460eac10c42978a1a529a121c7a712660f24ad4940f076508862ec85dd077507fea7a8d7883c305e45a441dd881e05bccc4814682f30024070c6ed087102561e683c707b500265da80950eea106c1348009078a227460e83c7079a0882004c24f0da60ba404a841b0d6203843128009183a05e40f081dd05c63bfc4948843109223bc61f89710dea0dac3228e5b319e23a40fc94332fe20b0a0bcc41b012a03840048c1d05d21ac40bc8843108a24a44828871105e0f7a004d6210f260e6c0048d630eea600409196210f260e6c0048c6903fe076440041ff8a6a58842e982e90d620a5c0bc864510822114ad688b7120a11ac4178abd0aa9038607081ff05d202543588c1d04423bfc49488ef105e4fe46554221a7f20f6a0ffc0e1183a0b8c17486b12ffe24a4477882f1a4d038604a87750836666c3748800812b2ed404a80e103fe090c174822118d9090e12782e90d621b9c63683fd053a0d620ffc09507960b8a070c095176a106c3b987710b1603841e283c7079630741b6837716ba0ff40ff81fd245903863b88095074e2ed412782e904d21ac4376849d01c208861608d8081c31dcc6b187710e72321c62f878f0bb6101c4798c7b28e2315a04ac4cb01c20f64212809481c3132c655409587b202544f88c1c812b106cb64858b1ac62ed412786d305d21ac41ef878910e21d541e69869125209f4000884311de00e40ee824311ea30fc4b886f5012a0384057849b0fe2226c72d86250442296423887e50b06488a265cbb505d21ac441788fd0fb232ec4f88c1d10e20b8a262c3d9084912c69e087d901610a1e1e5859881e31df414380f125c9116634986910d1e582422c964088fb1e540b8844103ee070418184798dfa0dca05dc0bb340d0d3e23e8cdc82b312c40ac808a867f0cfc1a782ef062e319a1a7caef0e36334c2628479062e106219fc33f062e0d3a262caef0f65130e82890830c0a4212255c7950bd6110a164d15b22b218148a242898dfa1c1c14441398dfa1c1c1644023804604e2114c0230451019e011806680db008c03644a780461a72252c02316e9128e0118fe48517008c145415f8046057a24ec023163912660118b828927008c5c341fd804607f2246c02314cd122e0118aa8820b008c082447b8046253a23cc0230ac111de0118f8a88eb008c781447380462c9a236c023160d11a6011944a86e3008c1b84463804667ba22fc023288d116e01195b288a3008ca4b444b804634f2223c0231b75111601191b88873008c3e5443380462b4a214c023135d109e01189fc8847008c4fc44198046322220ac023189d10460118c7c881b008c63a440580462f021fcc02317a10fc60118cac87d7008c6e243e580462da21efc0231aa90f6e0118cde87ab008c66343d180462fe21e7c023143d0ef60118cce8777008c6cc4399804636421cbc023176d0e260118b848707008c6304377804637321b6c023191d0da60118bd886cb008c6a7435d80462e9a1a7c02319190d1e0118d50867f008c66d433d8046310a191c02318490c8601185d0863f008c677431d80462bf218cc02316a10bee0118b2885eb008c64142ef8046335a171c0231b190b5e0118c6e85a7008c6bd42cf8046362215cc0231b050ad60118d64855f008c60f42ad80462d2a153c02319790a960118d288537008c3ad42938bf648ca148ca9503850a3e8d08605251d0a1e24d849d17190a1665785db1991046e7cc94bf0881035604780d50fde02b2031c023183a018c610811b183e0a14a878b710f8e4d3c6048c1b048e3052142cc130046307460f80631842302408d80b9002e650460a813f0f8e306a031cc1d00c62f820a9c1531f8d09b625d953f12522484c388694848f170ccef892911de22b435685d70a2e4e0497b8723106501ce1238d3b0baa34ca027c04f007617ec03942058a2e142c28282052fe5097e2f1822c849b06ac2974249aad2319a123c5db0bae365a122d9990f7d087628886db0439090e1278843146a30fa117c2f710ae1982116c3ff2d724c4c46742258f164bfca8b87e883a7483c19990fa831308b45924117822e465209ec1bf03824dec156407780ee18142fe909c823330d48cc407980f22e2a022c6ad0089045608a934307360d7208ac66503ce0d7206ec0e501ba40c207dd0b9069645ca049c1030125029e055874081271cbc6394077a13217ec84a406f8c0a17f437792ee8083062409e403b80de4642011c07707e2008c01d8bf100761f2465c803b0046029c02080930bb203ea01dc03b0082024c01180a70f9217641128119000203bc0e98115182e104c1cc411589d624cc9888935126e1b3c3af878b062a50ec1178b45022a2cda117c251260a0ed20e9c023044a024c3e480a70076) (ReplayFast.packedGroup 6 0xec00582ab00b601741c683e900ae00140038c73065a017c2b8856b09ce0054067857f020601d401d81b30016069c079826f2406452c1d4840681e7005402b810309ce06cc7b783610159017e2738015019e00142bf8057000e040c639807500760aac02c805b00be0134903835104e209bc8168193253101d69a181cd0eee270c115400789ce015c0d98015000a033c02680071ca643cc03a80ab01f64d0c0e6863b0216270c01980f3089e0d0c05640fb865a00ec00a82ab00b2016c02f90c506a209bc1f490e280eb001c729857f0076139c00a800b05b20b54155805b00ba0e3413496cb0f7601d427240f380ae08f40a889ef005e0434243863b003e0e92003c007001502b61668440800f001c02c805b2f8100ee2738057036600541668005001603340d38059009a49547969153055200ec079856b0ae2110405680a726f503ce63980ad9e0e434201dc1511302128401d400b80ae001402691c3055247442738015059a464406682ab0016001c02c805f00ba02b411e815113021c1424f84a123b246ec7ec82f710a22024447963308ba0cb430e80f301f502b602b8005009a470c15491d109ce00541669191055606cc0d3805900be01748ce80ad010e021414a934b268a18948ec877f045e001402b919d015a021402691c309ce021c0d981a7052a4d2c00a82d51da611fc226935d268a053c16682d905561bb47ec82df064e1b249ad834a815b015c002804d23860aa48e884e7002a0b348c880cd0556016402f805d015a12bc25091d901161dfc11c828d22e646ec09686ed1c4504b602c805d025902b68c882ab015a083411f82390c6647647ec917323761dfc096c2f710ae05da056d19112fa127c8ec8fd923761dfc17b8851113619840bb8625268645ca002c015019a139c16682ab00ae016402d804d06be0de409681350416085c00291c323224674697897d307e47448ec8fd90159001602b84e7002a0b341bc98c5041604b406682ab000a34bc4be835f00b2016c02e81c71052214c098924524be12ac932413180b2017407082f6800b001402b81b309ce00541668379042204c41af82d90556069c0268fa122be4ac492a84e504264d6c203845303262b1a002c05709ce0054166837906be0aac02c805b00ba0134002902d24fa49540e3838d104e09a41388867240e3e4c1ca400580ae069c0d98015019a0d7c2738379025a082c1668163042e04d415594d71a5e25f4c1f820122aa001480b420186be016402e8201000a459c25591648403016402d9035206240ec80786ef015b1dfca224005800a016402d804b009a4dbc4118825103a220ca19816508120b4405699430d7a134452693c50865058e02b805900ba013495892771a5e25f477b92bd0efe4b0a00ac057002a069c0d997390402139c72b96212cde001402c805b038e2094a1981631fbe45748a580ad06fe09c4131888122a5058e02c805b038e2094a198823103a001c0028163074e0dfc810920306b2295c948843d24a50056100973900ae069c273805b009a04d400a97910dd25e248af902d240e49549b7937114ad005602b8135025a139c1bc835f04025ce40d981a700b2016c02e804d041e0054958915d204249dca6b848326de3bdc95792c3104a1dfca1992bd0fa627b495b401589ce083c02b837d06f20d7c10081b3034e013400a915f080e2b1c1f683e907024dec229401580ae06cc09a84e7090618e413b8015010603b423f844f2c4210e402b837d06f61c4c347829b0601005602b813509ce0de40d9827708820fb4241820f025a0d7c0d38d2f01161284297935b032e005213bc1b32c4204b41bc80eb1c92128421e8019059607dc21c4201ae72015c0d384e700b201348e191491fe2080411d80eb147a29040688d2f23b24674015802923a222041af812d026a60f424f97d110ca46ec8e59433099e5f12100c05709ce01348e181b3236a5ce47f881a723220804455966f2c4245cc1bf82712656252c4c18403162d080602b919109ce01348e181b3236a5ce47f88ecf00b2016c02f805d06f204d4220919d29ae5e441e283ed237658841ec83cf08522e2c4ce8995136e252c9d687690db609dc49b96ad2ffa66dc3aa8200879f46441e7898304e24d6c8b943cfa3220aec20083cf12ae09dcbfe8a1c89cf012c02b81b3246245fc0d3914d080e0ea4912804b00ae001c02c805b1d025f0486544e580b60174afc8269071900560038059002a2d9485587252291005602a84e5002a483c8b986052415139602c805d217243ec87f84ab8efe3bda229d15f24fa43cc00a9206880f016402d874326d90dfe4c5837f13be1004501437f9316100c1fe8a228697016402d805f1fe24644a458f2322e50c8e207816f07b20efc13286a50f5662043a3873b0e661f1c4f8932927ee0c7c0e081bb064615b43388453080e0c82191c5f1095631cc2e58441317a066a18fc95901a10c46582879e83331d7c1ee88750332100424989350e4e0c446cd88b7273207e4191837f0b0264c218cc77b15e90bfe28e8517063d02c60588258853f00d443d4295825e06fa13cc769136909ae18c8b2307922c2a0bfc3d506320f1c19140bd92064204950929909fe2e8a047c08f06960a7c21a826a811f46141a5829f1fc645a413c832d02aa0e841cd8b170342023c0bf8295069a))) (q (ReplayFast.packedGroup 6 0x87c7668ddd0faa34b494d40478e22000c0158027087a16fc3608303087e1bf438680491eca469c94e92a924d60dcc072849b046e052402f907f038e0654270809d008e20a426b937480931c4421f86fd0e1a01640188025000600ac18480490c5214ca02cc0030056009c3608303086e3e0493991b125664afc1b9814901ca126c11b9085038e011c02e882926ea065427684e1013a5682024c70d087e00c401280030056009c21e85cb0b7e0c241818c91151a00ec3a683cd2a6a132c03189210c2e4bfcc5f817317425002018c025000600ac01385cb06120c0c2c585f1157e00c48e88fbb004e000c3608303086e10fc38886fd00aa4b8c1b98149038201dc0c780c7206900c655b86ff215e3134b084025800600ac01385cb0b7e009422587c70731009618480250f8e0a9c15283990946096415699e9078e0ad431482ae804b00940fe87c7006100963e3843d004a00c61538309060610dc173843f0732128c17182ad072e18a4128819880574fe419140258b1617c49534003887a000c3e388728007009ccfb802b06120c0c185830d086e1f1c018800300920ec2001c437004e00c421f870d2d7e1f1c01299f700560c0c185848933fa0c6410f805b02ba068402c937b033a2e4c8458adf0a5e32441d481b50ad215bc5c58cb700fa007c15f86531d4a000c77d405b861610dc1818027006210fccfe8319043e5afc3e3802533ee00ac184805b26f601c40c3819d1726422c297803b036a15a42b78b8b00fa007c15f8e8280e313cc12681a080b70c2c21b8303004e00c421f99fd0632087c38696bf0f8e00ac184807100b2061c2798b9321162b7c6338c910076338202cca8b034100c60138437004a67dc015830905ce0694054803100ea0ec4097843f0f8e5afc0f980630046016c0ec96cb00e2016203ac4370f8e0c24181830b05ce67f4292843f0632018c10f805b03b2008c02c80710122158c03a409180a22a3464883cd071e1fca02ccb1700da09ec4384031887e1f02012c02733ee00ac360830906060c2c18684370062237425e826707620094439812f0092069404880590746563c1a940598612611c02c40918ef6216c12e92fb066d016621b8063087e016a024c12f0252055c08f96bf01f601d2015c0270d820c0c21b879707b2642c0b783bf033e1a6c9bd8090804f0c2421b843d004e4fe4191814702fa00acc5e4027887a0c24186804901ba009c4cd819b064216b43ca8288804f03740248711087a0c2418680270bd60c8422f81a101261bf40674027804e037402c87af087a10dc085887318e604e4148402781ba174c024871100b21ebc21e8309060610dc01380130376048c0a7937b026a0ec41cd810b10e6626424486fd0e1a1c1c3ca85bf0b5616b40ca8325058e371c05686dd014e130c02e961103fa03cc2c7405da3624acc80f805d24e5029e20080a6815b1bfc056810317321b6c2a384ff0ab5040e6b18cf30aa62e6a053cdc717162adc05380ac804f037421e830906060c3421b8093036a0c841c8879501a2009c090815503ee11e206ec049087a0c24181830d086e07040df95f90342066c2778321029e040c098812d026d012638880590f5e10f41848303061a10dc7c6817102da0c8422f810b1382152421f86fd0e0e043406e80510a5e1764009880b034e18a430b8b7f0092089a086c7af02160c84181830b086e06bc0d58013172607ac07dc77b334a39f433c8747069d033e00987070219016602c83030f8e2ee202cc303061a10dc06785d301f60164098c1712002070202cc4370ba610f41848171038206fcafc805909de04b61cd847c81f7033c2e9843d0f8e03ec085c32110e503ee3e3843d06120c0c18684370642270421f87110dfa1c1ccfc80190a5e0e1c00998ab034218a40d3861700e231c2067c0cf0a921f1c21f87110dfa1c1c07d8321087a0c244e0847b061a037404980132116042c0d0810d85320e1a085c309060610dc0b781ab08d20e4430b83b300e2314206ec43d06122704186843700324754960928b0a5e0e1c06e81d5002606840d3913c81f710fc21e84370bd611f2049c43d061257e404940cf8f8e033a079d61103fa0f2c55b40cf8b1610f41848303061a10dc43990af06421e5421f87110dfa1c34383838706e605c423e8291033616ac2d6814f26f60c941d882c70912371c05680a724e646c495992bf203e08dc0a486a6815b41ec7e79057213e08dc9b2829e814f0afc7ff917d2466017490d4075a1162e4c036810500ea2a3204ac33d09260f42049c1af034101d61e68a5080bf49ac80c907f00bb0524063405bad7e0f04776860302a500ee08283cb1519005601d801480b331cc0cd4057881e104c036403b812a307200ac4731839002e10c8920800f05240a691d0800b139c02b8059009a069c0d98015000a002c003803b065a02ac02d8c7300be0aa42b585711f760c04053805c80bf005402b8005009a01640d3800b09ce06cc003803b065a016c0558fa125b6024c1a2805d868202b202dc05b0552457c42390f280b7459442390fa8077001c01d84e700ae06cc00a800500160aac0d3805900b601740e3838d04d25b2c02f80750552459490790fb108e0cd440b92a708764a1a03ac04d22be4ac48799207080e205c563843b24f9017e9bd8056800f015c003937b002a) (q (ReplayFast.packedGroup 6 0x1dccaa38bb311be504c4969521328a085202cc5e911fd011e02382590bd631ac025c13508264e2a023c04704b1012636d858e808f361c02382cf0e9a10e41679941002e55dca3a8d24808f0b3c2e9993f002e358405c8d2480771e243ec829d121100be0db8789044a50ec490829c804f104c98c40258642057c9734021aa1e17bc09a99171e9665340508081002210ec750401f8bde002a008c01f0ee61f0c3758001180a004495099cd0042652c0418594804341f4a278503252d00463b987c30dd6301400f80012c42673408d8027322e513c010843f267e1fcc6ee8ecd004a0042010c001180a009c0108440804f1dcc3e186eb1a6a652a010c01f0a2e30143b987c30dd65884c8b944f2a3202f42fe81f0803f3014b1087730f861bac08d8001339a007c21f96990fe6069cb688135267e37747668021004a4a3c83e8a7d16f24882012cc051e0a03942fe818b2706438c9568e5d1e1d00868d691a322ee36a4706401f980a588408d857f000211041c5801f004246ac79d85f51b0e352c1a387610e9a2c42010cf0501ca17f40c58fd321c64ab49268a53046a126c787401f8ee61f0c375800b339a3014b10811b0002492495191a52542038c11a85f7253e062c9c190dd1d5a4a4c0a18497003e294c787401f846a038c0f0864d149a4ff2008c1f12355002e000800b01361dcc3e186eb0d321a6c013952300225b249af84212fb21104ce680208023009c69a99b9005e09140058001030e548c3b98e07004a026c3e186eb0d321e4cce699170b2a516c254801f315e5f64031845f053600440a9402f8002063c00540278002002c3b98e07004a64740e5818f0a5d00960e1818f017e157416d400b801605b4000400b8f26588400087730f861bac79b843f001500862988305060e0f844f0945b07ae15f2009c70f040643d42fd90b480173cdc03d8307060a67341f0994d02460c6437481d905ce1b2c34c868b05360044442849d0b7e062c010800b09f6301402a801308c205f43e0802f00c60cc4101400b8a1e4d24b4d936329fe00bc00583c30075008679b8307110a16fc34c868b339a0f8424e994d02460c1418c807b0dd2076417386cb1b0e004c28793492d364d8ca7f82cf1aee002c306802680271b2c27d8c050c661184b4d817d004a002a008d94d0a5200442978131064100462ae945b003e39b2004c35501322b9c2fd808f1f96370a000d62100261ea4345950f0f8e0704a3c9739037e00840d0832101b216fc099812f024204d43b9812300221e4c000804708820d8429a80491b0e00245a44049ac42077c01d874d181a24a449088e527c6207c6758d24808f03ac18781d72a464d8a000c6cb0d321a2cb9c8f3700f60b9c21f830707c2076424e804700023014287802f0076009eabd83c312522ecc6bb86b33202192401340479cae5ce4005850f098211540128d870a2e0f7cc028d44804b143c02a8667004a18142fc827e801700bc01d800b176635dc6358b391afd00ee167803185720e5c16b81c5054d00be6c3802f08ea0db41b4837707b60cfc78c402f83fe1ab4c064025804a002c5d98d770c1a1acca7a8929124e03e4013cdb31a96252465b400b8e9a3f04326865533be1ab46a08cb7001635aa012c667059e0dc423a8c0b25124afc91e836305e9008600981c12a1e5ce40cd40138f8e07040df80112c42004c0cd8e852e72162c012819f1f22301401085bf00c657e4036801501e66504678811108a224543ec8311059e0ad415c845b12d900962c581c10022004c0cd97390dd6381c39c873b01d23a140df96210f260cb41ab835b02a210fc5728f21026e3f8447586a5005e03dc1c385bd090e067c2748c0500a6013c079802522c2471c2ce90f4804b039c101872523a2451c8e083a909fa0b0c652402191d658cc3ab4013838206fcb108c73318a1dd474284ef33361ba4751401187ea52da001c7c7004e1b04181830b086e00c4008857f087e1c4437e8003026a6694384831904ba03ec3a383d333fa0d3c05b816d08ca0a82001c70d0e2210fc008857f000600ac21e8303086e004c1478c91022e1814062926880270094001802b06120c0c00985330e1a1bf4388843f002215fc0188027000610f436084c706120c0c185843733fe185c1d8848913c6062c0ca82c90042181475b91971fd2367c1b9814d1236043c2614021a35e49c495c901d2456052c11b804b0a11004e01d81eb197d00460188047086e0c341818027000610f4388802106560574009818d289e0044386802b004a172c2df8309061610fc37e863d0632278c031806d094e11a400a87650bb25512010d73901a204ac0b6834d0335004621f80470e2200c42a48027000610f42e586c106061bf401087f324d23cd48ca855f0ac603941b99267223a41d4008882914c100860138003087a10dc37e80470e1a1c4401886c1098e0c0c3768021234a3acc8d68373046e0caca27904f0026063c27891a3158642cc0a288b28043009c001843d086e1bf4023870d0e2200c43608303029201247af92a306e608dc195944f192a004c0c79297038e2b0c01040498292009c21e86fd00621b042638303061a03940e3882528660124b9c80d106e602340578df48093052407281c71052209c001843d086e1bf4386830306160caca27818d0026063c31e8ac30632) (ReplayFast.packedGroup 6 0x5c00f97e109a603ac1e18e1300a600e407880da814300040648191014214ba008c43d0003106c0ad8011004a00acb10800102e20134602850f00e632dc0aa814e824f10fc1d2823d05b900462c580251fe6049c20d8010824f17bc2c540258042056c1e2802b083658840008171009a01cc0a78ab7024e32da010d34f0056056c3b9954700e62e2c02680250041056e2f785ed0ba601340158073156e053c3a68471337a32820a7c07300560a9a059c02b00e62adc0268cb732320964059819c804b1d34012412788e2646200dc04d005611c400d823119462fbc0938ca4804300ac01082a681fb05fc13583cd07962fca07ac5cb002d03763e080bd033606a40d6815b01ea022a03cc46b08de4bd415c4031811a2e2a012c259048e328200fc025003e162c00b85ed056a07f406e82a4804b096400f82b5002e05ec171401f80620fc400f97e1002e17bc215984b06360ef411485c1004900c600f842b30960c6c010401fa69e543c00b86af006203f403c840506ba12dc00f814f02ea0c7207ec2ff002e183c357819d05c61b5c25a864d082a03f447d867c80635f8417f950f0062005c35781a302e6117c19081a1086a4ad20b9c2e3166205cc20c41a396620fe20d0c45f06424a020bac17514d900c6a8785ef03420d7c20d984b00620b8a0d0c41b2a1e0e2c00b86af0f52612c34c98d90342108c20a842707060e2420c841104a662942e085d705c6232c17541a18bde3a843848dfb04760324a2e419f87360fa4070800328b9001e0018055009e08cc00394ae833b01cc1f8408381060e5c0958044807345ec1499236806b00e401a8ff6833358a4142416f9b4212242ca8d350b1605c4097c5eb025e0a5420b816e8127000c049406f8dde0b9c287887d00de474a0c9c5db0bbe359a0c6ccc918ee0ff45df4187b13266c20c2c4bf0d920eda0bed9410136147400b41799fba0d9c801417791ae29ca0a6cf07067504fe65f8d591b0902ce28b82b50eda0ae2039c01b0042013415282b505620b4a00dc259009a00840398abd0b86324c49587db12424f8c49388d7116e64643a68a3f1a3a348c1a487630a6e1754b8087bd0aae196c32c86070c1202cc00d4073809a1d34356802109761b4403982ab027e170c0be85d70a2e05342128a65192601f49c08587115223f449080e30e4e4f8c9998219040a54ea039c74d027e091c5d5402184b20134598950f00e6170c649892102f200840bb41798b861d3468d8247176105de649892911ca33aa010c01f0836170c356802b0c5200841e4821908d901cea878b310bde1dcc015841b006204d46d2404d84b201cc17181772a1e05e4026801f167905f635685c3084a175c28b8bbc809b543c5778d810976152435685c3084a175c28b88a9119a23f403e85050cae181c5cf804d091e052c3278a850b1105de03982e30d5a358c2ea8d2709761b442128517115214142378d8080e72cc46b182e30d5a01cc12c85370b8605b49c08d2682eb356447d401f87da007a0b9c6d72011040e17987a2814b0294c0d80a3020505be80081bc82db1d3423340b19182249c05841638ebe1d94628415f85e61e7a0acc33100a90296052981a82af143c0aac6cd0c9a01120a9c1710641053e0bc83e482032c5c17d810107c90536356882f11fa109412c4147a98629ca0a2c249162d01660e796cb025900ae3768058803f1bb400f40258dda0092010c6ed004100463768010801700ac00540038006002a0a1c459001502ee05d800a82730adc0054115822a002a096d3ef001504ae37682c4825321a4005411b84aa002a08bda310015044e686800a821f1b14005410d92d2002a07ac0f50015040e205800a81f71c0400540f990c6002a07bc3ef001503ce0ba800a81d71bb414140e98346002a073c6ed06710376376895a81b3682c00540cfb43e002a063c66f001503161ba800a817b5b0400540b98e16002a05bc6fb001502b6372800a814f1b0c005409f8d82002a04ec5270015026e3e3800a81331bb433340938e26002a048c51b08ae1352047c5c3142d02360b7808d0006103cc4083d92aa600ac194819f32221102046c0590871020e0bc8afa80fb175c21293e080b3647c262805880f70e9c1d5406b87da01aa03bc24b02b101d61c787e680cb0f9c0324071b30a0a9202dc789126a24cca1d87d90cea1e82023c3d903b9002e02d80710bde543c0238597059e122c5d98d250bae1b7c5a38075078a106c0054075859e011c692950f1766165c24585d70dbe2d1cc8d8cb90bde1334a098a3918d610ac1f6800a80e3016c6c5807119724fe4635876b008e01d4d0c8d2480eb0b3c03a804680e3011c2ec82cf00e20f2460d862918d64e8403ac9330fb2669c6bb4071808e0b3c8128d2480bf1764a9984b1124224cc9f182e50f61016e02385970226016c6c3405d8b860f24160405b859e011c2e1805b1ac2649c692405b859e011c46093e3116e235c4658a7f1ac21d342e185370ec60d242c095b1083e4edc304860709220524cc8405987ea106c3c993f902de4ca49fb988107b20efc399874704ca0c7cc9a809f08860e12023c25900b60164abb858b1ac20964023835f090217b4692895b3282085202dce6b0871007e20d801e80b3096402385eb030a01641af848080b3106ca3c815d059e361c02c8cb90bd2)))) (q (q (ReplayFast.packedGroup 6 0x16fccc384b300c6146c2d480ab07d21b8c025954d0eba0fec21a891f0f6a121446989372eb600cc30c88a303d212e426a866d028101f601a802b0a7a174c2ef96b7330e005c0b8816931b2067c25282a30b7e12cc03186b90b5202acaa680d700960fec20b93d332b22e641298ba880970384015853d330e05c415185a9015655341f484892d6e63642248003038211040f397b301da05ba01ac02b006a174c025405f882615dc36c4035805666cc01582f1183a1d7c2c2835f022200d424d85150f02235c0db828a806b00ac1788c1d0ebe0d7c2a386070db65394145402b8056017c07d808d04b201f401a810880fb00ac12c85d900be03ec35d943900fa0f2c1168c5880fb096401580fb287202346504035811a045c0f5808f12661f64cd3832e8057017c07d808d04b200d402681bd022e00ac034860d0d66669c0b58928806b023402680e101f606a423887a312561f6c490933327c6249c46b89291086228c02f82590a9204ac039803502321d9451c83170056045c022805d0bae207c35d84db04a20a1c29d85390a32058404b8017013e044c2c2858734060a0413e80af0fe21f440ed87e480bf096407d847100bd01be0708003020d017e314808d00de01146508d27181217640e294f9150e0f242cf8b9900be0984d07406f81c218a41798413000601bc13480a707da3b2403e839f073a005c07c8107817e3da4087406f8bae12ec31482f3011a14cc81287a300de0174490826d0d7604fc130802a81f7023406480fb04b204d43148121055a0b8c15382a5055e12ec1e3810705a504d6064808d094503ee12c9329019203ec22f84a301f6005c09a8413096e03242ec8121029622b41718c9b02ba0a9442e81ba81f703841f69329000602fc011862901f65172044c0c901120faa090c0c90db61b5409084628297032449b874914560f7a080c101019104a606486db32121ec43b5836c80fb12ec2eb85c30d72517c28894a700fa24a4490814b11464f8c99685bb0b49045e07084170006029c1f68ec92a62033c0799689047a073409481152152045a04bc5d7096222a425d85c328be14441f1932d3022052c04b936f0a0e3fec41141cb846a21ea00dc0e12c2a02dc00d41c58ebe1d3406dc5c32a8502660ae81710132136c06d41a58d72007200fc5c7003e11c2083c6b7020d067e070800b0b4d060629b867f0d06532443740f18192358c12f836c81d733345aa83f718f5024e0ad809301e25414075416b9292011200ec06f009a04ac00e802a824309841b24105811a041206bcb5b196d00fe01f85c7002d02260b582ee810f00fc0cb408581920e5c15782a7056a0c5413c403f817e16fc01f8085011204741828087024237fa043c6c9017e0fb479c8fa709f100fe05f83ed0b7e00fc06b81a4807f02fc1f685bf007e0694001811d0242021c0c086c9017e13da01fc0bf007e04760cf85bf08be01ae1f980bf0d92095c0e2811f023a01ac41881ed01c203e20e2c0bf1bfd065e00b8197091a171c24c419f87e616fc0b481a2800300040cf41638002058a0ccc001033104fe000813e832700040c9418d80020632070c00101c106f60009400812b000404a410b8002042a03dc00100f5010600080408047000401141b3800209020d7c0010dc1019e0008066835b000417e41ab80022f6a0d4c00105c1068e0008872820b000408241a1800242ba0cec00117010036000800c832f000423d4191800232420c2c001101905fe0008a8c82fb000420e417b80022a920bac001157d05ce0008b4e82cf00040b3415b800211a20abc00106fd0556000959a829f0004223413d80022caa095c00118e104660008a9681e3000466440eb8002309a073c0010be1036e0008cd0819300041cc40b380023042050c00117f5026e0008b6a813300045ac409380022d4a041c00119b102060008db080e700046c7406f80023082034c0011af901760008b4c809b000465f4045800234aa01cc0011acd00d60008a92805700045dc4025b092585c049402187da54ba00fd93f002d006e2e5818480231ae42e385508003026c015800107d200442e985ed0bde01340398111029e2adc23899bd0035004620d8011038205c40268001032258840648025005601cc0a7852f02ae32da008c41b2c420004064801107d200ac010801f318a551c21d873900c600d40be993f281a61b4bf081970d4a01540098f2116da0ccc78085fb241100d60598471029d007e20d9621000200e43ba86690876007c0348081066d007e010841b2c4201bc000803908761dd4bc89739019200441f683e900ba020407680e7070239bc022817d281a046401a85bf032e189c00f404588365884577804500dd01760d3802108365884000843b2f225ce4068802900b901be00083ed03c1017620d96210002032400883ed07d202640fa8e6f26f604f41b78ee30b7e078400fc00107d203bc20d962101320fb47d78aef01920044012802b008a05f4c9f8017003e5f8414b83c302aa384c078811902560ba44b793fc808b106cb10800101920fa4012802b029e0264022865505da1a7c3268dad00ba3672022c04500de376a01cc021083600041f48039340a5934ca640398836588404c8e5700425e4457797390002032400883ed07d2009401580a11e9604f49bd85bf06de02cc0be993f0106) (q (ReplayFast.packedGroup 6 0x2d408e83ed020a606cb9c80e9033a319c1fe8403010500960708003001600141f684410012004c0538c632a163e540068025002e01bc08d802c804b0384005800507da000c22080090026542c006838b001e16fc014801d1f2a318c263852b00560414012803785e651f2015c0e107da029c0678139022a5a22014c0e102e213bc0df97392c66033a012c10505e6064400489271242235c97f841f030a0634c4c872d0049003e0708003001600141f684410012004c007802918c6542c7ca8053005600b2019c009035e2eec0be885f04420322016c0e1016e002c00283ed00060c7c29580a3085d00aea98852a805303840078003001600141f684410012004c05383a1016a0044029981b004201940c7801d00510046004818300ee079403380d0801f0384001800b000a0fb42208009001a0144256800e801703849fb800b008d001600283e90022057401580c9035605ec0168171001206bc26d8172805b00141f4802b02f603240d5801102ba0f1400480990b864cf40818b0f012500ae002801102ba10ec1f483c502e2002401582f3005a03ac1dc818909b617cc6258bf5028e3302016c0093132176406d402b801262643c5809502020964110802b062a08b4078840d0ea214dc0c08684805710540a78009012a09641ea807507b500a60708003236a45749298f9721d900960048b8b072e090c21682f316fe5abc5be4011837e070400e8010803f002401c401d8012064c02285dd1a39004600283e90012162c63983c500225b2c0128223004e07f40d09611003e0072013c0e10006474492f92bd21f648ec071997305663c22012c0e1001231cc008800507d2000c02c81ef005200b409b807f01a1004600283e900c600242c5843b078a522c00881fd03425844300801db132012455e401183a64a1a002c0e100061104004858b0012004c008800518e6069c1dd990c800b03840088009002603b400681bf02e2010409d8175000a00741d083a301f2054a00ec0e1001205c40ba800d031e010405c85bf00063e5429584e31bfa00748d5924d254e406c9568d15039500760b8800901fa056c00a84a72b6e008a009c58d02a2070a008c0e1001200342df8053180a004c001804f00220e8c0128027003a05fcb9c83cb04e6066468340278012163200ec0e1055600240068c050006013c01285bf00a6004c008801d091203340f340258b7e00240648101088a12940c3827504e624dc451932d002e172c12c99e90569007600e8cbb07962c5c1ff809a803b0384001804f0b7e00741e58b1707fe06f200ec0e10e9a0e2c004800302c606647ea8005003a245446b87d9036e54d409e401d81c200243c28783083e161c11a8a11295d004600a809500f60bcc008401380120cb41b580fd02b601b43a88a730ec6177448988d725fe06dc9d684a4801300ac013800880232fbc050884b16050026015819f0096004400481668023038401981970012005c025801300c6105c001802b0bd667e40b881e32c860704afc81bf26f6066c1e280230d72057c49488e511460bcc14a80ad31b21a940938691019a00941b7812d2d96037c77181f9096600442a48e470992035c36a9a370c5e18ac322810d0a1e072481584d4802700acce180e100561e5400980a50096002407b81710bd625ec0e0937b0862066a009c0e100960024008802b000600cc00b819700be05c42f598d909660434322801d07f604140bf8157037e0a5409887890d72057c9bd984901a66814490804f00260dbc02a8977006e52bc01e824f05763b049e4401d832e005c03480c9035a0072034c06309460bcc35c815f12522484a2c92ff344e2e643b7814480bf018c00b81970a2201145cc84a5150e0bcc26f404b81c200240158003014e0fb402f8435338605c40b485eb31b2018c35286991e7202ec0ca812f004a012c287820302b23012025c0e100560fb4001805f022e6364b03804b03a20a6caa6800901de3ce405484b33386005c04383fb00d2023c49b893311461f6426c94a70d6a0222034c1a50191017e08b83ed001200ac0b885eb0382318c800400981c200ac00183e900be002202ec5cb00d5002602e802b05e201a4b27801731b2067c32084b30eee01f4004810107b60db41bb83ff26050026015806905e20174b2786410eee05a42df819f002e002404789330fb2529cab98ba907960422047d3d1344e035a004c0e107d200ac178805d00d2593c00b819f0c8201f4c6c86a50bd60a8c2ff853d330e000c1fd8973037e0704cfc812d0ace57e49ad880502da002415e8b3c80fb128c2d9820880d305c4015405d819200ac0d48033002e1ae4a53892100d205c4c6c819f0c8212cc0228777027e0172034c0e100560fa4001805f814e53c4025c0e1000605c42f598d91e721a3409999fa806b03240de80c9035217cc02e4011802200cece1802a802300440648033002e54842e3892911461ae402284b5012201a2019c073002300ac0cf802b002200cc2c299c302e205a42f580170b7e154c02f84a480670b8c008c033065a00ac1798011338617acc6c801f002e12cca3e851b0d7224a445184d5092a0874693401180660cb4179875f0b0a00acce185eb31b2007c00b84b328fa146c35c80111252125cc87403380fa00d4244802b0a7a670c0b881690bd663640cf80170546) (ReplayFast.packedGroup 6 0x4bfc28784410f620e2c36586dd109a2ed4aac80cd0055004607083ed014e09a4005801d0012162c001810b00de02fc06c953101720274073825b1c82034492f903501aa4272006c01d00160bcc004800707da068c2e5801728ea004400683c9016500460708009000e0fb40d1803f014e0bcc005801d0b1600141af8003234e1e8c953924b1256038c3ed86070a1e01bc00b847728ea06cc5eb912726f6375474d81b520fd001e00293f902ce0024003800527f214cc2e3801708e20bcc00e989900221aecb5684c90dba03840b880c7173100460708009313200149fc80070a66171c00b847116122c841ee8af9001f05c40634007800a4fe400385330205001e00e800b12561f6c3038609124e235c42c8009000e003400780110ec600e2008c00700e5003e179807301ca002c002835f17c61e1433582370936071c4138867072a27cc08c9524801b00149fc804c800f0384002841312561f6c49092ff124e235c179800b003a4fe40049899030e50143d886dd000e2e2c65b8143022632aa003c0e1003a0024c4c892125fe1ec436e867b0ce61a043da8187001624ac3ed86090c0e0394999892711ae2164179858b000a0d7c001800d02e200440a481c710461fe40658007005e2c4c1d68fd722a1001e07080e50292071c4148853104620740028003071651741e281710b2e143c005801d0012162c1af85350e4e53f41da801717ae609c0b2851b001e001c01e81b520e10046179800527f2213460e8015062a0534060400d8012249c46b82f3001600341c5884d1ac6535412c400d81c20074004989912424bfc3d886dd0d02002c49587db0c12181c07293330b1600141af800328ba0f1400685b5038e208c414881110a6003c092873701fe0ed2007c0e100064464890823305ed0036070800b003a24ac3ed86070a1e248497f9405001262643d88005000651741e2829b0dba19ec3398681030e18240729333124e22dc2c5812326f60dbc0e388230ff220d4065800f06fa0dec00885350e4e0c041da815d00190046004989905e6002c00e94e70aae2c4c611400f81c20014209800b003a00242c5835f0006003c0da9071040e41aa007c0e100064a1c92f8233004d003607080050826000c00c81b51c4d002e00e80090342002c49092ff030e2af2005c00903fa00149fc8ab70002292c1e482f3020617cc01f9610800b0074004800b0342001421880090346002c09a800f0b96005c0d494750089002e00680e1000a10c400481a3001e172c00b8795026a10d400588d30b7e0fec30c80c502da51f449092ff002251d40229565173100460708005086200240d1800f0b96005c09a85bf001610d40b6947d12424bfc3ca88d30c3203141fd81a12aca1bfa007c0e1026a001421a84310016234c00481a30b7e162c001810b013e105c0078269016a02fc597804303da59bc05e80dd023e31cc0c580f9011616d407498e718ce06e40278055180a08cc0bc890b0a5a4522007c0050862002404681a30b7e003400f8259006a24849f19927008900360028135011a10c400481a30b7e0fecc4c87b512661f640068ba92a6a2c82006c00507f63f341c9400b826a001421880090346002c00b85cb0b7e0fec046800d082e00ca006c08d00c600141fd8009001a06841218ab6801b0384002808d082e018c21880090346002c00b85cb013e162c21a800d00de036407386a30436029426e400d811a001421880090346002c00b85cb01ce018c004858b000a10d421892a7250e015c1c780148017023400284310012068c2df8135006e248497f86b900c6002c0078073071e04aa005c005086200240d185bf07f66264ca9939b0d02254c20b8030800b002c1f48009000a16fc0d1400581c2002c002801f019206a41f4800308820e2c0068915083e01ca006c00b13e2001400f80c903524f043ec879f29ea529c01a8677002e23dc02e8080800b038400589f107d200142e98009000662640068441071600446b1874d034616fc0db88d7109a2ccc55b401181c2002c1f480090346000c220838b001a27c4002816d0b7e0024c4c85d3036e5abc46b8259083e172c65d8d2700c2005a006c00b13e2128a005c00b08760024a85800d0716001404680e70012003cc4c85bf0ba6172c00b8011030e030c49981fd0fb20bcca5340118012626403184a51a3a0bcc0db88d7083e317c2168caa801f03240d585bf02f6007c0398763083e24543ec803b294e03d40aa400b81c2002400184411d920f64031800b006a068449388d700e633c4095400b81c2000c22083d900c60f1476480050ba60024009801105e610b455b800f0162002c46b8cf11ac5003e070842d05e60c4c004989907b20f142e98171001e005ca3880c70a6a2e2c02d93d680230024008401381c2000c22083d9004603840018ec9162e0024c4c8441078a0bcc35d84c918b1003e1ec83c50012003c008c101094a08b409483d507b624d43a88176801f0024c4c83d9078a0bcc2e386b9085a06dc2648ca302ee32aa005d6af01d6062453994c30be50016070800b000a0fb400480a7000611040098025074202d4008800d29e20474007801d005254c401080cf2d1203cc01580170152063c7d59343022a143ca6d810b0eba06c4259802d019212940fe80c2805b1ae40b682f90f3d00a607080a70006))) (q (ReplayFast.packedGroup 2 0x3e06482a7072e0ebc156400d80060aba003c003000e005c00680c9001600140048259056a0a9436d80790bcd0036070800e800f000c064801d000a002415a82a5030e1b6c03c81fa80070384005801d0012000c179800707da00fc0d180110b96003400b9899036e1ae4a3e94e511ae553c490860707f6) (q (ReplayFast.packedGroup 1 0x149fc8011054e02141cb800f02ba28541f6801b1266068c00b87d90b7e030c038401180060b8a006c007000600240649899003a00149fc8011001a) (ReplayFast.packedGroup 0 0x140008003055e0034003800300120324c4c800b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38641 : (runProg 6 (evenMask 217) (s38641,get4 s38641 0) p38641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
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
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h48 h64 h78 h79 h96 h103 h106 h114 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38641 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,Z6814,(R u1 Z4 1)⟩,⟨Z938,Z4366,Z7535,Z938⟩,⟨Z1568,(R Z5357 u114 114),Z1568,Z1568⟩,⟨(R u48 Z2467 48),Z6010,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u68 Z169 68),Z3603,Z6998,(R u68 Z169 68)⟩,⟨Z1100,(R (R Z4574 u42 42) u106 106),Z7719,Z1100⟩,⟨(R Z1814 u103 103),(R Z5495 u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2729 53),Z6242,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3829,Z7185,(R u1 Z405 1)⟩,⟨(R u96 Z1216 96),Z5073,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1986,(R (R Z5671 u42 42) u106 106),Z1986,Z1986⟩,⟨Z2897,Z6414,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z639 79),Z4186,(R Z7421 u80 80),(R u79 Z639 79)⟩,⟨Z1389,(R Z5216 u114 114),Z1389,Z1389⟩,⟨(R u48 Z2248 48),(R (R (R Z5780 u42 42) u106 106) u124 124),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3073 u64 64),Z6584,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,Z6853,(R u65 Z25 65)⟩,⟨Z969,Z4416,Z7591,Z969⟩,⟨Z1592,(R (R Z5381 u42 42) u106 106),Z1592,Z1592⟩,⟨Z2582,Z6074,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z212 65),Z3651,Z7031,(R u65 Z212 65)⟩,⟨Z1124,(R Z4609 u124 124),Z7756,Z1124⟩,⟨(R u68 Z1851 68),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R Z6296 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3873,Z7243,(R Z490 u106 106)⟩,⟨(R u121 Z1274 121),(R (R Z5105 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2050 48),(R (R (R (R Z5711 u42 42) u103 103) u106 106) u114 114),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2922 57),Z6471,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4230 u114 114),(R Z7444 u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 Z1431 96),(R Z5263 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2316,(R Z5805 u114 114),Z2316,Z2316⟩,⟨(R Z3180 u64 64),Z6644,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3530,Z6895,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4514 u42 42) u103 103) u106 106),Z7633,(R u68 Z1008 68)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5416 u124 124),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2663,Z6134,Z2663,Z2663⟩⟩,⟨⟨Z277,Z3737,Z7089,Z277⟩,⟨Z1151,(R Z4680 u114 114),Z7791,Z1151⟩,⟨(R u117 Z1907 117),Z5551,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2782 117),(R Z6325 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3958,Z7290,(R u4 Z555 4)⟩,⟨Z1317,(R (R Z5148 u42 42) u106 106),Z1317,Z1317⟩,⟨(R u121 Z2125 121),(R (R Z5738 u103 103) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),Z6514,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z4270 u103 103),(R Z7469 u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1498,Z5290,Z1498,Z1498⟩,⟨(R u48 Z2350 48),(R Z5856 u114 114),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u128 Z3247 128),Z6692,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3579,Z6953,(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R Z4550 u103 103),Z7682,(R u117 Z1065 117)⟩,⟨Z1739,(R Z5462 u103 103),Z1739,Z1739⟩,⟨Z2691,Z6186,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z347 4),Z3786,Z7133,(R u4 Z347 4)⟩,⟨Z1179,Z4719,Z7833,Z1179⟩,⟨Z1959,(R Z5585 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2833 117),Z6362,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z619,(R (R Z4150 u42 42) u106 106),Z7383,Z619⟩,⟨Z1344,(R Z5184 u124 124),Z1344,Z1344⟩,⟨Z2221,(R (R Z5757 u42 42) u106 106),Z2221,Z2221⟩,⟨(R u57 Z3001 57),Z6549,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z882,Z4322,Z7502,Z882⟩,⟨(R u78 Z1534 78),(R (R Z5317 u42 42) u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2412,Z5962,Z2412,Z2412⟩,⟨Z3351,(R Z6779 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3415,Z6823,(R u1 Z10 1)⟩,⟨Z943,(R Z4379 u103 103),Z7552,Z943⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R (R Z5363 u42 42) u103 103) u106 106),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6022,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3620,Z7009,(R u68 Z173 68)⟩,⟨Z1105,(R (R (R Z4580 u42 42) u106 106) u124 124),Z7725,Z1105⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z6253,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3835,(R Z7197 u80 80),(R u65 Z424 65)⟩,⟨(R u96 Z1223 96),(R (R Z5078 u42 42) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2000,(R Z5693 u114 114),Z2000,Z2000⟩,⟨Z2901,Z6426,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z684 78),Z4194,(R Z7426 u80 80),(R u78 Z684 78)⟩,⟨Z1393,(R Z5224 u103 103),Z1393,Z1393⟩,⟨(R Z2266 u42 42),(R (R Z5784 u42 42) u106 106),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6606,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,Z6863,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R (R Z4473 u42 42) u106 106),Z7598,(R u4 Z978 4)⟩,⟨Z1597,Z5395,Z1597,Z1597⟩,⟨Z2634,Z6082,Z2634,Z2634⟩⟩,⟨⟨Z228,Z3682,Z7050,Z228⟩,⟨Z1128,Z4635,Z7761,Z1128⟩,⟨(R u68 Z1859 68),(R Z5538 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z6304 u80 80),Z2753,Z2753⟩⟩,⟨⟨Z517,Z3877,Z7254,Z517⟩,⟨(R u121 Z1280 121),Z5113,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R (R Z5715 u42 42) u103 103) u106 106),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2929 57),Z6478,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4242 u124 124),(R Z7449 u80 80),(R u79 Z743 79)⟩,⟨Z1450,(R Z5267 u103 103),Z1450,Z1450⟩,⟨Z2321,(R Z5814 u124 124),Z2321,Z2321⟩,⟨(R u128 Z3197 128),Z6658,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3540,(R Z6917 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4524 u103 103),Z7646,(R u68 Z1015 68)⟩,⟨(R u65 Z1692 65),(R (R Z5421 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z6146,Z2668,Z2668⟩⟩,⟨⟨Z304,Z3756,Z7098,Z304⟩,⟨Z1158,(R Z4692 u114 114),Z7803,Z1158⟩,⟨Z1928,Z5558,Z1928,Z1928⟩,⟨(R u117 Z2789 117),(R Z6332 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4122,(R Z7304 u80 80),(R u4 Z563 4)⟩,⟨Z1325,(R (R (R Z5154 u42 42) u106 106) u124 124),Z1325,Z1325⟩,⟨Z2189,(R (R Z5742 u103 103) u114 114),Z2189,Z2189⟩,⟨(R u121 Z2945 121),Z6522,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4290 u114 114),(R Z7475 u80 80),(R u1 Z814 1)⟩,⟨Z1507,(R Z5301 u114 114),Z1507,Z1507⟩,⟨Z2382,(R Z5862 u114 114),Z2382,Z2382⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6716 u80 80),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3585,Z6965,(R u4 Z156 4)⟩,⟨Z1076,(R (R Z4556 u42 42) u106 106),Z7691,Z1076⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5468 u42 42) u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6202,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3794,Z7140,(R u68 Z361 68)⟩,⟨Z1186,(R Z4724 u124 124),Z7838,Z1186⟩,⟨Z1965,(R (R Z5657 u103 103) u114 114),Z1965,Z1965⟩,⟨(R u117 Z2845 117),Z6377,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4158,(R Z7399 u80 80),(R (R Z623 u14 14) u15 15)⟩,⟨Z1358,(R Z5190 u124 124),Z1358,Z1358⟩,⟨Z2228,(R (R (R Z5762 u42 42) u106 106) u114 114),Z2228,Z2228⟩,⟨(R u57 Z3011 57),Z6554,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z892,(R (R Z4332 u42 42) u106 106),Z7510,Z892⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5325,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2439,Z5974,Z2439,Z2439⟩,⟨Z3357,(R Z6784 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,Z6827,(R u1 Z14 1)⟩,⟨Z954,Z4385,Z7561,Z954⟩,⟨(R u96 Z1584 96),(R Z5372 u103 103),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6046,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3637,Z7018,(R u1 Z180 1)⟩,⟨Z1115,(R (R Z4584 u42 42) u106 106),Z7738,Z1115⟩,⟨(R u4 Z1828 4),(R Z5507 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z6270,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,Z3854,Z7212,Z440⟩,⟨Z1235,Z5086,Z1235,Z1235⟩,⟨(R u48 Z2032 48),Z5698,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u128 Z2905 128),Z6442,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z688 78),Z4199,(R Z7431 u80 80),(R u78 Z688 78)⟩,⟨Z1403,Z5233,Z1403,Z1403⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5788 u42 42) u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6618,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3493,Z6871,(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z4491 u114 114),Z7602,(R u4 Z986 4)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5405 u114 114) u124 124),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2645,(R Z6110 u80 80),Z2645,Z2645⟩⟩,⟨⟨Z251,Z3688,(R Z7071 u80 80),Z251⟩,⟨Z1132,(R Z4640 u124 124),Z7779,Z1132⟩,⟨(R u68 Z1864 68),(R (R Z5542 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),(R Z6310 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3881,Z7269,(R u79 Z531 79)⟩,⟨Z1300,(R Z5132 u114 114),Z1300,Z1300⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5721 u103 103),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2933 121),Z6493,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4248,(R Z7456 u80 80),(R u79 Z747 79)⟩,⟨Z1470,(R (R Z5272 u42 42) u106 106),Z1470,Z1470⟩,⟨Z2332,(R Z5827 u114 114),Z2332,Z2332⟩,⟨(R Z3232 u64 64),Z6666,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,(R Z6937 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4538 u103 103),Z7654,(R u53 Z1032 53)⟩,⟨(R u65 Z1703 65),Z5430,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,Z6158,Z2674,Z2674⟩⟩,⟨⟨(R Z330 u103 103),Z3763,Z7115,(R Z330 u103 103)⟩,⟨Z1163,(R Z4700 u124 124),Z7810,Z1163⟩,⟨Z1939,Z5565,Z1939,Z1939⟩,⟨(R u53 Z2809 53),(R Z6338 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4127,Z7338,(R u68 Z580 68)⟩,⟨Z1334,Z5163,Z1334,Z1334⟩,⟨Z2207,(R Z5748 u103 103),Z2207,Z2207⟩,⟨(R u57 Z2950 57),Z6534,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4296,(R Z7480 u80 80),(R u65 Z845 65)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5305,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R Z2395 u106 106) u112 112),Z5868,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3321,(R Z6733 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3591,Z6977,(R u68 Z161 68)⟩,⟨Z1088,(R (R Z4560 u42 42) u106 106),Z7699,Z1088⟩,⟨Z1787,(R (R Z5472 u42 42) u106 106),Z1787,Z1787⟩,⟨(R (R Z2718 u114 114) u124 124),Z6214,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3801,Z7149,(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),Z4731,Z7849,(R Z1203 u32 32)⟩,⟨Z1971,(R Z5662 u103 103),Z1971,Z1971⟩,⟨(R Z2880 u64 64),Z6386,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4173,(R Z7407 u80 80),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1367,(R (R Z5198 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2235,(R (R Z5766 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u121 Z3036 121),Z6561,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z913 u114 114),Z4355,Z7518,(R Z913 u114 114)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5330 u42 42) u106 106),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R Z2448 u103 103) u112 112),Z5989,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3375,(R Z6790 u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,Z6843,(R u65 Z21 65)⟩,⟨Z964,Z4407,Z7582,Z964⟩,⟨(R u96 Z1588 96),(R (R Z5377 u42 42) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6061,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3644,Z7024,(R u65 Z202 65)⟩,⟨Z1119,(R (R Z4588 u42 42) u106 106),Z7751,Z1119⟩,⟨(R u4 Z1836 4),(R Z5526 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z6282,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3861,Z7233,(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1265 121),Z5094,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2040,Z5704,Z2040,Z2040⟩,⟨(R u57 Z2917 57),Z6458,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4214 u42 42) u106 106),(R Z7438 u80 80),(R u78 Z698 78)⟩,⟨(R Z1420 u32 32),(R (R (R Z5258 u42 42) u103 103) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2302,Z5794,Z2302,Z2302⟩,⟨Z3158,Z6632,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3501,Z6879,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4505,Z7623,(R u68 Z999 68)⟩,⟨(R u96 Z1643 96),Z5411,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2658,Z6122,Z2658,Z2658⟩⟩,⟨⟨Z264,Z3722,(R Z7079 u80 80),Z264⟩,⟨Z1137,(R Z4675 u114 114),Z7785,Z1137⟩,⟨(R u53 Z1881 53),(R (R Z5547 u42 42) u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2761 53),(R Z6318 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z546,Z3885,Z7283,Z546⟩,⟨Z1310,(R Z5140 u103 103),Z1310,Z1310⟩,⟨(R u57 Z2100 57),(R Z5728 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),Z6502,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4252,(R Z7464 u80 80),(R u79 Z751 79)⟩,⟨Z1487,(R (R Z5276 u42 42) u106 106),Z1487,Z1487⟩,⟨Z2345,(R Z5836 u124 124),Z2345,Z2345⟩,⟨Z3237,Z6678,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3566,(R Z6942 u80 80),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R (R Z4543 u103 103) u124 124),Z7674,(R u117 Z1058 117)⟩,⟨(R Z1734 u42 42),(R (R (R Z5454 u42 42) u103 103) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2683,(R Z6174 u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z340 4),Z3780,Z7125,(R u4 Z340 4)⟩,⟨Z1174,Z4708,Z7821,Z1174⟩,⟨Z1948,(R Z5576 u114 114),Z1948,Z1948⟩,⟨(R u53 Z2819 53),Z6350,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4142,Z7364,(R u68 Z592 68)⟩,⟨Z1338,Z5171,Z1338,Z1338⟩,⟨Z2213,(R Z5752 u103 103),Z2213,Z2213⟩,⟨(R u121 Z2979 121),Z6542,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z864,Z4309,(R Z7486 u80 80),Z864⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5310 u124 124),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u48 Z2404 48),Z5914,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,Z6742,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3596,Z6986,(R u68 Z165 68)⟩,⟨Z1093,(R (R Z4569 u42 42) u106 106),Z7706,Z1093⟩,⟨Z1794,(R Z5482 u114 114),Z1794,Z1794⟩,⟨(R u53 Z2725 53),Z6226,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3823,Z7161,(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),(R (R Z5063 u42 42) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1975,(R (R Z5667 u42 42) u106 106),Z1975,Z1975⟩,⟨Z2892,Z6406,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z634 78),(R Z4179 u124 124),(R Z7414 u80 80),(R u78 Z634 78)⟩,⟨Z1375,(R Z5211 u103 103),Z1375,Z1375⟩,⟨Z2239,(R (R (R (R Z5776 u42 42) u106 106) u114 114) u124 124),Z2239,Z2239⟩,⟨(R u121 Z3040 121),Z6577,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z917,Z4361,Z7526,Z917⟩,⟨(R u78 Z1546 78),Z5338,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 Z2459 48),Z5998,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3382,Z6801,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,Z6815,(R u1 Z5 1)⟩,⟨Z940,Z4367,Z7536,Z940⟩,⟨Z1571,Z5358,Z1571,Z1571⟩,⟨(R u48 Z2469 48),Z6014,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u68 Z170 68),Z3606,Z7003,(R u68 Z170 68)⟩,⟨Z1101,(R (R Z4576 u42 42) u106 106),Z7720,Z1101⟩,⟨Z1815,(R Z5497 u114 114),Z1815,Z1815⟩,⟨(R u53 Z2731 53),Z6244,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3830,(R Z7189 u80 80),(R u65 Z415 65)⟩,⟨(R u96 Z1217 96),Z5074,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1995,Z5678,Z1995,Z1995⟩,⟨Z2898,Z6418,Z2898,Z2898⟩⟩,⟨⟨(R u79 Z640 79),Z4187,(R Z7423 u80 80),(R u79 Z640 79)⟩,⟨Z1390,(R Z5219 u124 124),Z1390,Z1390⟩,⟨(R u48 Z2249 48),(R (R Z5781 u42 42) u106 106),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3074 u64 64),Z6586,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,Z6857,(R u65 Z26 65)⟩,⟨Z970,Z4419,Z7592,Z970⟩,⟨(R u79 Z1593 79),Z5382,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2585,Z6077,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z213 65),Z3675,Z7032,(R u65 Z213 65)⟩,⟨Z1125,(R Z4612 u124 124),Z7757,Z1125⟩,⟨(R u68 Z1853 68),(R Z5533 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z6298 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z493,Z3874,Z7244,Z493⟩,⟨(R u121 Z1276 121),Z5106,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2053,(R (R (R Z5712 u42 42) u103 103) u106 106),Z2053,Z2053⟩,⟨(R u57 Z2926 57),Z6472,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4234,(R Z7446 u80 80),(R u78 Z703 78)⟩,⟨(R u96 Z1432 96),(R Z5264 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2318,(R Z5806 u114 114),Z2318,Z2318⟩,⟨(R Z3181 u64 64),Z6646,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3531,Z6904,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4516 u42 42) u103 103) u106 106),Z7635,(R u68 Z1010 68)⟩,⟨(R u1 Z1663 1),Z5417,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6138,Z2665,Z2665⟩⟩,⟨⟨Z281,Z3738,Z7091,Z281⟩,⟨Z1152,(R (R Z4682 u114 114) u124 124),Z7794,Z1152⟩,⟨(R u117 Z1914 117),Z5555,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2783 117),(R Z6326 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3959,(R Z7295 u80 80),(R u4 Z557 4)⟩,⟨Z1319,(R (R Z5149 u42 42) u106 106),Z1319,Z1319⟩,⟨(R u121 Z2126 121),(R (R Z5739 u103 103) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),Z6516,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z4274 u42 42) u106 106),(R Z7471 u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1499,(R Z5298 u114 114),Z1499,Z1499⟩,⟨(R u48 Z2351 48),(R Z5859 u114 114),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3263,Z6694,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3581,Z6961,(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z4552 u103 103),Z7683,(R u117 Z1067 117)⟩,⟨(R Z1760 u106 106),(R (R Z5464 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2692,Z6190,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z351 4),Z3787,Z7134,(R u4 Z351 4)⟩,⟨Z1180,Z4720,Z7834,Z1180⟩,⟨Z1961,Z5586,Z1961,Z1961⟩,⟨(R u117 Z2834 117),Z6366,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4151 u42 42) u106 106),Z7386,(R (R Z620 u14 14) u15 15)⟩,⟨Z1346,Z5186,Z1346,Z1346⟩,⟨Z2222,(R (R (R Z5758 u42 42) u106 106) u124 124),Z2222,Z2222⟩,⟨(R u57 Z3002 57),Z6550,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z885,(R Z4326 u103 103),Z7506,Z885⟩,⟨Z1535,Z5319,Z1535,Z1535⟩,⟨Z2413,Z5966,Z2413,Z2413⟩,⟨Z3352,(R Z6781 u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,Z6824,(R u1 Z11 1)⟩,⟨Z948,(R Z4380 u103 103),Z7554,Z948⟩,⟨(R u96 Z1580 96),(R Z5365 u103 103),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6030,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3632,Z7010,(R u68 Z174 68)⟩,⟨Z1108,(R (R Z4581 u42 42) u106 106),Z7727,Z1108⟩,⟨(R u4 Z1822 4),Z5502,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6254,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3837,(R Z7198 u80 80),(R u65 Z427 65)⟩,⟨(R u96 Z1226 96),Z5079,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2001,(R Z5694 u114 114),Z2001,Z2001⟩,⟨(R u128 Z2902 128),Z6430,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4195,(R Z7428 u80 80),(R u78 Z685 78)⟩,⟨Z1394,(R (R Z5225 u42 42) u106 106),Z1394,Z1394⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R Z5785 u42 42) u106 106),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6608,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z6865,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R Z4474 u42 42) u106 106),Z7599,(R u4 Z980 4)⟩,⟨(R u79 Z1598 79),Z5396,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2635,Z6084,Z2635,Z2635⟩⟩,⟨⟨Z238,Z3683,Z7065,Z238⟩,⟨Z1129,Z4636,Z7763,Z1129⟩,⟨(R u68 Z1860 68),(R (R Z5539 u103 103) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),(R Z6306 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3878,Z7259,(R Z518 u15 15)⟩,⟨Z1282,Z5114,Z1282,Z1282⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R (R Z5716 u42 42) u103 103) u106 106),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2930 121),Z6482,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4244 u124 124),(R Z7450 u80 80),(R u79 Z744 79)⟩,⟨Z1455,(R (R Z5268 u42 42) u106 106),Z1455,Z1455⟩,⟨Z2322,Z5816,Z2322,Z2322⟩,⟨(R u128 Z3200 128),Z6660,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3543,(R Z6933 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4530 u103 103) u114 114),Z7647,(R u68 Z1016 68)⟩,⟨(R u65 Z1694 65),Z5423,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z6148,Z2669,Z2669⟩⟩,⟨⟨(R Z306 u15 15),Z3758,Z7104,(R Z306 u15 15)⟩,⟨Z1160,Z4694,Z7805,Z1160⟩,⟨Z1931,(R Z5560 u114 114),Z1931,Z1931⟩,⟨Z2806,(R Z6334 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z564 4),Z4123,Z7317,(R u4 Z564 4)⟩,⟨Z1328,(R (R Z5155 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2194,(R Z5743 u103 103),Z2194,Z2194⟩,⟨Z2946,Z6524,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z817 1),(R Z4291 u114 114),(R Z7476 u80 80),(R u1 Z817 1)⟩,⟨Z1509,(R Z5302 u114 114),Z1509,Z1509⟩,⟨(R u78 Z2383 78),Z5865,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z6719,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3586,Z6966,(R u4 Z157 4)⟩,⟨Z1077,(R (R Z4557 u42 42) u106 106),Z7692,Z1077⟩,⟨Z1765,(R (R Z5469 u42 42) u106 106),Z1765,Z1765⟩,⟨(R Z2715 u114 114),Z6206,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u68 Z366 68),Z3795,Z7141,(R u68 Z366 68)⟩,⟨Z1189,(R Z4726 u124 124),Z7843,Z1189⟩,⟨Z1966,(R Z5659 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2847 117),Z6378,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4166 u114 114),(R Z7400 u80 80),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1363,(R Z5191 u124 124),Z1363,Z1363⟩,⟨Z2230,(R (R Z5763 u42 42) u106 106),Z2230,Z2230⟩,⟨(R u57 Z3012 57),Z6557,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z895,Z4340,Z7512,Z895⟩,⟨(R u96 Z1539 96),Z5326,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u79 Z2440 79),Z5978,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3359,(R Z6787 u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,Z6831,(R u1 Z15 1)⟩,⟨Z956,Z4392,Z7567,Z956⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z5373 u42 42) u106 106),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6050,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3639,Z7020,(R u1 Z181 1)⟩,⟨Z1116,(R (R Z4585 u42 42) u106 106),Z7742,Z1116⟩,⟨(R u4 Z1831 4),Z5508,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z6272,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3858,Z7221,(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),Z5087,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,(R Z5699 u124 124),Z2033,Z2033⟩,⟨Z2908,Z6450,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z695 78),(R Z4210 u103 103),(R Z7432 u80 80),(R u78 Z695 78)⟩,⟨Z1404,Z5234,Z1404,Z1404⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5790 u114 114),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6620,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z6874,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),Z4496,Z7618,(R u4 Z987 4)⟩,⟨(R u96 Z1637 96),(R Z5407 u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2646,(R Z6112 u80 80),Z2646,Z2646⟩⟩,⟨⟨(R Z254 u14 14),Z3691,(R Z7072 u80 80),(R Z254 u14 14)⟩,⟨Z1134,Z4644,Z7782,Z1134⟩,⟨Z1871,(R (R Z5543 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R Z6312 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3882,Z7275,(R u79 Z532 79)⟩,⟨Z1302,(R Z5135 u124 124),Z1302,Z1302⟩,⟨(R Z2082 u112 112),(R (R Z5722 u103 103) u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2934 121),Z6494,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4249,(R Z7457 u80 80),(R u79 Z748 79)⟩,⟨Z1471,(R (R Z5273 u42 42) u106 106),Z1471,Z1471⟩,⟨Z2336,Z5828,Z2336,Z2336⟩,⟨(R Z3233 u64 64),Z6668,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3548,(R Z6939 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4539 u103 103),Z7657,(R u53 Z1038 53)⟩,⟨Z1706,(R Z5443 u103 103),Z1706,Z1706⟩,⟨Z2675,Z6160,Z2675,Z2675⟩⟩,⟨⟨Z334,Z3775,Z7122,Z334⟩,⟨Z1165,Z4703,Z7812,Z1165⟩,⟨Z1942,(R Z5573 u114 114),Z1942,Z1942⟩,⟨(R u53 Z2810 53),(R Z6340 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4130,Z7340,(R u68 Z581 68)⟩,⟨Z1335,Z5164,Z1335,Z1335⟩,⟨Z2210,(R Z5749 u103 103),Z2210,Z2210⟩,⟨(R u57 Z2951 57),Z6537,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4298,(R Z7481 u80 80),(R u65 Z849 65)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5306,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2401,Z5871,Z2401,Z2401⟩,⟨Z3323,Z6734,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3593,Z6978,(R u68 Z162 68)⟩,⟨Z1090,(R (R (R Z4566 u42 42) u106 106) u114 114),Z7700,Z1090⟩,⟨Z1788,Z5476,Z1788,Z1788⟩,⟨(R u53 Z2721 53),Z6218,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3803,Z7155,(R u68 Z379 68)⟩,⟨Z1205,Z4732,Z1205,Z1205⟩,⟨Z1972,(R (R Z5663 u42 42) u106 106),Z1972,Z1972⟩,⟨(R Z2881 u64 64),Z6390,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4174,(R Z7408 u80 80),(R u78 Z631 78)⟩,⟨Z1369,Z5199,Z1369,Z1369⟩,⟨Z2236,(R (R Z5767 u42 42) u106 106),Z2236,Z2236⟩,⟨(R u121 Z3037 121),Z6562,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z914 u114 114),(R Z4358 u124 124),Z7520,(R Z914 u114 114)⟩,⟨(R u78 Z1543 78),Z5331,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u48 Z2455 48),Z5990,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3376,Z6794,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,Z6845,(R u65 Z22 65)⟩,⟨Z966,(R Z4410 u124 124),Z7583,Z966⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5378 u42 42) u106 106),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2574,Z6062,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z206 65),Z3645,Z7027,(R u65 Z206 65)⟩,⟨Z1121,(R Z4600 u114 114),Z7752,Z1121⟩,⟨(R u4 Z1837 4),Z5528,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z6284,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3862,Z7235,(R u78 Z467 78)⟩,⟨(R u121 Z1268 121),Z5100,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2041 48),(R Z5705 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2918 57),Z6462,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4218,(R Z7439 u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 Z1421 96),(R Z5259 u103 103),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2308,Z5795,Z2308,Z2308⟩,⟨Z3175,Z6634,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3503,Z6881,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4506,Z7624,(R u68 Z1002 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5412 u124 124),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2659,Z6126,Z2659,Z2659⟩⟩,⟨⟨(R u78 Z268 78),Z3729,(R Z7080 u80 80),(R u78 Z268 78)⟩,⟨Z1138,(R Z4676 u114 114),Z7787,Z1138⟩,⟨(R u53 Z1885 53),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),(R Z6320 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3886,Z7284,(R u4 Z548 4)⟩,⟨Z1311,(R (R Z5142 u103 103) u114 114),Z1311,Z1311⟩,⟨(R u57 Z2102 57),(R (R Z5729 u103 103) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2938 121),Z6509,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4254,(R Z7465 u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1495,Z5277,Z1495,Z1495⟩,⟨Z2346,Z5837,Z2346,Z2346⟩,⟨(R u128 Z3242 128),Z6680,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3568,(R Z6943 u80 80),(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),(R (R Z4544 u103 103) u124 124),Z7675,(R u117 Z1059 117)⟩,⟨Z1735,(R Z5456 u103 103),Z1735,Z1735⟩,⟨Z2684,(R Z6176 u80 80),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z341 4),Z3782,Z7126,(R u4 Z341 4)⟩,⟨Z1176,Z4714,Z7824,Z1176⟩,⟨Z1949,Z5582,Z1949,Z1949⟩,⟨(R u53 Z2820 53),Z6354,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z595 u80 80),Z4143,Z7365,(R Z595 u80 80)⟩,⟨Z1339,(R Z5179 u114 114),Z1339,Z1339⟩,⟨Z2214,(R (R Z5753 u42 42) u106 106),Z2214,Z2214⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),Z6545,(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z865,Z4312,Z7495,Z865⟩,⟨(R u96 Z1530 96),(R Z5311 u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2406 48),Z5923,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,Z6745,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3598,Z6987,(R u68 Z166 68)⟩,⟨Z1097,(R (R Z4570 u42 42) u106 106),Z7708,Z1097⟩,⟨Z1799,(R Z5485 u124 124),Z1799,Z1799⟩,⟨(R u53 Z2726 53),(R Z6234 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3826,Z7164,(R u1 Z392 1)⟩,⟨(R u96 Z1210 96),(R Z5070 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1976,(R (R Z5668 u42 42) u106 106),Z1976,Z1976⟩,⟨(R u128 Z2893 128),Z6408,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z635 78),Z4181,(R Z7417 u80 80),(R u78 Z635 78)⟩,⟨Z1381,(R (R Z5212 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2240,(R (R (R Z5777 u42 42) u106 106) u114 114),Z2240,Z2240⟩,⟨(R u121 Z3041 121),Z6578,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z922,Z4362,Z7527,Z922⟩,⟨Z1553,Z5339,Z1553,Z1553⟩,⟨(R u48 Z2461 48),Z6002,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3384,Z6803,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z6818,(R u1 Z8 1)⟩,⟨Z941,Z4368,Z7540,Z941⟩,⟨(R (R Z1574 u15 15) u32 32),Z5359,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u48 Z2472 48),Z6018,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u68 Z171 68),Z3611,Z7004,(R u68 Z171 68)⟩,⟨Z1102,(R (R (R Z4577 u42 42) u106 106) u124 124),Z7723,Z1102⟩,⟨(R Z1816 u103 103),(R Z5498 u114 114),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2732 53),Z6246,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3832,(R Z7191 u80 80),(R u65 Z418 65)⟩,⟨(R u96 Z1219 96),Z5076,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1998,(R Z5684 u124 124),Z1998,Z1998⟩,⟨(R u128 Z2899 128),Z6422,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u79 Z641 79),Z4188,(R Z7424 u80 80),(R u79 Z641 79)⟩,⟨Z1391,Z5220,Z1391,Z1391⟩,⟨(R u48 Z2259 48),(R (R Z5782 u42 42) u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3075 u64 64),Z6594,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,Z6860,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z4420,Z7594,(R u4 Z973 4)⟩,⟨(R u79 Z1595 79),Z5388,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2613,Z6078,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3677,(R Z7038 u80 80),(R u65 Z214 65)⟩,⟨Z1126,Z4614,Z7759,Z1126⟩,⟨(R u68 Z1854 68),(R Z5534 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R Z6300 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3875,Z7245,(R Z514 u15 15)⟩,⟨(R u121 Z1277 121),Z5107,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2068,(R (R (R Z5713 u42 42) u103 103) u106 106),Z2068,Z2068⟩,⟨(R u57 Z2927 57),Z6474,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4238,(R Z7447 u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1444 u124 124),(R (R Z5265 u103 103) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2319,Z5809,Z2319,Z2319⟩,⟨(R Z3182 u64 64),Z6654,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3534,Z6910,Z88⟩,⟨(R u68 Z1012 68),(R Z4518 u103 103),Z7640,(R u68 Z1012 68)⟩,⟨(R u1 Z1668 1),Z5419,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2666,Z6142,Z2666,Z2666⟩⟩,⟨⟨(R Z302 u15 15),Z3739,Z7092,(R Z302 u15 15)⟩,⟨Z1155,(R (R Z4683 u114 114) u124 124),Z7797,Z1155⟩,⟨(R u117 Z1917 117),(R Z5556 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2787 117),(R Z6328 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3962 u124 124),(R Z7298 u80 80),(R u4 Z560 4)⟩,⟨Z1320,(R (R (R Z5151 u42 42) u106 106) u114 114),Z1320,Z1320⟩,⟨(R u121 Z2128 121),(R (R (R Z5740 u103 103) u114 114) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),Z6518,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4275 u42 42) u106 106),(R Z7472 u80 80),(R u79 Z757 79)⟩,⟨Z1500,(R Z5299 u114 114),Z1500,Z1500⟩,⟨Z2356,(R (R Z5860 u114 114) u124 124),Z2356,Z2356⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6702,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3582,Z6962,(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R (R Z4553 u42 42) u106 106),Z7685,(R u117 Z1069 117)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5465 u42 42) u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2698,Z6193,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z352 4),Z3789,Z7135,(R u4 Z352 4)⟩,⟨Z1181,(R Z4721 u124 124),Z7835,Z1181⟩,⟨Z1962,(R (R (R Z5653 u42 42) u103 103) u106 106),Z1962,Z1962⟩,⟨(R u117 Z2836 117),Z6370,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4152 u42 42) u106 106),Z7389,(R (R Z621 u14 14) u15 15)⟩,⟨Z1347,Z5188,Z1347,Z1347⟩,⟨Z2224,(R (R Z5759 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u57 Z3003 57),Z6552,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z887,(R Z4327 u103 103),Z7507,Z887⟩,⟨(R u78 Z1536 78),(R Z5321 u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2415,(R Z5970 u80 80),Z2415,Z2415⟩,⟨Z3353,(R Z6782 u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z6825,(R u1 Z12 1)⟩,⟨Z950,(R (R Z4382 u42 42) u106 106),Z7557,Z950⟩,⟨(R u96 Z1581 96),(R Z5369 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6034,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z175,Z3633,Z7013,Z175⟩,⟨Z1113,(R (R Z4582 u42 42) u106 106),Z7728,Z1113⟩,⟨(R u4 Z1825 4),Z5504,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z6258,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3839,(R Z7199 u80 80),(R u65 Z428 65)⟩,⟨(R u96 Z1228 96),Z5080,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2003,(R (R Z5695 u114 114) u124 124),Z2003,Z2003⟩,⟨(R u128 Z2903 128),Z6434,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z686 78),Z4196,(R Z7429 u80 80),(R u78 Z686 78)⟩,⟨Z1397,(R Z5229 u114 114),Z1397,Z1397⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R (R Z5786 u42 42) u106 106) u124 124),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6610,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z6866,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R (R Z4475 u42 42) u106 106),Z7600,(R u4 Z982 4)⟩,⟨(R u79 Z1599 79),(R Z5403 u114 114),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2637,Z6094,Z2637,Z2637⟩⟩,⟨⟨(R Z249 u14 14),Z3684,(R Z7068 u80 80),(R Z249 u14 14)⟩,⟨Z1130,(R Z4637 u124 124),Z7766,Z1130⟩,⟨(R u68 Z1862 68),(R Z5540 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),(R Z6308 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3879,Z7261,(R u79 Z525 79)⟩,⟨Z1288,(R (R Z5128 u42 42) u106 106),Z1288,Z1288⟩,⟨(R Z2079 u103 103),(R Z5717 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2931 121),Z6484,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4246,(R Z7451 u80 80),(R u79 Z745 79)⟩,⟨Z1459,(R (R Z5269 u42 42) u106 106),Z1459,Z1459⟩,⟨Z2323,(R Z5823 u114 114),Z2323,Z2323⟩,⟨Z3209,Z6662,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3545,(R Z6934 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z4535 u103 103),Z7649,Z1023⟩,⟨(R u65 Z1698 65),(R Z5428 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z6150,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z315 79),Z3759,Z7107,(R u79 Z315 79)⟩,⟨Z1161,Z4695,Z7806,Z1161⟩,⟨Z1935,(R Z5563 u124 124),Z1935,Z1935⟩,⟨(R u53 Z2807 53),(R Z6336 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4124,Z7329,(R u4 Z566 4)⟩,⟨Z1330,(R (R Z5156 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2196,(R (R Z5744 u103 103) u124 124),Z2196,Z2196⟩,⟨(R u57 Z2947 57),Z6526,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4292 u114 114),(R Z7477 u80 80),(R u65 Z840 65)⟩,⟨Z1518,Z5303,Z1518,Z1518⟩,⟨(R u78 Z2384 78),(R Z5866 u124 124),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3317,Z6725,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3587,Z6967,(R u4 Z158 4)⟩,⟨Z1079,(R (R Z4558 u42 42) u106 106),Z7693,Z1079⟩,⟨Z1770,(R (R (R Z5470 u42 42) u106 106) u124 124),Z1770,Z1770⟩,⟨(R (R Z2716 u114 114) u124 124),Z6210,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3799,Z7142,(R u68 Z367 68)⟩,⟨Z1192,Z4729,Z7844,Z1192⟩,⟨Z1968,(R (R Z5660 u103 103) u124 124),Z1968,Z1968⟩,⟨Z2859,Z6379,Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4167 u114 114),(R Z7401 u80 80),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1364,Z5192,Z1364,Z1364⟩,⟨Z2233,(R (R Z5764 u42 42) u106 106),Z2233,Z2233⟩,⟨(R u57 Z3013 57),Z6558,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z901,(R Z4346 u114 114),Z7514,Z901⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5328,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u79 Z2443 79),Z5982,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3372,(R Z6788 u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3425,Z6833,(R u1 Z18 1)⟩,⟨Z958,(R Z4398 u114 114),Z7574,Z958⟩,⟨(R u96 Z1586 96),(R (R Z5374 u42 42) u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6054,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3641,Z7022,(R u1 Z182 1)⟩,⟨Z1117,(R (R Z4586 u42 42) u106 106),Z7746,Z1117⟩,⟨(R u4 Z1833 4),(R Z5521 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6274,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3859,Z7223,(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1242 57),Z5088,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2035 48),Z5700,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2914 57),Z6453,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4211 u103 103),(R Z7434 u80 80),(R u78 Z696 78)⟩,⟨(R Z1415 u32 32),(R Z5247 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z5792,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6622,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3498,Z6875,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z4499,Z7619,(R u4 Z989 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5408,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2648,Z6114,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z262 78),Z3696,(R Z7076 u80 80),(R u78 Z262 78)⟩,⟨Z1135,Z4648,Z7783,Z1135⟩,⟨(R u53 Z1874 53),(R (R (R Z5545 u42 42) u106 106) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),(R Z6314 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z538 79),Z3883,Z7279,(R u79 Z538 79)⟩,⟨Z1305,Z5137,Z1305,Z1305⟩,⟨Z2083,(R Z5723 u103 103),Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z6496,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4250,(R Z7458 u80 80),(R u79 Z749 79)⟩,⟨Z1472,(R (R (R Z5274 u42 42) u106 106) u124 124),Z1472,Z1472⟩,⟨Z2342,Z5831,Z2342,Z2342⟩,⟨(R Z3234 u64 64),Z6674,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3550,(R Z6940 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4540 u103 103),Z7670,(R u117 Z1053 117)⟩,⟨Z1712,(R (R Z5444 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2677,Z6162,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z335 4),Z3776,Z7123,(R u4 Z335 4)⟩,⟨Z1167,Z4704,Z7818,Z1167⟩,⟨Z1945,(R (R Z5574 u114 114) u124 124),Z1945,Z1945⟩,⟨(R u53 Z2817 53),(R Z6342 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4134,Z7350,(R u68 Z586 68)⟩,⟨Z1336,(R Z5169 u124 124),Z1336,Z1336⟩,⟨Z2211,(R (R Z5750 u103 103) u124 124),Z2211,Z2211⟩,⟨(R u57 Z2953 57),Z6538,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4299,(R Z7483 u80 80),(R u65 Z851 65)⟩,⟨(R u96 Z1527 96),Z5308,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u48 Z2402 48),(R Z5872 u124 124),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3325,Z6736,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3594,Z6982,(R u68 Z163 68)⟩,⟨Z1091,(R (R (R Z4567 u42 42) u106 106) u114 114),Z7701,Z1091⟩,⟨Z1789,Z5479,Z1789,Z1789⟩,⟨(R u53 Z2722 53),Z6222,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3806,Z7158,(R Z384 u80 80)⟩,⟨(R Z1206 u32 32),Z5058,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1973,(R (R Z5664 u42 42) u106 106),Z1973,Z1973⟩,⟨(R Z2883 u64 64),Z6394,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4175,(R Z7412 u80 80),(R u78 Z632 78)⟩,⟨Z1372,(R Z5202 u114 114),Z1372,Z1372⟩,⟨Z2237,(R (R (R Z5774 u42 42) u106 106) u114 114),Z2237,Z2237⟩,⟨(R u121 Z3038 121),Z6570,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z915 u114 114),(R Z4359 u124 124),Z7523,(R Z915 u114 114)⟩,⟨Z1544,Z5332,Z1544,Z1544⟩,⟨(R u48 Z2456 48),Z5992,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3378,Z6795,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,Z6850,(R u65 Z23 65)⟩,⟨Z967,(R Z4411 u124 124),Z7584,Z967⟩,⟨Z1590,(R (R (R Z5379 u42 42) u106 106) u124 124),Z1590,Z1590⟩,⟨Z2576,Z6066,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z207 65),Z3647,Z7028,(R u65 Z207 65)⟩,⟨Z1122,Z4604,Z7754,Z1122⟩,⟨(R u4 Z1838 4),(R Z5529 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),Z6286,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3866,Z7238,(R u78 Z472 78)⟩,⟨(R u121 Z1270 121),Z5101,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2044 48),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2920 57),Z6469,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4219,(R Z7441 u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1425 96),(R Z5260 u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2310,(R Z5802 u114 114),Z2310,Z2310⟩,⟨Z3178,Z6638,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3505,Z6888,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z4510,Z7625,(R u68 Z1004 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5414,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2660,Z6129,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z269 78),Z3733,Z7085,(R u78 Z269 78)⟩,⟨Z1143,(R Z4678 u114 114),Z7788,Z1143⟩,⟨(R u117 Z1903 117),(R (R Z5549 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R Z6322 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3931 u103 103),Z7287,(R u4 Z551 4)⟩,⟨Z1313,(R (R Z5145 u103 103) u124 124),Z1313,Z1313⟩,⟨(R u121 Z2121 121),(R Z5730 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),Z6510,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4256,(R Z7466 u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1496,Z5283,Z1496,Z1496⟩,⟨Z2347,(R (R Z5854 u114 114) u124 124),Z2347,Z2347⟩,⟨(R u128 Z3245 128),Z6682,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3575,Z6949,(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),(R Z4546 u103 103),Z7678,(R u117 Z1062 117)⟩,⟨(R Z1736 u42 42),(R Z5459 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2689,Z6178,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z345 4),Z3783,Z7131,(R u4 Z345 4)⟩,⟨Z1177,Z4717,Z7825,Z1177⟩,⟨Z1950,Z5583,Z1950,Z1950⟩,⟨(R u53 Z2821 53),Z6358,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z599,(R Z4146 u103 103),Z7367,Z599⟩,⟨Z1340,(R Z5182 u114 114),Z1340,Z1340⟩,⟨Z2219,(R (R (R Z5755 u42 42) u106 106) u114 114),Z2219,Z2219⟩,⟨Z2999,Z6546,Z2999,Z2999⟩⟩,⟨⟨Z875,Z4314,Z7499,Z875⟩,⟨(R u78 Z1532 78),Z5312,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 Z2407 48),Z5954,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,Z6761,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3601,Z6995,(R u68 Z167 68)⟩,⟨Z1098,(R (R Z4572 u42 42) u106 106),Z7715,Z1098⟩,⟨Z1805,Z5486,Z1805,Z1805⟩,⟨(R u53 Z2727 53),(R Z6236 u80 80),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3827,Z7167,(R u1 Z398 1)⟩,⟨Z1212,Z5071,Z1212,Z1212⟩,⟨Z1982,(R (R (R Z5669 u42 42) u106 106) u124 124),Z1982,Z1982⟩,⟨(R u128 Z2894 128),Z6409,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u79 Z637 79),Z4182,(R Z7418 u80 80),(R u79 Z637 79)⟩,⟨Z1387,Z5213,Z1387,Z1387⟩,⟨Z2241,(R (R (R Z5778 u42 42) u106 106) u114 114),Z2241,Z2241⟩,⟨(R Z3050 u124 124),Z6580,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z928,Z4363,Z7528,Z928⟩,⟨Z1564,(R Z5352 u103 103),Z1564,Z1564⟩,⟨(R u48 Z2463 48),Z6006,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3385,Z6812,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z6821,(R u1 Z9 1)⟩,⟨Z942,Z4374,Z7549,Z942⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5360 u124 124),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6020,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3613,Z7005,(R u68 Z172 68)⟩,⟨Z1103,(R (R (R Z4578 u42 42) u106 106) u124 124),Z7724,Z1103⟩,⟨(R Z1817 u103 103),(R Z5500 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2735 53),Z6250,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3833,(R Z7193 u80 80),(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),(R Z5077 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1999,Z5686,Z1999,Z1999⟩,⟨(R u128 Z2900 128),Z6425,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4190,(R Z7425 u80 80),(R u78 Z683 78)⟩,⟨Z1392,Z5221,Z1392,Z1392⟩,⟨(R u48 Z2261 48),(R (R (R Z5783 u42 42) u106 106) u124 124),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3077 u64 64),Z6602,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,Z6861,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z4470 u103 103),Z7595,(R u4 Z976 4)⟩,⟨(R u79 Z1596 79),Z5389,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2623,Z6080,Z2623,Z2623⟩⟩,⟨⟨Z225,Z3680,Z7048,Z225⟩,⟨Z1127,Z4632,Z7760,Z1127⟩,⟨(R u68 Z1857 68),(R (R Z5536 u103 103) u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),(R Z6302 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3876,Z7252,(R Z515 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5112 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2072,(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),Z2072,Z2072⟩,⟨(R u57 Z2928 57),Z6476,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4239,(R Z7448 u80 80),(R u79 Z742 79)⟩,⟨Z1447,(R Z5266 u103 103),Z1447,Z1447⟩,⟨Z2320,Z5813,Z2320,Z2320⟩,⟨Z3183,Z6656,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3538,Z6914,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4520 u103 103),Z7641,(R u68 Z1013 68)⟩,⟨(R u65 Z1689 65),(R Z5420 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z6145,Z2667,Z2667⟩⟩,⟨⟨(R Z303 u15 15),Z3741,Z7093,(R Z303 u15 15)⟩,⟨Z1156,(R Z4690 u114 114),Z7800,Z1156⟩,⟨Z1924,Z5557,Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R Z6330 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3971,(R Z7302 u80 80),(R u4 Z561 4)⟩,⟨Z1322,(R (R Z5153 u42 42) u106 106),Z1322,Z1322⟩,⟨(R Z2131 u106 106),(R (R Z5741 u103 103) u114 114),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2944 121),Z6521,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4282,(R Z7474 u80 80),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1505,(R (R Z5300 u114 114) u124 124),Z1505,Z1505⟩,⟨(R u48 Z2362 48),(R (R Z5861 u114 114) u124 124),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6704,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3583,Z6964,(R u4 Z155 4)⟩,⟨Z1070,(R (R Z4554 u42 42) u106 106),Z7690,Z1070⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R (R Z5467 u42 42) u106 106) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6194,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3792,Z7139,(R u4 Z353 4)⟩,⟨Z1182,(R Z4722 u124 124),Z7837,Z1182⟩,⟨Z1963,(R Z5655 u103 103),Z1963,Z1963⟩,⟨(R u117 Z2843 117),Z6374,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4154,Z7395,(R (R Z622 u14 14) u15 15)⟩,⟨Z1349,Z5189,Z1349,Z1349⟩,⟨Z2225,(R (R Z5760 u42 42) u106 106),Z2225,Z2225⟩,⟨(R u57 Z3010 57),Z6553,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z888,(R (R Z4330 u42 42) u106 106),Z7509,Z888⟩,⟨(R u96 Z1537 96),Z5322,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2418,(R Z5972 u80 80),Z2418,Z2418⟩,⟨Z3355,(R Z6783 u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3420,Z6826,(R u1 Z13 1)⟩,⟨Z952,(R (R Z4384 u42 42) u106 106),Z7558,Z952⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5371 u103 103),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6042 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3635,Z7017,(R u1 Z176 1)⟩,⟨Z1114,(R (R Z4583 u42 42) u106 106),Z7735,Z1114⟩,⟨(R u4 Z1827 4),(R Z5506 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z6262,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z436,Z3840,Z7205,Z436⟩,⟨Z1231,(R Z5085 u124 124),Z1231,Z1231⟩,⟨Z2030,(R Z5696 u114 114),Z2030,Z2030⟩,⟨Z2904,Z6438,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z687 78),Z4198,(R Z7430 u80 80),(R u78 Z687 78)⟩,⟨Z1398,(R Z5232 u124 124),Z1398,Z1398⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z5787 u42 42) u106 106) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6614,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z6869,(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R (R Z4476 u42 42) u106 106),Z7601,(R u4 Z984 4)⟩,⟨(R u96 Z1634 96),(R Z5404 u114 114),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2639,Z6102,Z2639,Z2639⟩⟩,⟨⟨(R Z250 u14 14),Z3686,(R Z7070 u80 80),(R Z250 u14 14)⟩,⟨Z1131,(R Z4639 u124 124),Z7773,Z1131⟩,⟨(R u68 Z1863 68),(R Z5541 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),(R Z6309 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3880,Z7262,(R u79 Z526 79)⟩,⟨Z1299,Z5130,Z1299,Z1299⟩,⟨(R (R Z2080 u103 103) u112 112),(R (R Z5719 u103 103) u114 114),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2932 121),Z6486,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4247,(R Z7455 u80 80),(R u79 Z746 79)⟩,⟨Z1469,(R (R (R Z5271 u42 42) u106 106) u114 114),Z1469,Z1469⟩,⟨Z2325,(R (R Z5825 u114 114) u124 124),Z2325,Z2325⟩,⟨Z3211,Z6664,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,(R Z6936 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4536 u103 103),Z7650,(R u53 Z1027 53)⟩,⟨(R u65 Z1700 65),Z5429,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,Z6154,Z2673,Z2673⟩⟩,⟨⟨(R u79 Z321 79),Z3762,Z7112,(R u79 Z321 79)⟩,⟨Z1162,Z4696,Z7809,Z1162⟩,⟨Z1937,Z5564,Z1937,Z1937⟩,⟨(R u53 Z2808 53),(R Z6337 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4126,Z7337,(R u68 Z574 68)⟩,⟨Z1331,Z5157,Z1331,Z1331⟩,⟨Z2198,(R Z5745 u103 103),Z2198,Z2198⟩,⟨(R u57 Z2948 57),Z6533,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4295,(R Z7479 u80 80),(R u65 Z843 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5304 u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u78 Z2394 78),(R Z5867 u124 124),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3319,Z6726,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3589,Z6976,(R u68 Z160 68)⟩,⟨Z1087,(R (R Z4559 u42 42) u106 106),Z7694,Z1087⟩,⟨Z1782,(R (R Z5471 u42 42) u106 106),Z1782,Z1782⟩,⟨(R Z2717 u124 124),Z6212,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3800,Z7146,(R u68 Z372 68)⟩,⟨Z1198,Z4730,Z7846,Z1198⟩,⟨Z1970,(R Z5661 u103 103),Z1970,Z1970⟩,⟨Z2878,Z6382,Z2878,Z2878⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4171,(R Z7405 u80 80),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1365,Z5194,Z1365,Z1365⟩,⟨Z2234,(R (R (R Z5765 u42 42) u106 106) u124 124),Z2234,Z2234⟩,⟨(R u57 Z3014 57),Z6560,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z911,Z4354,Z7516,Z911⟩,⟨(R u96 Z1541 96),(R Z5329 u103 103),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u79 Z2446 79),Z5986,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3373,(R Z6789 u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,Z6836,(R u65 Z20 65)⟩,⟨Z961,Z4406,Z7576,Z961⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R (R Z5376 u42 42) u106 106) u114 114),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6058,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3642,Z7023,(R u1 Z186 1)⟩,⟨Z1118,(R (R Z4587 u42 42) u106 106),Z7748,Z1118⟩,⟨(R u4 Z1834 4),(R (R Z5522 u42 42) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),Z6276,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3860,Z7224,(R Z464 u42 42)⟩,⟨(R u57 Z1248 57),(R (R Z5092 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2038 48),Z5703,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2916 57),Z6454,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4212 u103 103),(R Z7435 u80 80),(R u78 Z697 78)⟩,⟨(R Z1419 u32 32),(R (R Z5248 u42 42) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2295,(R Z5793 u124 124),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6630,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3500,Z6878,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R Z4502 u124 124),Z7620,(R u4 Z990 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5409 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2649,Z6118,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z263 78),Z3719,(R Z7077 u80 80),(R u78 Z263 78)⟩,⟨Z1136,(R Z4674 u114 114),Z7784,Z1136⟩,⟨(R u53 Z1879 53),(R (R Z5546 u42 42) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),(R Z6316 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z543,Z3884,Z7280,Z543⟩,⟨Z1308,(R (R (R Z5138 u42 42) u103 103) u106 106),Z1308,Z1308⟩,⟨(R u57 Z2095 57),(R Z5724 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),Z6498,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4251,(R Z7461 u80 80),(R u79 Z750 79)⟩,⟨Z1473,(R (R Z5275 u42 42) u106 106),Z1473,Z1473⟩,⟨Z2344,Z5834,Z2344,Z2344⟩,⟨(R Z3235 u64 64),Z6676,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3551,(R Z6941 u80 80),(R u4 Z143 4)⟩,⟨(R u117 Z1056 117),(R (R Z4542 u103 103) u124 124),Z7673,(R u117 Z1056 117)⟩,⟨Z1724,(R Z5451 u124 124),Z1724,Z1724⟩,⟨Z2681,Z6170,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z339 4),Z3778,Z7124,(R u4 Z339 4)⟩,⟨Z1172,Z4706,Z7819,Z1172⟩,⟨Z1946,(R Z5575 u114 114),Z1946,Z1946⟩,⟨(R u53 Z2818 53),(R Z6344 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4135,Z7357,(R u68 Z587 68)⟩,⟨Z1337,Z5170,Z1337,Z1337⟩,⟨Z2212,(R (R Z5751 u103 103) u124 124),Z2212,Z2212⟩,⟨(R u57 Z2955 57),Z6541,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4307,(R Z7484 u80 80),(R u65 Z854 65)⟩,⟨(R u96 Z1528 96),Z5309,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u48 Z2403 48),Z5903,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3327,Z6738,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3595,Z6985,(R u68 Z164 68)⟩,⟨Z1092,(R (R (R Z4568 u42 42) u106 106) u114 114),Z7702,Z1092⟩,⟨Z1793,Z5480,Z1793,Z1793⟩,⟨(R u53 Z2724 53),Z6224,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,Z3808,Z7160,Z387⟩,⟨(R Z1207 u32 32),Z5059,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1974,(R (R (R Z5666 u42 42) u106 106) u114 114),Z1974,Z1974⟩,⟨(R Z2885 u64 64),Z6402,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4178 u124 124),(R Z7413 u80 80),(R u78 Z633 78)⟩,⟨Z1373,Z5207,Z1373,Z1373⟩,⟨Z2238,(R (R (R Z5775 u42 42) u106 106) u114 114),Z2238,Z2238⟩,⟨(R u121 Z3039 121),Z6574,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z916 u114 114),(R Z4360 u124 124),Z7525,(R Z916 u114 114)⟩,⟨(R u78 Z1545 78),(R Z5334 u114 114),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2458 48),Z5994,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3380,Z6800,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3443,Z6851,(R u65 Z24 65)⟩,⟨Z968,Z4415,Z7586,Z968⟩,⟨(R u79 Z1591 79),(R (R Z5380 u42 42) u106 106),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2581,Z6070,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z208 65),Z3649,Z7029,(R u65 Z208 65)⟩,⟨Z1123,Z4608,Z7755,Z1123⟩,⟨(R u68 Z1848 68),Z5531,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R Z6294 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3868,Z7242,(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),Z5103,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2047 48),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2921 57),Z6470,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4224,(R Z7442 u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 Z1426 96),(R (R Z5262 u103 103) u114 114),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2313,(R (R Z5804 u114 114) u124 124),Z2313,Z2313⟩,⟨(R Z3179 u64 64),Z6642,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3506,Z6892,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4513 u42 42) u103 103) u106 106),Z7628,(R u68 Z1006 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5415 u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2661,Z6130,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z274 78),Z3735,Z7087,(R u78 Z274 78)⟩,⟨Z1146,(R Z4679 u114 114),Z7789,Z1146⟩,⟨(R u117 Z1905 117),(R (R Z5550 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2781 117),(R Z6324 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3954,Z7288,(R u4 Z554 4)⟩,⟨Z1316,(R Z5147 u103 103),Z1316,Z1316⟩,⟨(R u121 Z2123 121),(R Z5731 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z6512,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4258,(R Z7468 u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1497,Z5284,Z1497,Z1497⟩,⟨Z2348,(R Z5855 u114 114),Z2348,Z2348⟩,⟨(R u128 Z3246 128),Z6690,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3577,Z6952,(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R Z4548 u103 103),Z7679,(R u117 Z1064 117)⟩,⟨(R Z1738 u42 42),(R (R Z5461 u103 103) u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2690,Z6182,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z346 4),Z3784,Z7132,(R u4 Z346 4)⟩,⟨Z1178,Z4718,Z7827,Z1178⟩,⟨Z1954,(R Z5584 u124 124),Z1954,Z1954⟩,⟨(R u53 Z2822 53),Z6361,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z618,(R (R Z4149 u42 42) u106 106),Z7380,Z618⟩,⟨Z1341,Z5183,Z1341,Z1341⟩,⟨Z2220,(R (R Z5756 u42 42) u106 106),Z2220,Z2220⟩,⟨(R u57 Z3000 57),Z6548,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z879,Z4315,Z7501,Z879⟩,⟨Z1533,Z5313,Z1533,Z1533⟩,⟨(R u48 Z2409 48),Z5958,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,Z6776,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3602,Z6996,(R u68 Z168 68)⟩,⟨Z1099,(R (R Z4573 u42 42) u106 106),Z7718,Z1099⟩,⟨(R Z1813 u103 103),(R Z5494 u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2728 53),Z6238,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3828,Z7170,(R u1 Z401 1)⟩,⟨(R u96 Z1213 96),Z5072,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1984,(R (R Z5670 u42 42) u106 106),Z1984,Z1984⟩,⟨(R u128 Z2896 128),Z6410,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u79 Z638 79),Z4183,(R Z7420 u80 80),(R u79 Z638 79)⟩,⟨Z1388,Z5214,Z1388,Z1388⟩,⟨Z2242,(R (R Z5779 u42 42) u106 106),Z2242,Z2242⟩,⟨Z3072,Z6582,Z3072,Z3072⟩⟩,⟨⟨Z935,Z4364,Z7533,Z935⟩,⟨Z1566,(R (R Z5353 u42 42) u106 106),Z1566,Z1566⟩,⟨(R u48 Z2465 48),Z6008,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3386,Z6813,Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38641 ok38641)
